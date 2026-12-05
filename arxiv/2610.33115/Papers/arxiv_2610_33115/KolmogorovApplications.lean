module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shijun Liao, "Spatial symmetry invariance
   of three-dimensional Navier-Stokes turbulence", arXiv:2610.33115 (v1),
   https://arxiv.org/abs/2610.33115, DOI: https://doi.org/10.1017/jfm.2026.12128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_33115.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Kolmogorov Flow Applications, Diagnostics, Ultra-Chaos, and Exact Taylor-Green Solutions

Formalizes the physical applications, numerical diagnostic criteria, initial-condition symmetry
analyses, and exact solution witnesses from Section 3 of Liao (`arXiv:2610.33115v1`) under
standard Lean axioms:

1. **Spatial symmetry loss and CFD invalidation criterion**: defines the box spatial average
   `boxAverage3` and root-mean-square spatial symmetry loss `spatialSymmetryLoss`, proving
   nonnegativity, vanishing under exact spatial symmetry, and the CFD invalidation criterion
   (`not_isScalarInvariant_of_spatialSymmetryLoss_pos`).
2. **Two-dimensional Kolmogorov flow**: defines the 2D stream-function Laplacian, biharmonic,
   Jacobi determinant, vorticity residual `kolmogorov2DResidual`, spatial symmetries `symS1` and
   `symS2`, and initial condition `kolmogorov2DInit1`, proving periodicity, initial symmetries,
   and exact covariance of the 2D Kolmogorov equation under `symS1` (for even wavenumber $n_K$)
   and `symS2` (for all $n_K$).
3. **Three-dimensional Kolmogorov flow**: defines the rotation symmetry `symS3`, external force
   `kolmogorov3DForce`, and initial velocity `kolmogorov3DInit`, proving symmetry invariance,
   divergence-freeness, unit-cube periodicity, and smoothness.
4. **Ultra-chaotic initial conditions**: defines the three nearby initial stream functions
   `kolmogorov2DUltraInit1`, `kolmogorov2DUltraInit2`, `kolmogorov2DUltraInit3` and translation
   symmetries `symS4`, `symS5`, `symS6`, proving pairwise distinct symmetry classes alongside the
   uniform $4 \times 10^{-10}$ closeness bound.
5. **Noise-expansion cascade hierarchy**: defines the two-parameter perturbed initial state
   `kolmogorov2DNECInit` and proves the three-stage symmetry breaking hierarchy as
   $(\delta_1, \delta_2)$ transitions from $(0, 0)$ to $(\delta_1 \ne 0, 0)$ to
   $(\delta_1 \ne 0, \delta_2 \ne 0)$, including a counterexample to the literal rotation formula
   in the source and the repaired translational symmetry.
6. **Pressure temporal autocorrelation and permanent memory**: defines `pressureAutocorrelation`,
   proves unit normalization at zero lag, box-reflection orthogonality against antisymmetric
   observables, and impossibility of asymptotic convergence to a spatially asymmetric state.
7. **Forced unsteady nonlinear 3D Taylor-Green exact solution**: constructs an explicit periodic,
   smooth, non-trivial unsteady solution `forcedTaylorGreen_isIncompressibleNS3D` of
   `IsIncompressibleNS3D` and verifies its reflection and half-period translation symmetries.

## Main declarations

- `boxAverage3`, `spatialSymmetryLoss`, `not_isScalarInvariant_of_spatialSymmetryLoss_pos`.
- `StreamField2`, `TimeStreamField2`, `laplacian2D`, `biharmonic2D`, `jacobi2D`,
  `kolmogorov2DResidual`, `symS1`, `symS2`, `kolmogorov2DInit1`,
  `kolmogorov2DResidual_symS1`, `kolmogorov2DResidual_symS2`.
- `symS3`, `kolmogorov3DForce`, `kolmogorov3DInit`, `kolmogorov3DInit_div_free`,
  `kolmogorov3DInit_invariant`.
- `kolmogorov2DUltraInit1`, `kolmogorov2DUltraInit2`, `kolmogorov2DUltraInit3`,
  `symS4`, `symS5`, `symS6`, `abs_kolmogorov2DUltraInit_sub_le`.
- `kolmogorov2DNECInit`, `kolmogorov2DNECInit_not_symS2_of_ne_zero`,
  `kolmogorov2DNECInit_symS1_of_zero`.
- `pressureAutocorrelation`, `pressureAutocorrelation_zero`,
  `no_convergence_to_asymmetric_of_isScalarInvariant`.
- `forcedTaylorGreenVel`, `forcedTaylorGreenPress`, `forcedTaylorGreenForce`,
  `forcedTaylorGreen_isIncompressibleNS3D`.

## Source correspondence

- `3D-SSIT.tex`, Section 3 (`\section{Numerical confirmation and
  application of SSIT}`, lines 293–527): spatial symmetry loss (lines 295–301), 2D Kolmogorov
  flow (Subsection 3.1, lines 303–350), 3D Kolmogorov flow (Subsection 3.2, lines 352–394),
  ultra-chaos (Subsection 3.3.1, lines 398–443), noise-expansion cascade (Subsection 3.3.2,
  lines 454–488), and permanent memory / pressure autocorrelation (Subsection 3.3.3,
  lines 489–513).

## Formalization Notes

- In `3D-SSIT.tex`, Subsection 3.3.2, the displayed symmetry for
  $\delta_1 \ne 0, \delta_2 = 0$ writes the rotation $s_2 \circ \psi(x,y,t) \mapsto \psi(-x,-y,t)$
  whereas $\delta_1 \sin(x+y)$ breaks $s_2$ and preserves the translational symmetry
  $s_1 \circ \psi(x,y,t) \mapsto \psi(x+\pi,y+\pi,t)$ (matching the prose immediately following
  the display). Both the counterexample `kolmogorov2DNECInit_not_symS2_of_ne_zero` and the
  repaired invariance `kolmogorov2DNECInit_symS1_of_zero` are proved below.
-/

public section

namespace Papers.arxiv_2610_33115

/-! ### Private Helpers -/

private theorem fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (j : Fin 3) : P j := by
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

private theorem reflection_sign_cast (β : Fin 3 → ℝ) (i : Fin 3) :
    ((AxisIsometry3.reflection β).sign i : ℝ) = -1 := by
  have h0 := AxisIsometry3.reflection_apply β (fun _ ↦ (0 : ℝ)) i
  have h1 := AxisIsometry3.reflection_apply β (fun _ ↦ (1 : ℝ)) i
  rw [AxisIsometry3.apply_coord] at h0 h1
  simp only [mul_zero, zero_add, sub_zero, mul_one] at h0 h1
  linarith

private theorem translation_sign_cast (α : Fin 3 → ℝ) (i : Fin 3) :
    ((AxisIsometry3.translation α).sign i : ℝ) = 1 := by
  have h0 := AxisIsometry3.translation_apply α (fun _ ↦ (0 : ℝ)) i
  have h1 := AxisIsometry3.translation_apply α (fun _ ↦ (1 : ℝ)) i
  rw [AxisIsometry3.apply_coord] at h0 h1
  simp only [mul_zero, zero_add, mul_one] at h0 h1
  linarith

private theorem deriv_const_mul_cos_mul (c a x : ℝ) :
    deriv (fun s ↦ c * Real.cos (a * s)) x = -c * a * Real.sin (a * x) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (a * s)) (-Real.sin (a * x) * a) x :=
    (Real.hasDerivAt_cos (a * x)).comp x h1
  rw [(h2.const_mul c).deriv]
  ring

private theorem deriv_const_mul_sin_mul (c a x : ℝ) :
    deriv (fun s ↦ c * Real.sin (a * s)) x = c * a * Real.cos (a * x) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (Real.cos (a * x) * a) x :=
    (Real.hasDerivAt_sin (a * x)).comp x h1
  rw [(h2.const_mul c).deriv]
  ring

private theorem deriv_const_mul_cos (c x : ℝ) :
    deriv (fun s ↦ c * Real.cos s) x = -c * Real.sin x := by
  rw [((Real.hasDerivAt_cos x).const_mul c).deriv]
  ring

private theorem deriv_const_mul_sin (c x : ℝ) :
    deriv (fun s ↦ c * Real.sin s) x = c * Real.cos x := by
  rw [((Real.hasDerivAt_sin x).const_mul c).deriv]

/-! ### 1. Spatial Symmetry Loss and CFD Invalidation Criterion -/

/-- Spatial box average
$\frac{1}{(b-a)^3} \int_a^b \int_a^b \int_a^b g(x_0, x_1, x_2)\,dx_0\,dx_1\,dx_2$
over the cube $[a, b]^3$. -/
noncomputable def boxAverage3 (a b : ℝ) (g : ScalarField3) : ℝ :=
  ((b - a) ^ 3)⁻¹ * ∫ x₀ in a..b, ∫ x₁ in a..b, ∫ x₂ in a..b, g ![x₀, x₁, x₂]

theorem boxAverage3_def (a b : ℝ) (g : ScalarField3) :
    boxAverage3 a b g =
      ((b - a) ^ 3)⁻¹ * ∫ x₀ in a..b, ∫ x₁ in a..b, ∫ x₂ in a..b, g ![x₀, x₁, x₂] := by
  rfl

@[simp]
theorem boxAverage3_zero (a b : ℝ) :
    boxAverage3 a b (fun _ ↦ 0) = 0 := by
  simp [boxAverage3_def]

theorem boxAverage3_nonneg {a b : ℝ} {g : ScalarField3} (hab : a ≤ b) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ boxAverage3 a b g := by
  rw [boxAverage3_def]
  have hba : 0 ≤ (b - a) ^ 3 := pow_nonneg (sub_nonneg.mpr hab) 3
  refine mul_nonneg (inv_nonneg.mpr hba) ?_
  refine intervalIntegral.integral_nonneg hab fun x₀ _ ↦ ?_
  refine intervalIntegral.integral_nonneg hab fun x₁ _ ↦ ?_
  exact intervalIntegral.integral_nonneg hab fun x₂ _ ↦ hg ![x₀, x₁, x₂]

/-- Root-mean-square spatial symmetry loss $\delta(t)$ over $[a, b]^3$ for a scalar observable
$\mathcal{F}(\mathbf{x}, t)$ under coordinate transformation $\tau$. -/
noncomputable def spatialSymmetryLoss (a b : ℝ) (τ : AxisIsometry3)
    (F : TimeScalarField3) (t : ℝ) : ℝ :=
  Real.sqrt (boxAverage3 a b (fun x ↦ (F x t - F (τ.apply x) t) ^ 2))

theorem spatialSymmetryLoss_def (a b : ℝ) (τ : AxisIsometry3)
    (F : TimeScalarField3) (t : ℝ) :
    spatialSymmetryLoss a b τ F t =
      Real.sqrt (boxAverage3 a b (fun x ↦ (F x t - F (τ.apply x) t) ^ 2)) := by
  rfl

/-- Spatial symmetry loss is always nonnegative. -/
theorem spatialSymmetryLoss_nonneg (a b : ℝ) (τ : AxisIsometry3)
    (F : TimeScalarField3) (t : ℝ) :
    0 ≤ spatialSymmetryLoss a b τ F t :=
  Real.sqrt_nonneg _

/-- Any scalar field invariant under $\tau$ at time $t$ has identically zero spatial symmetry
loss $\delta(t) = 0$. -/
theorem spatialSymmetryLoss_eq_zero_of_isScalarInvariant {a b : ℝ} {τ : AxisIsometry3}
    {F : TimeScalarField3} {t : ℝ} (hinv : IsScalarInvariant τ (fun x ↦ F x t)) :
    spatialSymmetryLoss a b τ F t = 0 := by
  have hfwd : ∀ x : Vec3, F (τ.apply x) t = F x t :=
    (isScalarInvariant_iff_forward τ (fun x ↦ F x t)).mp hinv
  rw [spatialSymmetryLoss_def]
  have hsq : (fun x : Vec3 ↦ (F x t - F (τ.apply x) t) ^ 2) = fun _ ↦ 0 := by
    ext x; rw [hfwd x, sub_self, sq, mul_zero]
  rw [hsq, boxAverage3_zero, Real.sqrt_zero]

/-- **CFD invalidation criterion**: if the spatial symmetry loss $\delta(t)$ is strictly positive,
then $\mathcal{F}(\cdot, t)$ fails to satisfy exact spatial symmetry under $\tau$. -/
theorem not_isScalarInvariant_of_spatialSymmetryLoss_pos {a b : ℝ} {τ : AxisIsometry3}
    {F : TimeScalarField3} {t : ℝ} (hpos : 0 < spatialSymmetryLoss a b τ F t) :
    ¬ IsScalarInvariant τ (fun x ↦ F x t) := by
  intro hinv
  have hzero := spatialSymmetryLoss_eq_zero_of_isScalarInvariant (a := a) (b := b) hinv
  linarith

/-! ### 2. Two-Dimensional Kolmogorov Flow -/

/-- Two-dimensional spatial stream function $\psi(x, y)$. -/
abbrev StreamField2 : Type := ℝ → ℝ → ℝ

/-- Two-dimensional time-dependent stream function $\psi(x, y, t)$. -/
abbrev TimeStreamField2 : Type := ℝ → ℝ → ℝ → ℝ

/-- First horizontal partial derivative $\partial_x \varphi(x, y)$. -/
noncomputable def partialX2 (φ : StreamField2) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ φ s y) x

theorem partialX2_def (φ : StreamField2) (x y : ℝ) :
    partialX2 φ x y = deriv (fun s ↦ φ s y) x := by rfl

/-- First vertical partial derivative $\partial_y \varphi(x, y)$. -/
noncomputable def partialY2 (φ : StreamField2) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ φ x s) y

theorem partialY2_def (φ : StreamField2) (x y : ℝ) :
    partialY2 φ x y = deriv (fun s ↦ φ x s) y := by rfl

/-- Two-dimensional Laplacian $\nabla^2 \psi = \partial_{xx}\psi + \partial_{yy}\psi$. -/
noncomputable def laplacian2D (ψ : StreamField2) (x y : ℝ) : ℝ :=
  partialX2 (partialX2 ψ) x y + partialY2 (partialY2 ψ) x y

theorem laplacian2D_def (ψ : StreamField2) (x y : ℝ) :
    laplacian2D ψ x y = partialX2 (partialX2 ψ) x y + partialY2 (partialY2 ψ) x y := by rfl

/-- Two-dimensional biharmonic operator $\nabla^4 \psi = \nabla^2(\nabla^2 \psi)$. -/
noncomputable def biharmonic2D (ψ : StreamField2) (x y : ℝ) : ℝ :=
  laplacian2D (laplacian2D ψ) x y

theorem biharmonic2D_def (ψ : StreamField2) (x y : ℝ) :
    biharmonic2D ψ x y = laplacian2D (laplacian2D ψ) x y := by rfl

/-- Two-dimensional Jacobian determinant
$\frac{\partial(a, b)}{\partial(x, y)} =
\partial_x a\,\partial_y b - \partial_x b\,\partial_y a$. -/
noncomputable def jacobi2D (a b : StreamField2) (x y : ℝ) : ℝ :=
  partialX2 a x y * partialY2 b x y - partialX2 b x y * partialY2 a x y

theorem jacobi2D_def (a b : StreamField2) (x y : ℝ) :
    jacobi2D a b x y = partialX2 a x y * partialY2 b x y - partialX2 b x y * partialY2 a x y := by
  rfl

/-- Residual of the 2D Kolmogorov stream-function equation
$\partial_t(\nabla^2\psi) + \frac{\partial(\psi, \nabla^2\psi)}{\partial(x,y)}
- \frac{1}{Re}\nabla^4\psi + n_K \cos(n_K y)$. -/
noncomputable def kolmogorov2DResidual (Re : ℝ) (nK : ℕ) (ψ : TimeStreamField2)
    (x y t : ℝ) : ℝ :=
  deriv (fun s ↦ laplacian2D (fun x' y' ↦ ψ x' y' s) x y) t +
    jacobi2D (fun x' y' ↦ ψ x' y' t) (laplacian2D (fun x' y' ↦ ψ x' y' t)) x y -
    Re⁻¹ * biharmonic2D (fun x' y' ↦ ψ x' y' t) x y +
    (nK : ℝ) * Real.cos ((nK : ℝ) * y)

theorem kolmogorov2DResidual_def (Re : ℝ) (nK : ℕ) (ψ : TimeStreamField2) (x y t : ℝ) :
    kolmogorov2DResidual Re nK ψ x y t =
      deriv (fun s ↦ laplacian2D (fun x' y' ↦ ψ x' y' s) x y) t +
        jacobi2D (fun x' y' ↦ ψ x' y' t) (laplacian2D (fun x' y' ↦ ψ x' y' t)) x y -
        Re⁻¹ * biharmonic2D (fun x' y' ↦ ψ x' y' t) x y +
        (nK : ℝ) * Real.cos ((nK : ℝ) * y) := by rfl

/-- Half-period diagonal translation symmetry $s_1 \circ \psi(x, y) = \psi(x + \pi, y + \pi)$. -/
noncomputable def symS1 (ψ : StreamField2) (x y : ℝ) : ℝ :=
  ψ (x + Real.pi) (y + Real.pi)

theorem symS1_def (ψ : StreamField2) :
    symS1 ψ = fun x y ↦ ψ (x + Real.pi) (y + Real.pi) := by rfl

@[simp]
theorem symS1_apply (ψ : StreamField2) (x y : ℝ) :
    symS1 ψ x y = ψ (x + Real.pi) (y + Real.pi) := by rfl

/-- Planar $\pi$-rotation symmetry $s_2 \circ \psi(x, y) = \psi(-x, -y)$. -/
def symS2 (ψ : StreamField2) (x y : ℝ) : ℝ :=
  ψ (-x) (-y)

theorem symS2_def (ψ : StreamField2) :
    symS2 ψ = fun x y ↦ ψ (-x) (-y) := by rfl

@[simp]
theorem symS2_apply (ψ : StreamField2) (x y : ℝ) :
    symS2 ψ x y = ψ (-x) (-y) := by rfl

/-- Symmetric initial stream function $\psi(x, y, 0) = -\frac{1}{2}[\cos(x+y) + \cos(x-y)]$ for
the 2D Kolmogorov flow. -/
noncomputable def kolmogorov2DInit1 (x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Real.cos (x + y) + Real.cos (x - y))

theorem kolmogorov2DInit1_def (x y : ℝ) :
    kolmogorov2DInit1 x y = -(1 / 2 : ℝ) * (Real.cos (x + y) + Real.cos (x - y)) := by rfl

/-- The initial stream function `kolmogorov2DInit1` is $2\pi$-periodic in both $x$ and $y$. -/
theorem kolmogorov2DInit1_periodic (x y : ℝ) :
    kolmogorov2DInit1 (x + 2 * Real.pi) y = kolmogorov2DInit1 x y ∧
      kolmogorov2DInit1 x (y + 2 * Real.pi) = kolmogorov2DInit1 x y := by
  constructor
  · simp only [kolmogorov2DInit1_def]
    have h1 : x + 2 * Real.pi + y = (x + y) + 2 * Real.pi := by ring
    have h2 : x + 2 * Real.pi - y = (x - y) + 2 * Real.pi := by ring
    rw [h1, h2, Real.cos_add_two_pi, Real.cos_add_two_pi]
  · simp only [kolmogorov2DInit1_def]
    have h1 : x + (y + 2 * Real.pi) = (x + y) + 2 * Real.pi := by ring
    have h2 : x - (y + 2 * Real.pi) = (x - y) - 2 * Real.pi := by ring
    rw [h1, h2, Real.cos_add_two_pi, Real.cos_sub_two_pi]

/-- `kolmogorov2DInit1` is invariant under the half-period diagonal translation `symS1`. -/
theorem kolmogorov2DInit1_symS1 :
    symS1 kolmogorov2DInit1 = kolmogorov2DInit1 := by
  ext x y
  simp only [symS1_apply, kolmogorov2DInit1_def]
  have h1 : x + Real.pi + (y + Real.pi) = (x + y) + 2 * Real.pi := by ring
  have h2 : x + Real.pi - (y + Real.pi) = x - y := by ring
  rw [h1, h2, Real.cos_add_two_pi]

/-- `kolmogorov2DInit1` is invariant under the planar $\pi$-rotation `symS2`. -/
theorem kolmogorov2DInit1_symS2 :
    symS2 kolmogorov2DInit1 = kolmogorov2DInit1 := by
  ext x y
  simp only [symS2_apply, kolmogorov2DInit1_def]
  have h1 : -x + -y = -(x + y) := by ring
  have h2 : -x - -y = -(x - y) := by ring
  rw [h1, h2, Real.cos_neg, Real.cos_neg]

private theorem partialX2_symS1 (φ : StreamField2) (x y : ℝ) :
    partialX2 (symS1 φ) x y = partialX2 φ (x + Real.pi) (y + Real.pi) :=
  deriv_comp_add_const (fun s ↦ φ s (y + Real.pi)) Real.pi x

private theorem partialY2_symS1 (φ : StreamField2) (x y : ℝ) :
    partialY2 (symS1 φ) x y = partialY2 φ (x + Real.pi) (y + Real.pi) :=
  deriv_comp_add_const (fun s ↦ φ (x + Real.pi) s) Real.pi y

private theorem laplacian2D_symS1 (ψ : StreamField2) (x y : ℝ) :
    laplacian2D (symS1 ψ) x y = laplacian2D ψ (x + Real.pi) (y + Real.pi) := by
  simp only [laplacian2D_def]
  have hx : partialX2 (symS1 ψ) = symS1 (partialX2 ψ) := by ext u v; exact partialX2_symS1 ψ u v
  have hy : partialY2 (symS1 ψ) = symS1 (partialY2 ψ) := by ext u v; exact partialY2_symS1 ψ u v
  rw [hx, hy, partialX2_symS1, partialY2_symS1]

private theorem biharmonic2D_symS1 (ψ : StreamField2) (x y : ℝ) :
    biharmonic2D (symS1 ψ) x y = biharmonic2D ψ (x + Real.pi) (y + Real.pi) := by
  simp only [biharmonic2D_def]
  have hfun : laplacian2D (symS1 ψ) = symS1 (laplacian2D ψ) := by
    ext u v; exact laplacian2D_symS1 ψ u v
  rw [hfun, laplacian2D_symS1]

private theorem jacobi2D_symS1 (a b : StreamField2) (x y : ℝ) :
    jacobi2D (symS1 a) (symS1 b) x y = jacobi2D a b (x + Real.pi) (y + Real.pi) := by
  simp only [jacobi2D_def, partialX2_symS1, partialY2_symS1]

private theorem cos_nat_mul_add_pi_of_even {nK : ℕ} (heven : Even nK) (y : ℝ) :
    Real.cos ((nK : ℝ) * (y + Real.pi)) = Real.cos ((nK : ℝ) * y) := by
  rcases heven with ⟨k, rfl⟩
  rw [show ((k + k : ℕ) : ℝ) * (y + Real.pi) =
    ((k + k : ℕ) : ℝ) * y + (k : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_add_nat_mul_two_pi (((k + k : ℕ) : ℝ) * y) k

/-- Exact covariance of the 2D Kolmogorov stream-function equation under the diagonal translation
`symS1` whenever the forcing wavenumber $n_K$ is even (in particular $n_K = 4$). -/
theorem kolmogorov2DResidual_symS1 {nK : ℕ} (heven : Even nK) (Re : ℝ)
    (ψ : TimeStreamField2) (x y t : ℝ) :
    kolmogorov2DResidual Re nK (fun x' y' s ↦ symS1 (fun u v ↦ ψ u v s) x' y') x y t =
      kolmogorov2DResidual Re nK ψ (x + Real.pi) (y + Real.pi) t := by
  simp only [kolmogorov2DResidual_def]
  have hlap : (fun s ↦ laplacian2D (fun x' y' ↦ symS1 (fun u v ↦ ψ u v s) x' y') x y) =
      (fun s ↦ laplacian2D (fun u v ↦ ψ u v s) (x + Real.pi) (y + Real.pi)) := by
    ext s; exact laplacian2D_symS1 (fun u v ↦ ψ u v s) x y
  have hlap_inner : laplacian2D (fun x' y' ↦ symS1 (fun u v ↦ ψ u v t) x' y') =
      symS1 (laplacian2D (fun u v ↦ ψ u v t)) := by
    ext u v; exact laplacian2D_symS1 (fun a b ↦ ψ a b t) u v
  rw [hlap, hlap_inner, jacobi2D_symS1, biharmonic2D_symS1, cos_nat_mul_add_pi_of_even heven y]

/-- Specialization of `kolmogorov2DResidual_symS1` to the standard parameter $n_K = 4$. -/
theorem kolmogorov2DResidual_symS1_four (Re : ℝ) (ψ : TimeStreamField2) (x y t : ℝ) :
    kolmogorov2DResidual Re 4 (fun x' y' s ↦ symS1 (fun u v ↦ ψ u v s) x' y') x y t =
      kolmogorov2DResidual Re 4 ψ (x + Real.pi) (y + Real.pi) t :=
  kolmogorov2DResidual_symS1 ⟨2, rfl⟩ Re ψ x y t

private theorem partialX2_symS2 (φ : StreamField2) (x y : ℝ) :
    partialX2 (symS2 φ) x y = -partialX2 φ (-x) (-y) :=
  deriv_comp_neg (fun s ↦ φ s (-y)) x

private theorem partialY2_symS2 (φ : StreamField2) (x y : ℝ) :
    partialY2 (symS2 φ) x y = -partialY2 φ (-x) (-y) :=
  deriv_comp_neg (fun s ↦ φ (-x) s) y

private theorem laplacian2D_symS2 (ψ : StreamField2) (x y : ℝ) :
    laplacian2D (symS2 ψ) x y = laplacian2D ψ (-x) (-y) := by
  simp only [laplacian2D_def]
  have hx : partialX2 (partialX2 (symS2 ψ)) x y = partialX2 (partialX2 ψ) (-x) (-y) := by
    have hfun : partialX2 (symS2 ψ) = fun u v ↦ -partialX2 ψ (-u) (-v) := by
      ext u v; exact partialX2_symS2 ψ u v
    rw [partialX2_def, hfun]
    have hneg : (fun s ↦ -partialX2 ψ (-s) (-y)) = -fun s ↦ partialX2 ψ (-s) (-y) := rfl
    rw [hneg, deriv.neg, deriv_comp_neg (fun r ↦ partialX2 ψ r (-y)) x, neg_neg, partialX2_def]
  have hy : partialY2 (partialY2 (symS2 ψ)) x y = partialY2 (partialY2 ψ) (-x) (-y) := by
    have hfun : partialY2 (symS2 ψ) = fun u v ↦ -partialY2 ψ (-u) (-v) := by
      ext u v; exact partialY2_symS2 ψ u v
    rw [partialY2_def, hfun]
    have hneg : (fun s ↦ -partialY2 ψ (-x) (-s)) = -fun s ↦ partialY2 ψ (-x) (-s) := rfl
    rw [hneg, deriv.neg, deriv_comp_neg (fun r ↦ partialY2 ψ (-x) r) y, neg_neg, partialY2_def]
  rw [hx, hy]

private theorem biharmonic2D_symS2 (ψ : StreamField2) (x y : ℝ) :
    biharmonic2D (symS2 ψ) x y = biharmonic2D ψ (-x) (-y) := by
  simp only [biharmonic2D_def]
  have hfun : laplacian2D (symS2 ψ) = symS2 (laplacian2D ψ) := by
    ext u v; exact laplacian2D_symS2 ψ u v
  rw [hfun, laplacian2D_symS2]

private theorem jacobi2D_symS2 (a b : StreamField2) (x y : ℝ) :
    jacobi2D (symS2 a) (symS2 b) x y = jacobi2D a b (-x) (-y) := by
  simp only [jacobi2D_def, partialX2_symS2, partialY2_symS2]; ring

/-- Exact covariance of the 2D Kolmogorov stream-function equation under the planar $\pi$-rotation
`symS2` for every wavenumber $n_K \in \mathbb{N}$ and Reynolds number $Re$. -/
theorem kolmogorov2DResidual_symS2 (Re : ℝ) (nK : ℕ) (ψ : TimeStreamField2) (x y t : ℝ) :
    kolmogorov2DResidual Re nK (fun x' y' s ↦ symS2 (fun u v ↦ ψ u v s) x' y') x y t =
      kolmogorov2DResidual Re nK ψ (-x) (-y) t := by
  simp only [kolmogorov2DResidual_def]
  have hlap : (fun s ↦ laplacian2D (fun x' y' ↦ symS2 (fun u v ↦ ψ u v s) x' y') x y) =
      (fun s ↦ laplacian2D (fun u v ↦ ψ u v s) (-x) (-y)) := by
    ext s; exact laplacian2D_symS2 (fun u v ↦ ψ u v s) x y
  have hlap_inner : laplacian2D (fun x' y' ↦ symS2 (fun u v ↦ ψ u v t) x' y') =
      symS2 (laplacian2D (fun u v ↦ ψ u v t)) := by
    ext u v; exact laplacian2D_symS2 (fun a b ↦ ψ a b t) u v
  have hcos : Real.cos ((nK : ℝ) * -y) = Real.cos ((nK : ℝ) * y) := by
    rw [show (nK : ℝ) * -y = -((nK : ℝ) * y) by ring, Real.cos_neg]
  rw [hlap, hlap_inner, jacobi2D_symS2, biharmonic2D_symS2, hcos]

/-! ### 3. Three-Dimensional Kolmogorov Flow -/

/-- Three-dimensional rotation/inversion symmetry $s_3 : \mathbf{x} \mapsto (1-x, 1-y, 1-z)$
with $\mathbf{u}'(\mathbf{x}') = -\mathbf{u}(1-x, 1-y, 1-z)$. -/
def symS3 : AxisIsometry3 :=
  AxisIsometry3.reflection ![1, 1, 1]

private theorem symS3_apply_coord (x : Vec3) (i : Fin 3) :
    symS3.apply x i = 1 - x i := by
  dsimp [symS3]; rw [AxisIsometry3.reflection_apply]
  exact fin3_cases (fun k ↦ ![1, 1, 1] k - x k = 1 - x k) rfl rfl rfl i

private theorem symS3_sign_cast (i : Fin 3) : (symS3.sign i : ℝ) = -1 :=
  reflection_sign_cast ![1, 1, 1] i

/-- Steady external force $\mathbf{f}(\mathbf{x}) = (\sin(8\pi z), 0, 0)$ for the 3D
Kolmogorov flow on $[0, 1]^3$. -/
noncomputable def kolmogorov3DForce (x : Vec3) : Vec3 :=
  ![Real.sin (8 * Real.pi * x 2), 0, 0]

theorem kolmogorov3DForce_def (x : Vec3) :
    kolmogorov3DForce x = ![Real.sin (8 * Real.pi * x 2), 0, 0] := by rfl

/-- The 3D Kolmogorov external force `kolmogorov3DForce` is vector-invariant under `symS3`. -/
theorem kolmogorov3DForce_invariant :
    IsVectorInvariant symS3 kolmogorov3DForce := by
  refine (isVectorInvariant_iff_forward symS3 kolmogorov3DForce).mpr fun x j ↦ ?_
  refine fin3_cases (fun k ↦ kolmogorov3DForce (symS3.apply x) k =
      (symS3.sign k : ℝ) * kolmogorov3DForce x k) ?_ ?_ ?_ j
  · simp only [kolmogorov3DForce_def, symS3_apply_coord, symS3_sign_cast, Matrix.cons_val_zero,
      neg_mul, one_mul]
    rw [show 8 * Real.pi * (1 - x 2) = ((4 : ℕ) : ℝ) * (2 * Real.pi) - 8 * Real.pi * x 2 by
      push_cast; ring]
    exact Real.sin_nat_mul_two_pi_sub (8 * Real.pi * x 2) 4
  · simp [kolmogorov3DForce_def, symS3_sign_cast]
  · simp [kolmogorov3DForce_def, symS3_sign_cast]

/-- The 3D Kolmogorov external force `kolmogorov3DForce` is $1$-periodic along every axis. -/
theorem kolmogorov3DForce_periodic :
    IsPeriodicVector 1 kolmogorov3DForce := by
  rw [isPeriodicVector_def]; intro x i; ext j
  refine fin3_cases (fun i' ↦ kolmogorov3DForce (Function.update x i' (x i' + 1)) j =
      kolmogorov3DForce x j) ?_ ?_ ?_ i <;>
    refine fin3_cases (fun j' ↦ kolmogorov3DForce (Function.update x _ (x _ + 1)) j' =
      kolmogorov3DForce x j') ?_ ?_ ?_ j <;>
    simp only [kolmogorov3DForce_def, Function.update_self, Function.update_of_ne, ne_eq,
      Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
  rw [show 8 * Real.pi * (x 2 + 1) = 8 * Real.pi * x 2 + ((4 : ℕ) : ℝ) * (2 * Real.pi) by
    push_cast; ring]
  exact Real.sin_add_nat_mul_two_pi (8 * Real.pi * x 2) 4

/-- The 3D Kolmogorov external force `kolmogorov3DForce` is smooth ($C^\infty$). -/
theorem kolmogorov3DForce_smooth :
    ContDiff ℝ (⊤ : ℕ∞) kolmogorov3DForce := by
  rw [contDiff_pi]
  refine fin3_cases _ ?_ contDiff_const contDiff_const
  exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) 2))

/-- Initial velocity field $\mathbf{u}(\mathbf{x}, 0)$ for the 3D Kolmogorov flow on $[0, 1]^3$:
$u_0 = \frac{1}{2}\cos(2\pi x)\cos(2\pi y)\sin(2\pi z)$,
$v_0 = \sin(2\pi x)\sin(2\pi y)\sin(2\pi z)$,
$w_0 = \frac{1}{2}\sin(2\pi x)\cos(2\pi y)\cos(2\pi z)$. -/
noncomputable def kolmogorov3DInit (x : Vec3) : Vec3 :=
  ![Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) *
      Real.sin (2 * Real.pi * x 2) / 2,
    Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) *
      Real.sin (2 * Real.pi * x 2),
    Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) *
      Real.cos (2 * Real.pi * x 2) / 2]

theorem kolmogorov3DInit_def (x : Vec3) :
    kolmogorov3DInit x =
      ![Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) *
          Real.sin (2 * Real.pi * x 2) / 2,
        Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) *
          Real.sin (2 * Real.pi * x 2),
        Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) *
          Real.cos (2 * Real.pi * x 2) / 2] := by rfl

private theorem cos_two_pi_one_sub (t : ℝ) :
    Real.cos (2 * Real.pi * (1 - t)) = Real.cos (2 * Real.pi * t) := by
  rw [show 2 * Real.pi * (1 - t) = ((1 : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * t by
    push_cast; ring]
  exact Real.cos_nat_mul_two_pi_sub (2 * Real.pi * t) 1

private theorem sin_two_pi_one_sub (t : ℝ) :
    Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * Real.pi * t) := by
  rw [show 2 * Real.pi * (1 - t) = ((1 : ℕ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * t by
    push_cast; ring]
  exact Real.sin_nat_mul_two_pi_sub (2 * Real.pi * t) 1

/-- The 3D Kolmogorov initial velocity field `kolmogorov3DInit` is vector-invariant under
`symS3`. -/
theorem kolmogorov3DInit_invariant :
    IsVectorInvariant symS3 kolmogorov3DInit := by
  refine (isVectorInvariant_iff_forward symS3 kolmogorov3DInit).mpr fun x j ↦ ?_
  refine fin3_cases (fun k ↦ kolmogorov3DInit (symS3.apply x) k =
      (symS3.sign k : ℝ) * kolmogorov3DInit x k) ?_ ?_ ?_ j
  · simp only [kolmogorov3DInit_def, symS3_apply_coord, symS3_sign_cast, Matrix.cons_val_zero,
      cos_two_pi_one_sub, sin_two_pi_one_sub]; ring
  · simp only [kolmogorov3DInit_def, symS3_apply_coord, symS3_sign_cast, Matrix.cons_val_one,
      Matrix.cons_val_zero, cos_two_pi_one_sub, sin_two_pi_one_sub]; ring
  · simp only [kolmogorov3DInit_def, symS3_apply_coord, symS3_sign_cast, Matrix.cons_val_two,
      cos_two_pi_one_sub, sin_two_pi_one_sub]
    dsimp [Matrix.vecHead, Matrix.vecTail]; ring

/-- The 3D Kolmogorov initial velocity field `kolmogorov3DInit` is everywhere divergence-free:
$\nabla \cdot \mathbf{u}_0(\mathbf{x}) = 0$. -/
theorem kolmogorov3DInit_div_free (x : Vec3) :
    spatialDiv kolmogorov3DInit x = 0 := by
  rw [spatialDiv_def, Fin.sum_univ_three]
  have hd0 : partialDeriv 0 (fun y ↦ kolmogorov3DInit y 0) x =
      -Real.pi * Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) *
        Real.sin (2 * Real.pi * x 2) := by
    rw [partialDeriv_def]
    have hfun : (fun s ↦ kolmogorov3DInit (Function.update x 0 s) 0) =
        fun s ↦ (Real.cos (2 * Real.pi * x 1) * Real.sin (2 * Real.pi * x 2) / 2) *
          Real.cos (2 * Real.pi * s) := by
      ext s
      simp only [kolmogorov3DInit_def, Matrix.cons_val_zero, Function.update_self,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]; ring
    rw [hfun, deriv_const_mul_cos_mul]; ring
  have hd1 : partialDeriv 1 (fun y ↦ kolmogorov3DInit y 1) x =
      2 * Real.pi * Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) *
        Real.sin (2 * Real.pi * x 2) := by
    rw [partialDeriv_def]
    have hfun : (fun s ↦ kolmogorov3DInit (Function.update x 1 s) 1) =
        fun s ↦ (Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 2)) *
          Real.sin (2 * Real.pi * s) := by
      ext s
      simp only [kolmogorov3DInit_def, Matrix.cons_val_one, Matrix.cons_val_zero,
        Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]; ring
    rw [hfun, deriv_const_mul_sin_mul]; ring
  have hd2 : partialDeriv 2 (fun y ↦ kolmogorov3DInit y 2) x =
      -Real.pi * Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) *
        Real.sin (2 * Real.pi * x 2) := by
    rw [partialDeriv_def]
    have hfun : (fun s ↦ kolmogorov3DInit (Function.update x 2 s) 2) =
        fun s ↦ (Real.sin (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1) / 2) *
          Real.cos (2 * Real.pi * s) := by
      ext s
      simp only [kolmogorov3DInit_def, Matrix.cons_val_two, Function.update_self,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      dsimp [Matrix.vecHead, Matrix.vecTail]; ring
    rw [hfun, deriv_const_mul_cos_mul]; ring
  rw [hd0, hd1, hd2]; ring

private theorem cos_two_pi_add_one (t : ℝ) :
    Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := by
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]

private theorem sin_two_pi_add_one (t : ℝ) :
    Real.sin (2 * Real.pi * (t + 1)) = Real.sin (2 * Real.pi * t) := by
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- The 3D Kolmogorov initial velocity field `kolmogorov3DInit` is $1$-periodic along every
Cartesian coordinate axis. -/
theorem kolmogorov3DInit_periodic :
    IsPeriodicVector 1 kolmogorov3DInit := by
  rw [isPeriodicVector_def]; intro x i; ext j
  refine fin3_cases (fun i' ↦ kolmogorov3DInit (Function.update x i' (x i' + 1)) j =
      kolmogorov3DInit x j) ?_ ?_ ?_ i <;>
    refine fin3_cases (fun j' ↦ kolmogorov3DInit (Function.update x _ (x _ + 1)) j' =
      kolmogorov3DInit x j') ?_ ?_ ?_ j <;>
    simp [kolmogorov3DInit_def, cos_two_pi_add_one, sin_two_pi_add_one]

/-- The 3D Kolmogorov initial velocity field `kolmogorov3DInit` is smooth ($C^\infty$). -/
theorem kolmogorov3DInit_smooth :
    ContDiff ℝ (⊤ : ℕ∞) kolmogorov3DInit := by
  rw [contDiff_pi]
  have hc (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ Real.cos (2 * Real.pi * x i)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) i))
  have hs (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ Real.sin (2 * Real.pi * x i)) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) i))
  refine fin3_cases _ (((hc 0).mul (hc 1)).mul (hs 2) |>.div_const 2)
    (((hs 0).mul (hs 1)).mul (hs 2)) (((hs 0).mul (hc 1)).mul (hc 2) |>.div_const 2)

/-! ### 4. Ultra-Chaotic Initial Conditions -/

/-- Unperturbed macroscopic base stream function
$\Phi_0(x, y) = -\frac{1}{2}[\cos(4x+4y) + \cos(4x-4y) + \sin(4x+4y)]$ for the ultra-chaotic
2D Kolmogorov flow family. -/
noncomputable def kolmogorov2DUltraBase (x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Real.cos (4 * x + 4 * y) + Real.cos (4 * x - 4 * y) + Real.sin (4 * x + 4 * y))

/-- First ultra-chaotic initial condition $\Phi_{1,0}(x, y)$ with $O(10^{-10})$ perturbation
invariant under $s_4$. -/
noncomputable def kolmogorov2DUltraInit1 (x y : ℝ) : ℝ :=
  kolmogorov2DUltraBase x y + (10 : ℝ) ^ (-10 : ℤ) * (Real.sin (x + y) + Real.sin (x - y))

/-- Second ultra-chaotic initial condition $\Phi_{2,0}(x, y)$ with $O(10^{-10})$ perturbation
invariant under $s_5$. -/
noncomputable def kolmogorov2DUltraInit2 (x y : ℝ) : ℝ :=
  kolmogorov2DUltraBase x y + (10 : ℝ) ^ (-10 : ℤ) * (Real.sin (2 * x + y) + Real.sin (2 * x - y))

/-- Third ultra-chaotic initial condition $\Phi_{3,0}(x, y)$ with $O(10^{-10})$ perturbation
invariant under $s_6$. -/
noncomputable def kolmogorov2DUltraInit3 (x y : ℝ) : ℝ :=
  kolmogorov2DUltraBase x y + (10 : ℝ) ^ (-10 : ℤ) * (Real.sin (4 * x + y) + Real.sin (4 * x - y))

/-- Translation symmetry $s_4 \circ \psi(x, y) = \psi(x + \pi, y + \pi)$. -/
noncomputable def symS4 (ψ : StreamField2) (x y : ℝ) : ℝ := ψ (x + Real.pi) (y + Real.pi)

/-- Translation symmetry $s_5 \circ \psi(x, y) = \psi(x + \pi/2, y + \pi)$. -/
noncomputable def symS5 (ψ : StreamField2) (x y : ℝ) : ℝ := ψ (x + Real.pi / 2) (y + Real.pi)

/-- Translation symmetry $s_6 \circ \psi(x, y) = \psi(x + \pi/2, y)$. -/
noncomputable def symS6 (ψ : StreamField2) (x y : ℝ) : ℝ := ψ (x + Real.pi / 2) y

private theorem kolmogorov2DUltraBase_symS4 :
    symS4 kolmogorov2DUltraBase = kolmogorov2DUltraBase := by
  ext x y; simp only [symS4, kolmogorov2DUltraBase]
  rw [show 4 * (x + Real.pi) + 4 * (y + Real.pi) =
      4 * x + 4 * y + ((4 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 4 * (x + Real.pi) - 4 * (y + Real.pi) = 4 * x - 4 * y by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private theorem kolmogorov2DUltraBase_symS5 :
    symS5 kolmogorov2DUltraBase = kolmogorov2DUltraBase := by
  ext x y; simp only [symS5, kolmogorov2DUltraBase]
  rw [show 4 * (x + Real.pi / 2) + 4 * (y + Real.pi) =
      4 * x + 4 * y + ((3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 4 * (x + Real.pi / 2) - 4 * (y + Real.pi) = 4 * x - 4 * y - 2 * Real.pi by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_sub_two_pi]

private theorem kolmogorov2DUltraBase_symS6 :
    symS6 kolmogorov2DUltraBase = kolmogorov2DUltraBase := by
  ext x y; simp only [symS6, kolmogorov2DUltraBase]
  rw [show 4 * (x + Real.pi / 2) + 4 * y = 4 * x + 4 * y + 2 * Real.pi by ring,
    show 4 * (x + Real.pi / 2) - 4 * y = 4 * x - 4 * y + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- $\Phi_{1,0}$ is invariant under $s_4$. -/
theorem kolmogorov2DUltraInit1_symS4 :
    symS4 kolmogorov2DUltraInit1 = kolmogorov2DUltraInit1 := by
  ext x y
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS4 x) y
  simp only [symS4, kolmogorov2DUltraInit1] at hbase ⊢
  rw [hbase, show x + Real.pi + (y + Real.pi) = (x + y) + 2 * Real.pi by ring,
    show x + Real.pi - (y + Real.pi) = x - y by ring, Real.sin_add_two_pi]

/-- $\Phi_{1,0}$ is not invariant under $s_5$. -/
theorem kolmogorov2DUltraInit1_not_symS5 :
    symS5 kolmogorov2DUltraInit1 ≠ kolmogorov2DUltraInit1 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS5 0) 0
  simp only [symS5, kolmogorov2DUltraInit1, zero_add, sub_zero, Real.sin_zero, add_zero,
    mul_zero] at h00 hbase
  rw [hbase, show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.sin_add_pi, Real.sin_neg,
    Real.sin_pi_div_two] at h00
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
  linarith

/-- $\Phi_{1,0}$ is not invariant under $s_6$. -/
theorem kolmogorov2DUltraInit1_not_symS6 :
    symS6 kolmogorov2DUltraInit1 ≠ kolmogorov2DUltraInit1 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS6 0) 0
  simp only [symS6, kolmogorov2DUltraInit1, zero_add, sub_zero, add_zero, Real.sin_zero,
    Real.sin_pi_div_two, mul_zero] at h00 hbase
  rw [hbase] at h00
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
  linarith

/-- $\Phi_{2,0}$ is invariant under $s_5$. -/
theorem kolmogorov2DUltraInit2_symS5 :
    symS5 kolmogorov2DUltraInit2 = kolmogorov2DUltraInit2 := by
  ext x y
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS5 x) y
  simp only [symS5, kolmogorov2DUltraInit2] at hbase ⊢
  rw [hbase, show 2 * (x + Real.pi / 2) + (y + Real.pi) = (2 * x + y) + 2 * Real.pi by ring,
    show 2 * (x + Real.pi / 2) - (y + Real.pi) = 2 * x - y by ring, Real.sin_add_two_pi]

/-- $\Phi_{2,0}$ is not invariant under $s_4$. -/
theorem kolmogorov2DUltraInit2_not_symS4 :
    symS4 kolmogorov2DUltraInit2 ≠ kolmogorov2DUltraInit2 := by
  intro h
  have hpt := congr_fun (congr_fun h (Real.pi / 4)) 0
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS4 (Real.pi / 4)) 0
  simp only [symS4, kolmogorov2DUltraInit2] at hpt hbase
  rw [hbase, show 2 * (Real.pi / 4 + Real.pi) + (0 + Real.pi) =
      (Real.pi / 2 + Real.pi) + 2 * Real.pi by ring, Real.sin_add_two_pi,
    show 2 * (Real.pi / 4 + Real.pi) - (0 + Real.pi) = Real.pi / 2 + Real.pi by ring,
    show 2 * (Real.pi / 4) + 0 = Real.pi / 2 by ring,
    show 2 * (Real.pi / 4) - 0 = Real.pi / 2 by ring, Real.sin_add_pi, Real.sin_pi_div_two] at hpt
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
  linarith

/-- $\Phi_{2,0}$ is not invariant under $s_6$. -/
theorem kolmogorov2DUltraInit2_not_symS6 :
    symS6 kolmogorov2DUltraInit2 ≠ kolmogorov2DUltraInit2 := by
  intro h
  have hpt := congr_fun (congr_fun h (Real.pi / 4)) 0
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS6 (Real.pi / 4)) 0
  simp only [symS6, kolmogorov2DUltraInit2] at hpt hbase
  rw [hbase, show 2 * (Real.pi / 4 + Real.pi / 2) + 0 = Real.pi / 2 + Real.pi by ring,
    show 2 * (Real.pi / 4 + Real.pi / 2) - 0 = Real.pi / 2 + Real.pi by ring,
    show 2 * (Real.pi / 4) + 0 = Real.pi / 2 by ring,
    show 2 * (Real.pi / 4) - 0 = Real.pi / 2 by ring, Real.sin_add_pi, Real.sin_pi_div_two] at hpt
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
  linarith

/-- $\Phi_{3,0}$ is invariant under $s_6$. -/
theorem kolmogorov2DUltraInit3_symS6 :
    symS6 kolmogorov2DUltraInit3 = kolmogorov2DUltraInit3 := by
  ext x y
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS6 x) y
  simp only [symS6, kolmogorov2DUltraInit3] at hbase ⊢
  rw [hbase, show 4 * (x + Real.pi / 2) + y = (4 * x + y) + 2 * Real.pi by ring,
    show 4 * (x + Real.pi / 2) - y = (4 * x - y) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- $\Phi_{3,0}$ is not invariant under $s_4$. -/
theorem kolmogorov2DUltraInit3_not_symS4 :
    symS4 kolmogorov2DUltraInit3 ≠ kolmogorov2DUltraInit3 := by
  intro h
  have hpt := congr_fun (congr_fun h (Real.pi / 8)) 0
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS4 (Real.pi / 8)) 0
  simp only [symS4, kolmogorov2DUltraInit3] at hpt hbase
  rw [hbase, show 4 * (Real.pi / 8 + Real.pi) + (0 + Real.pi) =
      (Real.pi / 2 + Real.pi) + ((2 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi,
    show 4 * (Real.pi / 8 + Real.pi) - (0 + Real.pi) =
      (Real.pi / 2 + Real.pi) + ((1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi, show 4 * (Real.pi / 8) + 0 = Real.pi / 2 by ring,
    show 4 * (Real.pi / 8) - 0 = Real.pi / 2 by ring, Real.sin_add_pi, Real.sin_pi_div_two] at hpt
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
  linarith

/-- $\Phi_{3,0}$ is not invariant under $s_5$. -/
theorem kolmogorov2DUltraInit3_not_symS5 :
    symS5 kolmogorov2DUltraInit3 ≠ kolmogorov2DUltraInit3 := by
  intro h
  have hpt := congr_fun (congr_fun h (Real.pi / 8)) 0
  have hbase := congr_fun (congr_fun kolmogorov2DUltraBase_symS5 (Real.pi / 8)) 0
  simp only [symS5, kolmogorov2DUltraInit3] at hpt hbase
  rw [hbase, show 4 * (Real.pi / 8 + Real.pi / 2) + (0 + Real.pi) =
      (Real.pi / 2 + Real.pi) + ((1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi,
    show 4 * (Real.pi / 8 + Real.pi / 2) - (0 + Real.pi) = Real.pi / 2 + Real.pi by ring,
    show 4 * (Real.pi / 8) + 0 = Real.pi / 2 by ring,
    show 4 * (Real.pi / 8) - 0 = Real.pi / 2 by ring, Real.sin_add_pi, Real.sin_pi_div_two] at hpt
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-10 : ℤ) := by positivity
  linarith

private theorem abs_ultraPerturb_le (a b : ℝ) :
    |(10 : ℝ) ^ (-10 : ℤ) * (Real.sin a + Real.sin b)| ≤ 2 * (10 : ℝ) ^ (-10 : ℤ) := by
  have hpos : 0 ≤ (10 : ℝ) ^ (-10 : ℤ) := by positivity
  rw [abs_mul, abs_of_nonneg hpos]
  have hsum : |Real.sin a + Real.sin b| ≤ 2 := by
    calc |Real.sin a + Real.sin b| ≤ |Real.sin a| + |Real.sin b| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one a) (Real.abs_sin_le_one b)
      _ = 2 := by norm_num
  linarith [mul_le_mul_of_nonneg_left hsum hpos]

private theorem abs_ultraDiff_le (x y a b c d : ℝ) :
    |(kolmogorov2DUltraBase x y + (10 : ℝ) ^ (-10 : ℤ) * (Real.sin a + Real.sin b)) -
        (kolmogorov2DUltraBase x y + (10 : ℝ) ^ (-10 : ℤ) * (Real.sin c + Real.sin d))| ≤
      4 * (10 : ℝ) ^ (-10 : ℤ) := by
  rw [show (kolmogorov2DUltraBase x y + (10 : ℝ) ^ (-10 : ℤ) * (Real.sin a + Real.sin b)) -
      (kolmogorov2DUltraBase x y + (10 : ℝ) ^ (-10 : ℤ) * (Real.sin c + Real.sin d)) =
      (10 : ℝ) ^ (-10 : ℤ) * (Real.sin a + Real.sin b) -
        (10 : ℝ) ^ (-10 : ℤ) * (Real.sin c + Real.sin d) by ring]
  linarith [abs_sub ((10 : ℝ) ^ (-10 : ℤ) * (Real.sin a + Real.sin b))
      ((10 : ℝ) ^ (-10 : ℤ) * (Real.sin c + Real.sin d)),
    abs_ultraPerturb_le a b, abs_ultraPerturb_le c d]

/-- Uniform closeness bound $|\Phi_{1,0}(x, y) - \Phi_{2,0}(x, y)| \le 4 \times 10^{-10}$. -/
theorem abs_kolmogorov2DUltraInit1_sub_init2_le (x y : ℝ) :
    |kolmogorov2DUltraInit1 x y - kolmogorov2DUltraInit2 x y| ≤ 4 * (10 : ℝ) ^ (-10 : ℤ) :=
  abs_ultraDiff_le x y (x + y) (x - y) (2 * x + y) (2 * x - y)

/-- Uniform closeness bound $|\Phi_{1,0}(x, y) - \Phi_{3,0}(x, y)| \le 4 \times 10^{-10}$. -/
theorem abs_kolmogorov2DUltraInit1_sub_init3_le (x y : ℝ) :
    |kolmogorov2DUltraInit1 x y - kolmogorov2DUltraInit3 x y| ≤ 4 * (10 : ℝ) ^ (-10 : ℤ) :=
  abs_ultraDiff_le x y (x + y) (x - y) (4 * x + y) (4 * x - y)

/-- Uniform closeness bound $|\Phi_{2,0}(x, y) - \Phi_{3,0}(x, y)| \le 4 \times 10^{-10}$. -/
theorem abs_kolmogorov2DUltraInit2_sub_init3_le (x y : ℝ) :
    |kolmogorov2DUltraInit2 x y - kolmogorov2DUltraInit3 x y| ≤ 4 * (10 : ℝ) ^ (-10 : ℤ) :=
  abs_ultraDiff_le x y (2 * x + y) (2 * x - y) (4 * x + y) (4 * x - y)

/-- Indexed family $\{\Phi_{1,0}, \Phi_{2,0}, \Phi_{3,0}\}$ of ultra-chaotic initial flows. -/
noncomputable def kolmogorov2DUltraInit (i : Fin 3) (x y : ℝ) : ℝ :=
  match i with
  | 0 => kolmogorov2DUltraInit1 x y
  | 1 => kolmogorov2DUltraInit2 x y
  | 2 => kolmogorov2DUltraInit3 x y

/-- Uniform pairwise closeness bound $|\Phi_{i,0}(x, y) - \Phi_{j,0}(x, y)| \le 4 \times 10^{-10}$
for all $i, j \in \{0, 1, 2\}$ and $(x, y) \in \mathbb{R}^2$. -/
theorem abs_kolmogorov2DUltraInit_sub_le (i j : Fin 3) (x y : ℝ) :
    |kolmogorov2DUltraInit i x y - kolmogorov2DUltraInit j x y| ≤ 4 * (10 : ℝ) ^ (-10 : ℤ) := by
  refine fin3_cases (fun i' ↦ ∀ j', |kolmogorov2DUltraInit i' x y - kolmogorov2DUltraInit j' x y| ≤
    4 * (10 : ℝ) ^ (-10 : ℤ)) ?_ ?_ ?_ i j
  · refine fin3_cases (fun j' ↦ |kolmogorov2DUltraInit 0 x y - kolmogorov2DUltraInit j' x y| ≤
      4 * (10 : ℝ) ^ (-10 : ℤ)) ?_ (abs_kolmogorov2DUltraInit1_sub_init2_le x y)
      (abs_kolmogorov2DUltraInit1_sub_init3_le x y)
    simp [sub_self, abs_zero]
  · refine fin3_cases (fun j' ↦ |kolmogorov2DUltraInit 1 x y - kolmogorov2DUltraInit j' x y| ≤
      4 * (10 : ℝ) ^ (-10 : ℤ)) ?_ ?_ (abs_kolmogorov2DUltraInit2_sub_init3_le x y)
    · rw [abs_sub_comm]; exact abs_kolmogorov2DUltraInit1_sub_init2_le x y
    · simp [sub_self, abs_zero]
  · refine fin3_cases (fun j' ↦ |kolmogorov2DUltraInit 2 x y - kolmogorov2DUltraInit j' x y| ≤
      4 * (10 : ℝ) ^ (-10 : ℤ)) ?_ ?_ ?_
    · rw [abs_sub_comm]; exact abs_kolmogorov2DUltraInit1_sub_init3_le x y
    · rw [abs_sub_comm]; exact abs_kolmogorov2DUltraInit2_sub_init3_le x y
    · simp [sub_self, abs_zero]

/-! ### 5. Noise-Expansion Cascade Hierarchy and Source Erratum -/

/-- Two-parameter perturbed initial stream function
$\psi(x, y, 0) = -\frac{1}{2}[\cos(x+y)+\cos(x-y)] + \delta_1 \sin(x+y) + \delta_2 \sin(2x+y)$
for the noise-expansion cascade in 2D Kolmogorov flow. -/
noncomputable def kolmogorov2DNECInit (δ₁ δ₂ x y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Real.cos (x + y) + Real.cos (x - y)) +
    δ₁ * Real.sin (x + y) + δ₂ * Real.sin (2 * x + y)

theorem kolmogorov2DNECInit_def (δ₁ δ₂ x y : ℝ) :
    kolmogorov2DNECInit δ₁ δ₂ x y =
      -(1 / 2 : ℝ) * (Real.cos (x + y) + Real.cos (x - y)) +
        δ₁ * Real.sin (x + y) + δ₂ * Real.sin (2 * x + y) := by rfl

/-- Stage 0 ($\delta_1 = 0, \delta_2 = 0$): `kolmogorov2DNECInit 0 0` preserves `symS1`. -/
theorem kolmogorov2DNECInit_zero_symS1 :
    symS1 (kolmogorov2DNECInit 0 0) = kolmogorov2DNECInit 0 0 := by
  have hfun : kolmogorov2DNECInit 0 0 = kolmogorov2DInit1 := by
    ext x y; simp [kolmogorov2DNECInit_def, kolmogorov2DInit1_def]
  rw [hfun]; exact kolmogorov2DInit1_symS1

/-- Stage 0 ($\delta_1 = 0, \delta_2 = 0$): `kolmogorov2DNECInit 0 0` preserves `symS2`. -/
theorem kolmogorov2DNECInit_zero_symS2 :
    symS2 (kolmogorov2DNECInit 0 0) = kolmogorov2DNECInit 0 0 := by
  have hfun : kolmogorov2DNECInit 0 0 = kolmogorov2DInit1 := by
    ext x y; simp [kolmogorov2DNECInit_def, kolmogorov2DInit1_def]
  rw [hfun]; exact kolmogorov2DInit1_symS2

/-- **Repaired intermediate symmetry** ($\delta_1 \in \mathbb{R}, \delta_2 = 0$): the first
disturbance $\delta_1 \sin(x+y)$ preserves the diagonal translation symmetry `symS1`. -/
theorem kolmogorov2DNECInit_symS1_of_zero (δ₁ : ℝ) :
    symS1 (kolmogorov2DNECInit δ₁ 0) = kolmogorov2DNECInit δ₁ 0 := by
  ext x y
  simp only [symS1_apply, kolmogorov2DNECInit_def, zero_mul, add_zero]
  rw [show x + Real.pi + (y + Real.pi) = (x + y) + 2 * Real.pi by ring,
    show x + Real.pi - (y + Real.pi) = x - y by ring, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **Counterexample to literal rotation formula** for $\delta_1 \ne 0, \delta_2 = 0$: whenever
$\delta_1 \ne 0$, `kolmogorov2DNECInit δ₁ 0` fails to be invariant under `symS2`. -/
theorem kolmogorov2DNECInit_not_symS2_of_ne_zero {δ₁ : ℝ} (hδ₁ : δ₁ ≠ 0) :
    symS2 (kolmogorov2DNECInit δ₁ 0) ≠ kolmogorov2DNECInit δ₁ 0 := by
  intro h
  have hpt := congr_fun (congr_fun h (Real.pi / 2)) 0
  simp only [symS2_apply, kolmogorov2DNECInit_def, zero_mul, add_zero, neg_zero, sub_zero,
    Real.cos_neg, Real.sin_neg, Real.sin_pi_div_two, mul_one] at hpt
  apply hδ₁; linarith

/-- Stage 2 ($\delta_2 \ne 0$): the second disturbance $\delta_2 \sin(2x+y)$ destroys the
diagonal translation symmetry `symS1`. -/
theorem kolmogorov2DNECInit_not_symS1_of_ne_zero {δ₁ δ₂ : ℝ} (hδ₂ : δ₂ ≠ 0) :
    symS1 (kolmogorov2DNECInit δ₁ δ₂) ≠ kolmogorov2DNECInit δ₁ δ₂ := by
  intro h
  have hpt := congr_fun (congr_fun h 0) (Real.pi / 2)
  simp only [symS1_apply, kolmogorov2DNECInit_def, zero_add, mul_zero] at hpt
  rw [show Real.pi + (Real.pi / 2 + Real.pi) = Real.pi / 2 + 2 * Real.pi by ring,
    show Real.pi - (Real.pi / 2 + Real.pi) = -(Real.pi / 2) by ring,
    show 2 * Real.pi + (Real.pi / 2 + Real.pi) = (Real.pi / 2 + Real.pi) + 2 * Real.pi by ring,
    show (0 : ℝ) - Real.pi / 2 = -(Real.pi / 2) by ring,
    Real.cos_add_two_pi, Real.cos_neg, Real.sin_add_two_pi, Real.sin_add_two_pi,
    Real.sin_add_pi, Real.sin_pi_div_two] at hpt
  apply hδ₂; linarith

/-- Stage 2 ($\delta_1 \ne 0$): for any $\delta_2 \in \mathbb{R}$, `kolmogorov2DNECInit δ₁ δ₂`
fails to be invariant under the rotation `symS2`. -/
theorem kolmogorov2DNECInit_not_symS2_of_ne_zero_both {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ≠ 0) :
    symS2 (kolmogorov2DNECInit δ₁ δ₂) ≠ kolmogorov2DNECInit δ₁ δ₂ := by
  intro h
  have hpt := congr_fun (congr_fun h (Real.pi / 2)) 0
  simp only [symS2_apply, kolmogorov2DNECInit_def, neg_zero, add_zero, sub_zero,
    Real.cos_neg, Real.sin_neg, Real.sin_pi_div_two, mul_one] at hpt
  rw [show 2 * -(Real.pi / 2) = -Real.pi by ring, show 2 * (Real.pi / 2) = Real.pi by ring,
    Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, add_zero] at hpt
  apply hδ₁; linarith

/-! ### 6. Pressure Temporal Autocorrelation and Permanent Memory -/

/-- Normalized temporal autocorrelation coefficient
$\rho(\tau) = \frac{\langle p(\mathbf{x}, 0) p(\mathbf{x}, \tau) \rangle}
{\langle p^2(\mathbf{x}, 0) \rangle}$ over the spatial cube $[a, b]^3$. -/
noncomputable def pressureAutocorrelation (a b : ℝ) (p : TimeScalarField3) (τ : ℝ) : ℝ :=
  boxAverage3 a b (fun x ↦ p x 0 * p x τ) / boxAverage3 a b (fun x ↦ (p x 0) ^ 2)

theorem pressureAutocorrelation_def (a b : ℝ) (p : TimeScalarField3) (τ : ℝ) :
    pressureAutocorrelation a b p τ =
      boxAverage3 a b (fun x ↦ p x 0 * p x τ) / boxAverage3 a b (fun x ↦ (p x 0) ^ 2) := by rfl

/-- At lag $\tau = 0$, the normalized pressure autocorrelation equals $1$ whenever the initial
mean-square pressure is nonzero. -/
theorem pressureAutocorrelation_zero {a b : ℝ} {p : TimeScalarField3}
    (hnorm : boxAverage3 a b (fun x ↦ (p x 0) ^ 2) ≠ 0) :
    pressureAutocorrelation a b p 0 = 1 := by
  rw [pressureAutocorrelation_def]
  have hsq : (fun x : Vec3 ↦ p x 0 * p x 0) = fun x ↦ (p x 0) ^ 2 := by ext x; rw [sq]
  rw [hsq, div_self hnorm]

/-- Box average over $[a, b]^3$ is invariant under central box inversion
$\mathbf{x} \mapsto (a + b - x_0, a + b - x_1, a + b - x_2)$. -/
theorem boxAverage3_reflection_box (a b : ℝ) (g : ScalarField3) :
    boxAverage3 a b
        (fun x ↦ g ((AxisIsometry3.reflection ![a + b, a + b, a + b]).apply x)) =
      boxAverage3 a b g := by
  simp only [boxAverage3_def]
  congr 1
  have hrefl : ∀ x₀ x₁ x₂ : ℝ,
      (AxisIsometry3.reflection ![a + b, a + b, a + b]).apply ![x₀, x₁, x₂] =
        ![a + b - x₀, a + b - x₁, a + b - x₂] := by
    intro x₀ x₁ x₂
    ext i
    rw [AxisIsometry3.reflection_apply]
    refine fin3_cases (fun k ↦ ![a + b, a + b, a + b] k - ![x₀, x₁, x₂] k =
      ![a + b - x₀, a + b - x₁, a + b - x₂] k) rfl rfl rfl i
  simp only [hrefl]
  have hsub : a + b - b = a ∧ a + b - a = b := ⟨by ring, by ring⟩
  have h2 : ∀ x₀ x₁ : ℝ,
      (∫ x₂ in a..b, g ![a + b - x₀, a + b - x₁, a + b - x₂]) =
        ∫ x₂ in a..b, g ![a + b - x₀, a + b - x₁, x₂] := by
    intro x₀ x₁
    rw [intervalIntegral.integral_comp_sub_left (fun s ↦ g ![a + b - x₀, a + b - x₁, s]) (a + b),
      hsub.1, hsub.2]
  simp_rw [h2]
  have h1 : ∀ x₀ : ℝ,
      (∫ x₁ in a..b, ∫ x₂ in a..b, g ![a + b - x₀, a + b - x₁, x₂]) =
        ∫ x₁ in a..b, ∫ x₂ in a..b, g ![a + b - x₀, x₁, x₂] := by
    intro x₀
    rw [intervalIntegral.integral_comp_sub_left
      (fun s ↦ ∫ x₂ in a..b, g ![a + b - x₀, s, x₂]) (a + b), hsub.1, hsub.2]
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_sub_left
    (fun s ↦ ∫ x₁ in a..b, ∫ x₂ in a..b, g ![s, x₁, x₂]) (a + b), hsub.1, hsub.2]

/-- A scalar field invariant under central box inversion is orthogonal in box average on $[a, b]^3$
to every antisymmetric observable. -/
theorem boxAverage3_mul_eq_zero_of_sym_antisym {a b : ℝ} {φ ψ : ScalarField3}
    (hsym : IsScalarInvariant (AxisIsometry3.reflection ![a + b, a + b, a + b]) φ)
    (hanti : ∀ x : Vec3,
      ψ ((AxisIsometry3.reflection ![a + b, a + b, a + b]).apply x) = -ψ x) :
    boxAverage3 a b (fun x ↦ φ x * ψ x) = 0 := by
  have hfwd := (isScalarInvariant_iff_forward
    (AxisIsometry3.reflection ![a + b, a + b, a + b]) φ).mp hsym
  have hrefl := boxAverage3_reflection_box a b (fun x ↦ φ x * ψ x)
  have hneg : boxAverage3 a b
      (fun x ↦ φ ((AxisIsometry3.reflection ![a + b, a + b, a + b]).apply x) *
        ψ ((AxisIsometry3.reflection ![a + b, a + b, a + b]).apply x)) =
      -boxAverage3 a b (fun x ↦ φ x * ψ x) := by
    have hfun : (fun x : Vec3 ↦
        φ ((AxisIsometry3.reflection ![a + b, a + b, a + b]).apply x) *
          ψ ((AxisIsometry3.reflection ![a + b, a + b, a + b]).apply x)) =
        fun x ↦ -(φ x * ψ x) := by
      ext x; rw [hfwd x, hanti x]; ring
    rw [hfun]
    simp only [boxAverage3_def, intervalIntegral.integral_neg, mul_neg]
  linarith

/-- **Permanent memory of spatial symmetry**: if $p(\cdot, t)$ is invariant under $\tau$ for all
$t \ge 0$, then $p(\cdot, t)$ cannot converge pointwise as $t \to +\infty$ to any spatially
asymmetric limit field $p_\infty$. -/
theorem no_convergence_to_asymmetric_of_isScalarInvariant {τ : AxisIsometry3}
    {p : TimeScalarField3} {pInf : ScalarField3}
    (hinv : ∀ t : ℝ, 0 ≤ t → IsScalarInvariant τ (fun x ↦ p x t))
    (htend : ∀ x : Vec3, Filter.Tendsto (fun t ↦ p x t) Filter.atTop (nhds (pInf x))) :
    IsScalarInvariant τ pInf := by
  refine (isScalarInvariant_iff_forward τ pInf).mpr fun x ↦ ?_
  have hev : ∀ᶠ t : ℝ in Filter.atTop, p (τ.apply x) t = p x t := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact (isScalarInvariant_iff_forward τ (fun y ↦ p y t)).mp (hinv t ht) x
  have hlim1 : Filter.Tendsto (fun t ↦ p (τ.apply x) t) Filter.atTop (nhds (pInf (τ.apply x))) :=
    htend (τ.apply x)
  have hlim2 : Filter.Tendsto (fun t ↦ p (τ.apply x) t) Filter.atTop (nhds (pInf x)) :=
    (htend x).congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### 7. Forced Unsteady Nonlinear 3D Taylor-Green Exact Solution Witness -/

/-- Stationary 3D Taylor-Green cellular vortex profile
$\mathbf{V}(\mathbf{x}) = (\sin x_0 \cos x_1, -\cos x_0 \sin x_1, 0)$. -/
noncomputable def taylorGreenBase (x : Vec3) : Vec3 :=
  ![Real.sin (x 0) * Real.cos (x 1), -Real.cos (x 0) * Real.sin (x 1), 0]

/-- Forced unsteady 3D Taylor-Green velocity field
$\mathbf{u}(\mathbf{x}, t) = (1 + e^{-2t/Re}) \mathbf{V}(\mathbf{x})$. -/
noncomputable def forcedTaylorGreenVel (Re : ℝ) (x : Vec3) (t : ℝ) : Vec3 :=
  (1 + Real.exp (-2 * t / Re)) • taylorGreenBase x

@[simp]
theorem forcedTaylorGreenVel_apply (Re : ℝ) (x : Vec3) (t : ℝ) (j : Fin 3) :
    forcedTaylorGreenVel Re x t j = (1 + Real.exp (-2 * t / Re)) * taylorGreenBase x j := by
  simp [forcedTaylorGreenVel]

/-- Forced unsteady 3D Taylor-Green pressure field
$p(\mathbf{x}, t) = \frac{1}{4}(1 + e^{-2t/Re})^2 (\cos(2x_0) + \cos(2x_1))$. -/
noncomputable def forcedTaylorGreenPress (Re : ℝ) (x : Vec3) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 + Real.exp (-2 * t / Re)) ^ 2 * (Real.cos (2 * x 0) + Real.cos (2 * x 1))

/-- Steady external force $\mathbf{f}(\mathbf{x}) = \frac{2}{Re}\mathbf{V}(\mathbf{x})$
sustaining the unsteady Taylor-Green solution. -/
noncomputable def forcedTaylorGreenForce (Re : ℝ) (x : Vec3) : Vec3 :=
  (2 * Re⁻¹) • taylorGreenBase x

private theorem taylorGreenBase_periodic :
    IsPeriodicVector (2 * Real.pi) taylorGreenBase := by
  rw [isPeriodicVector_def]
  intro x i
  ext j
  refine fin3_cases (fun i' ↦ taylorGreenBase (Function.update x i' (x i' + 2 * Real.pi)) j =
      taylorGreenBase x j) ?_ ?_ ?_ i <;>
    refine fin3_cases (fun j' ↦ taylorGreenBase (Function.update x _ (x _ + 2 * Real.pi)) j' =
      taylorGreenBase x j') ?_ ?_ ?_ j <;>
    simp [taylorGreenBase, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem taylorGreenBase_smooth :
    ContDiff ℝ (⊤ : ℕ∞) taylorGreenBase := by
  rw [contDiff_pi]
  have hs0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ Real.sin (x 0)) :=
    Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 0)
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ Real.cos (x 0)) :=
    Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 0)
  have hs1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ Real.sin (x 1)) :=
    Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 1)
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 ↦ Real.cos (x 1)) :=
    Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 1)
  refine fin3_cases _ (hs0.mul hc1) (hc0.neg.mul hs1) contDiff_const

private theorem taylorGreenBase_pd0 (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ taylorGreenBase y 0) x =
      match i with
      | 0 => Real.cos (x 0) * Real.cos (x 1)
      | 1 => -Real.sin (x 0) * Real.sin (x 1)
      | 2 => 0 := by
  rw [partialDeriv_def]
  refine fin3_cases (fun i' ↦ deriv (fun s ↦ taylorGreenBase (Function.update x i' s) 0) (x i') =
      match i' with
      | 0 => Real.cos (x 0) * Real.cos (x 1)
      | 1 => -Real.sin (x 0) * Real.sin (x 1)
      | 2 => 0) ?_ ?_ ?_ i
  · have h : (fun s ↦ taylorGreenBase (Function.update x 0 s) 0) =
        fun s ↦ Real.cos (x 1) * Real.sin s := by
      ext s
      simp only [taylorGreenBase, Matrix.cons_val_zero, Function.update_self,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      ring
    rw [h, deriv_const_mul_sin]; ring
  · have h : (fun s ↦ taylorGreenBase (Function.update x 1 s) 0) =
        fun s ↦ Real.sin (x 0) * Real.cos s := by
      ext s
      simp only [taylorGreenBase, Matrix.cons_val_zero, Function.update_self,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [h, deriv_const_mul_cos]
  · have h : (fun s ↦ taylorGreenBase (Function.update x 2 s) 0) =
        fun _ ↦ Real.sin (x 0) * Real.cos (x 1) := by
      ext s
      simp only [taylorGreenBase, Matrix.cons_val_zero, Function.update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true]
    rw [h, deriv_const]

private theorem taylorGreenBase_pd1 (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ taylorGreenBase y 1) x =
      match i with
      | 0 => Real.sin (x 0) * Real.sin (x 1)
      | 1 => -Real.cos (x 0) * Real.cos (x 1)
      | 2 => 0 := by
  rw [partialDeriv_def]
  refine fin3_cases (fun i' ↦ deriv (fun s ↦ taylorGreenBase (Function.update x i' s) 1) (x i') =
      match i' with
      | 0 => Real.sin (x 0) * Real.sin (x 1)
      | 1 => -Real.cos (x 0) * Real.cos (x 1)
      | 2 => 0) ?_ ?_ ?_ i
  · have h : (fun s ↦ taylorGreenBase (Function.update x 0 s) 1) =
        fun s ↦ (-Real.sin (x 1)) * Real.cos s := by
      ext s
      simp only [taylorGreenBase, Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_self,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
      ring
    rw [h, deriv_const_mul_cos]; ring
  · have h : (fun s ↦ taylorGreenBase (Function.update x 1 s) 1) =
        fun s ↦ (-Real.cos (x 0)) * Real.sin s := by
      ext s
      simp only [taylorGreenBase, Matrix.cons_val_one, Matrix.cons_val_zero, Function.update_self,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [h, deriv_const_mul_sin]
  · have h : (fun s ↦ taylorGreenBase (Function.update x 2 s) 1) =
        fun _ ↦ -Real.cos (x 0) * Real.sin (x 1) := by
      ext s
      simp only [taylorGreenBase, Matrix.cons_val_one, Matrix.cons_val_zero,
        Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [h, deriv_const]

private theorem taylorGreenBase_pd2_zero (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ taylorGreenBase y 2) x = 0 := by
  rw [partialDeriv_def]
  have h : (fun s ↦ taylorGreenBase (Function.update x i s) 2) = fun _ ↦ 0 := by
    ext s; simp [taylorGreenBase]
  rw [h, deriv_const]

private theorem taylorGreenBase_div_free (x : Vec3) :
    spatialDiv taylorGreenBase x = 0 := by
  rw [spatialDiv_def, Fin.sum_univ_three, taylorGreenBase_pd0, taylorGreenBase_pd1,
    taylorGreenBase_pd2_zero]
  ring

private theorem taylorGreenBase_convective (x : Vec3) (j : Fin 3) :
    convectiveDeriv taylorGreenBase taylorGreenBase x j =
      ![Real.sin (x 0) * Real.cos (x 0), Real.sin (x 1) * Real.cos (x 1), 0] j := by
  rw [convectiveDeriv_apply, Fin.sum_univ_three]
  refine fin3_cases (fun k ↦
      taylorGreenBase x 0 * partialDeriv 0 (fun y ↦ taylorGreenBase y k) x +
          taylorGreenBase x 1 * partialDeriv 1 (fun y ↦ taylorGreenBase y k) x +
        taylorGreenBase x 2 * partialDeriv 2 (fun y ↦ taylorGreenBase y k) x =
      ![Real.sin (x 0) * Real.cos (x 0), Real.sin (x 1) * Real.cos (x 1), 0] k) ?_ ?_ ?_ j
  · rw [taylorGreenBase_pd0 0 x, taylorGreenBase_pd0 1 x, taylorGreenBase_pd0 2 x]
    simp only [taylorGreenBase, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      mul_zero, add_zero]
    calc
      Real.sin (x 0) * Real.cos (x 1) * (Real.cos (x 0) * Real.cos (x 1)) +
          -Real.cos (x 0) * Real.sin (x 1) * (-Real.sin (x 0) * Real.sin (x 1))
        = Real.sin (x 0) * Real.cos (x 0) * (Real.cos (x 1) ^ 2 + Real.sin (x 1) ^ 2) := by ring
      _ = Real.sin (x 0) * Real.cos (x 0) := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · rw [taylorGreenBase_pd1 0 x, taylorGreenBase_pd1 1 x, taylorGreenBase_pd1 2 x]
    simp only [taylorGreenBase, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      mul_zero, add_zero]
    calc
      Real.sin (x 0) * Real.cos (x 1) * (Real.sin (x 0) * Real.sin (x 1)) +
          -Real.cos (x 0) * Real.sin (x 1) * (-Real.cos (x 0) * Real.cos (x 1))
        = Real.sin (x 1) * Real.cos (x 1) * (Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2) := by ring
      _ = Real.sin (x 1) * Real.cos (x 1) := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · rw [taylorGreenBase_pd2_zero 0 x, taylorGreenBase_pd2_zero 1 x, taylorGreenBase_pd2_zero 2 x]
    simp

private theorem taylorGreenBase_laplacian (x : Vec3) (j : Fin 3) :
    vectorLaplacian taylorGreenBase x j = -2 * taylorGreenBase x j := by
  rw [vectorLaplacian_apply, scalarLaplacian_def, Fin.sum_univ_three]
  refine fin3_cases (fun k ↦ partialDeriv2 0 (fun y ↦ taylorGreenBase y k) x +
      partialDeriv2 1 (fun y ↦ taylorGreenBase y k) x +
      partialDeriv2 2 (fun y ↦ taylorGreenBase y k) x = -2 * taylorGreenBase x k) ?_ ?_ ?_ j
  · have h0 : partialDeriv2 0 (fun y ↦ taylorGreenBase y 0) x =
        -Real.sin (x 0) * Real.cos (x 1) := by
      rw [partialDeriv2_def, partialDeriv_def]
      have hfun : (fun s ↦ partialDeriv 0 (fun y ↦ taylorGreenBase y 0) (Function.update x 0 s)) =
          fun s ↦ Real.cos (x 1) * Real.cos s := by
        ext s; rw [taylorGreenBase_pd0]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true]
        ring
      rw [hfun, deriv_const_mul_cos]; ring
    have h1 : partialDeriv2 1 (fun y ↦ taylorGreenBase y 0) x =
        -Real.sin (x 0) * Real.cos (x 1) := by
      rw [partialDeriv2_def, partialDeriv_def]
      have hfun : (fun s ↦ partialDeriv 1 (fun y ↦ taylorGreenBase y 0) (Function.update x 1 s)) =
          fun s ↦ (-Real.sin (x 0)) * Real.sin s := by
        ext s; rw [taylorGreenBase_pd0]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true]
      rw [hfun, deriv_const_mul_sin]
    have h2 : partialDeriv2 2 (fun y ↦ taylorGreenBase y 0) x = 0 := by
      rw [partialDeriv2_def, partialDeriv_def]
      have hfun : (fun s ↦ partialDeriv 2 (fun y ↦ taylorGreenBase y 0) (Function.update x 2 s)) =
          fun _ ↦ 0 := by
        ext s; exact taylorGreenBase_pd0 2 (Function.update x 2 s)
      rw [hfun, deriv_const]
    rw [h0, h1, h2]
    simp only [taylorGreenBase, Matrix.cons_val_zero]; ring
  · have h0 : partialDeriv2 0 (fun y ↦ taylorGreenBase y 1) x =
        Real.cos (x 0) * Real.sin (x 1) := by
      rw [partialDeriv2_def, partialDeriv_def]
      have hfun : (fun s ↦ partialDeriv 0 (fun y ↦ taylorGreenBase y 1) (Function.update x 0 s)) =
          fun s ↦ Real.sin (x 1) * Real.sin s := by
        ext s; rw [taylorGreenBase_pd1]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true]
        ring
      rw [hfun, deriv_const_mul_sin]; ring
    have h1 : partialDeriv2 1 (fun y ↦ taylorGreenBase y 1) x =
        Real.cos (x 0) * Real.sin (x 1) := by
      rw [partialDeriv2_def, partialDeriv_def]
      have hfun : (fun s ↦ partialDeriv 1 (fun y ↦ taylorGreenBase y 1) (Function.update x 1 s)) =
          fun s ↦ (-Real.cos (x 0)) * Real.cos s := by
        ext s; rw [taylorGreenBase_pd1]
        simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true]
      rw [hfun, deriv_const_mul_cos]; ring
    have h2 : partialDeriv2 2 (fun y ↦ taylorGreenBase y 1) x = 0 := by
      rw [partialDeriv2_def, partialDeriv_def]
      have hfun : (fun s ↦ partialDeriv 2 (fun y ↦ taylorGreenBase y 1) (Function.update x 2 s)) =
          fun _ ↦ 0 := by
        ext s; exact taylorGreenBase_pd1 2 (Function.update x 2 s)
      rw [hfun, deriv_const]
    rw [h0, h1, h2]
    simp only [taylorGreenBase, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · have hz (i : Fin 3) : partialDeriv2 i (fun y ↦ taylorGreenBase y 2) x = 0 := by
      rw [partialDeriv2_def, partialDeriv_def]
      have hfun : (fun s ↦ partialDeriv i (fun y ↦ taylorGreenBase y 2) (Function.update x i s)) =
          fun _ ↦ 0 := by
        ext s; exact taylorGreenBase_pd2_zero i (Function.update x i s)
      rw [hfun, deriv_const]
    rw [hz 0, hz 1, hz 2]
    simp [taylorGreenBase]

private theorem forcedTaylorGreenPress_grad (Re : ℝ) (x : Vec3) (t : ℝ) (j : Fin 3) :
    -partialDeriv j (fun y ↦ forcedTaylorGreenPress Re y t) x =
      (1 + Real.exp (-2 * t / Re)) ^ 2 *
        ![Real.sin (x 0) * Real.cos (x 0), Real.sin (x 1) * Real.cos (x 1), 0] j := by
  rw [partialDeriv_def]
  set amp : ℝ := (1 / 4 : ℝ) * (1 + Real.exp (-2 * t / Re)) ^ 2
  refine fin3_cases (fun k ↦ -deriv (fun s ↦ forcedTaylorGreenPress Re (Function.update x k s) t)
      (x k) = (1 + Real.exp (-2 * t / Re)) ^ 2 *
      ![Real.sin (x 0) * Real.cos (x 0), Real.sin (x 1) * Real.cos (x 1), 0] k) ?_ ?_ ?_ j
  · have hfun : (fun s ↦ forcedTaylorGreenPress Re (Function.update x 0 s) t) =
        fun s ↦ amp * Real.cos (2 * s) + amp * Real.cos (2 * x 1) := by
      ext s
      simp only [forcedTaylorGreenPress, amp, Function.update_self, Function.update_of_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true]
      ring
    rw [hfun, deriv_add_const, deriv_const_mul_cos_mul, Real.sin_two_mul]
    simp only [amp, Matrix.cons_val_zero]; ring
  · have hfun : (fun s ↦ forcedTaylorGreenPress Re (Function.update x 1 s) t) =
        fun s ↦ amp * Real.cos (2 * s) + amp * Real.cos (2 * x 0) := by
      ext s
      simp only [forcedTaylorGreenPress, amp, Function.update_self, Function.update_of_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true]
      ring
    rw [hfun, deriv_add_const, deriv_const_mul_cos_mul, Real.sin_two_mul]
    simp only [amp, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · have hfun : (fun s ↦ forcedTaylorGreenPress Re (Function.update x 2 s) t) =
        fun _ ↦ amp * (Real.cos (2 * x 0) + Real.cos (2 * x 1)) := by
      ext s
      simp only [forcedTaylorGreenPress, amp, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true]
    rw [hfun, deriv_const]
    simp

/-- **Non-vacuity witness**: for every nonzero Reynolds number $Re \ne 0$, the forced unsteady 3D
Taylor-Green flow `(forcedTaylorGreenVel Re, forcedTaylorGreenPress Re)` is a genuine, spatially
varying, time-dependent smooth $2\pi$-periodic solution of `IsIncompressibleNS3D`. -/
theorem forcedTaylorGreen_isIncompressibleNS3D {Re : ℝ} (hRe : Re ≠ 0) :
    IsIncompressibleNS3D (2 * Real.pi) Re (forcedTaylorGreenForce Re)
      (forcedTaylorGreenVel Re) (forcedTaylorGreenPress Re) where
  period_pos := mul_pos two_pos Real.pi_pos
  re_ne_zero := hRe
  u_smooth := by
    have htime : ContDiff ℝ (⊤ : ℕ∞) (fun p : Vec3 × ℝ ↦ 1 + Real.exp (-2 * p.2 / Re)) :=
      contDiff_const.add
        (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_snd).div_const Re))
    exact htime.smul (taylorGreenBase_smooth.comp contDiff_fst)
  p_smooth := by
    have htime : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × ℝ ↦ (1 / 4 : ℝ) * (1 + Real.exp (-2 * p.2 / Re)) ^ 2) :=
      contDiff_const.mul
        ((contDiff_const.add
          (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_snd).div_const Re))).pow 2)
    have hspace : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : Vec3 × ℝ ↦ Real.cos (2 * p.1 0) + Real.cos (2 * p.1 1)) :=
      (Real.contDiff_cos.comp
        (contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_fst))).add
        (Real.contDiff_cos.comp
          (contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).comp contDiff_fst)))
    exact htime.mul hspace
  f_smooth := (contDiff_const (c := 2 * Re⁻¹)).smul taylorGreenBase_smooth
  u_periodic := fun t _ ↦ by
    rw [isPeriodicVector_def]; intro x i
    simp only [forcedTaylorGreenVel, (isPeriodicVector_def _ _).mp taylorGreenBase_periodic x i]
  p_periodic := fun t _ ↦ by
    rw [isPeriodicScalar_def]; intro x i; simp only [forcedTaylorGreenPress]; congr 1
    refine fin3_cases (fun k ↦ Real.cos (2 * Function.update x k (x k + 2 * Real.pi) 0) +
        Real.cos (2 * Function.update x k (x k + 2 * Real.pi) 1) =
        Real.cos (2 * x 0) + Real.cos (2 * x 1)) ?_ ?_ ?_ i <;>
      simp only [Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true]
    · have hc := Real.cos_add_nat_mul_two_pi (2 * x 0) 2
      rw [show 2 * (x 0 + 2 * Real.pi) = 2 * x 0 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, hc]
    · have hc := Real.cos_add_nat_mul_two_pi (2 * x 1) 2
      rw [show 2 * (x 1 + 2 * Real.pi) = 2 * x 1 + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, hc]
  f_periodic := by
    rw [isPeriodicVector_def]; intro x i
    simp only [forcedTaylorGreenForce, (isPeriodicVector_def _ _).mp taylorGreenBase_periodic x i]
  incompressible := fun x t _ ↦ by
    rw [spatialDiv_def, Fin.sum_univ_three]
    have hscale (i : Fin 3) :
        partialDeriv i (fun y ↦ forcedTaylorGreenVel Re y t i) x =
          (1 + Real.exp (-2 * t / Re)) * partialDeriv i (fun y ↦ taylorGreenBase y i) x := by
      rw [partialDeriv_def, partialDeriv_def]
      exact deriv_const_mul_field (1 + Real.exp (-2 * t / Re))
    rw [hscale 0, hscale 1, hscale 2, ← mul_add, ← mul_add]
    have hdiv := taylorGreenBase_div_free x
    rw [spatialDiv_def, Fin.sum_univ_three] at hdiv
    rw [hdiv, mul_zero]
  momentum := fun x t j _ ↦ by
    have hdt : deriv (fun s ↦ forcedTaylorGreenVel Re x s j) t =
        (-2 * Re⁻¹ * Real.exp (-2 * t / Re)) * taylorGreenBase x j := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s / Re) (-2 / Re) t := by
        simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).div_const Re
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-2 * s / Re))
          (0 + Real.exp (-2 * t / Re) * (-2 / Re)) t :=
        (hasDerivAt_const t (1 : ℝ)).add h1.exp
      rw [show (fun s ↦ forcedTaylorGreenVel Re x s j) =
          fun s ↦ (1 + Real.exp (-2 * s / Re)) * taylorGreenBase x j from rfl,
        (h2.mul_const (taylorGreenBase x j)).deriv]
      ring
    have hconv : convectiveDeriv (fun y ↦ forcedTaylorGreenVel Re y t)
        (fun y ↦ forcedTaylorGreenVel Re y t) x j =
        (1 + Real.exp (-2 * t / Re)) ^ 2 *
          ![Real.sin (x 0) * Real.cos (x 0), Real.sin (x 1) * Real.cos (x 1), 0] j := by
      rw [convectiveDeriv_apply, Fin.sum_univ_three]
      have hterm (i : Fin 3) :
          forcedTaylorGreenVel Re x t i *
              partialDeriv i (fun y ↦ forcedTaylorGreenVel Re y t j) x =
            (1 + Real.exp (-2 * t / Re)) ^ 2 *
              (taylorGreenBase x i * partialDeriv i (fun y ↦ taylorGreenBase y j) x) := by
        rw [partialDeriv_def, partialDeriv_def]
        have hf : (fun s ↦ forcedTaylorGreenVel Re (Function.update x i s) t j) =
            fun s ↦ (1 + Real.exp (-2 * t / Re)) * taylorGreenBase (Function.update x i s) j := rfl
        rw [hf, deriv_const_mul_field]
        simp only [forcedTaylorGreenVel, Pi.smul_apply, smul_eq_mul]; ring
      rw [hterm 0, hterm 1, hterm 2, ← mul_add, ← mul_add]
      have hc := taylorGreenBase_convective x j
      rw [convectiveDeriv_apply, Fin.sum_univ_three] at hc; rw [hc]
    have hlap : vectorLaplacian (fun y ↦ forcedTaylorGreenVel Re y t) x j =
        (1 + Real.exp (-2 * t / Re)) * (-2 * taylorGreenBase x j) := by
      rw [vectorLaplacian_apply, scalarLaplacian_def, Fin.sum_univ_three]
      have hterm (i : Fin 3) :
          partialDeriv2 i (fun y ↦ forcedTaylorGreenVel Re y t j) x =
            (1 + Real.exp (-2 * t / Re)) * partialDeriv2 i (fun y ↦ taylorGreenBase y j) x := by
        rw [partialDeriv2_def, partialDeriv2_def, partialDeriv_def, partialDeriv_def]
        have h1 : (fun s ↦ partialDeriv i (fun y ↦ forcedTaylorGreenVel Re y t j)
              (Function.update x i s)) =
            fun s ↦ (1 + Real.exp (-2 * t / Re)) *
              partialDeriv i (fun y ↦ taylorGreenBase y j) (Function.update x i s) := by
          ext s; rw [partialDeriv_def, partialDeriv_def]
          exact deriv_const_mul_field (1 + Real.exp (-2 * t / Re))
        rw [h1, deriv_const_mul_field]
      rw [hterm 0, hterm 1, hterm 2, ← mul_add, ← mul_add]
      have hl := taylorGreenBase_laplacian x j
      rw [vectorLaplacian_apply, scalarLaplacian_def, Fin.sum_univ_three] at hl; rw [hl]
    rw [hdt, hconv, forcedTaylorGreenPress_grad, hlap]
    simp only [forcedTaylorGreenForce, Pi.smul_apply, smul_eq_mul]; ring

private theorem taylorGreenBase_reflection_invariant :
    IsVectorInvariant (AxisIsometry3.reflection ![0, 0, 0]) taylorGreenBase := by
  refine (isVectorInvariant_iff_forward (AxisIsometry3.reflection ![0, 0, 0]) _).mpr fun x j ↦ ?_
  have h0 : (AxisIsometry3.reflection ![0, 0, 0]).apply x 0 = -x 0 := by
    rw [AxisIsometry3.reflection_apply]; simp
  have h1 : (AxisIsometry3.reflection ![0, 0, 0]).apply x 1 = -x 1 := by
    rw [AxisIsometry3.reflection_apply]; simp
  refine fin3_cases (fun k ↦ taylorGreenBase ((AxisIsometry3.reflection ![0, 0, 0]).apply x) k =
      ((AxisIsometry3.reflection ![0, 0, 0]).sign k : ℝ) * taylorGreenBase x k) ?_ ?_ ?_ j
  · simp only [taylorGreenBase, Matrix.cons_val_zero, reflection_sign_cast, h0, h1,
      Real.sin_neg, Real.cos_neg]; ring
  · simp only [taylorGreenBase, Matrix.cons_val_one, Matrix.cons_val_zero, reflection_sign_cast,
      h0, h1, Real.sin_neg, Real.cos_neg]; ring
  · simp [taylorGreenBase, reflection_sign_cast]

private theorem taylorGreenBase_halfPeriod_invariant :
    IsVectorInvariant (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]) taylorGreenBase := by
  refine (isVectorInvariant_iff_forward
    (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]) _).mpr fun x j ↦ ?_
  have h0 : (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]).apply x 0 = x 0 + Real.pi := by
    rw [AxisIsometry3.translation_apply]; rfl
  have h1 : (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]).apply x 1 = x 1 + Real.pi := by
    rw [AxisIsometry3.translation_apply]; rfl
  refine fin3_cases (fun k ↦
      taylorGreenBase ((AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]).apply x) k =
      ((AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]).sign k : ℝ) *
        taylorGreenBase x k) ?_ ?_ ?_ j
  · simp only [taylorGreenBase, Matrix.cons_val_zero, translation_sign_cast, h0, h1,
      Real.sin_add_pi, Real.cos_add_pi]; ring
  · simp only [taylorGreenBase, Matrix.cons_val_one, Matrix.cons_val_zero, translation_sign_cast,
      h0, h1, Real.sin_add_pi, Real.cos_add_pi]; ring
  · simp [taylorGreenBase, translation_sign_cast]

/-- The forced unsteady 3D Taylor-Green velocity is vector-invariant under coordinate reflection
$x \mapsto -x$ at every time $t$. -/
theorem forcedTaylorGreenVel_reflection_invariant (Re t : ℝ) :
    IsVectorInvariant (AxisIsometry3.reflection ![0, 0, 0])
      (fun x ↦ forcedTaylorGreenVel Re x t) := by
  have hbase := (isVectorInvariant_iff_forward
    (AxisIsometry3.reflection ![0, 0, 0]) taylorGreenBase).mp taylorGreenBase_reflection_invariant
  refine (isVectorInvariant_iff_forward (AxisIsometry3.reflection ![0, 0, 0]) _).mpr fun x j ↦ ?_
  simp only [forcedTaylorGreenVel, Pi.smul_apply, smul_eq_mul, hbase x j]; ring

/-- The forced unsteady 3D Taylor-Green velocity is vector-invariant under half-period diagonal
translation $x \mapsto x + (\pi, \pi, \pi)$ at every time $t$. -/
theorem forcedTaylorGreenVel_halfPeriod_invariant (Re t : ℝ) :
    IsVectorInvariant (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi])
      (fun x ↦ forcedTaylorGreenVel Re x t) := by
  have hbase := (isVectorInvariant_iff_forward
    (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]) taylorGreenBase).mp
    taylorGreenBase_halfPeriod_invariant
  refine (isVectorInvariant_iff_forward
    (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]) _).mpr fun x j ↦ ?_
  simp only [forcedTaylorGreenVel, Pi.smul_apply, smul_eq_mul, hbase x j]; ring

/-- The steady external force sustaining the Taylor-Green solution is vector-invariant under both
coordinate reflection $x \mapsto -x$ and half-period translation $x \mapsto x + (\pi, \pi, \pi)$. -/
theorem forcedTaylorGreenForce_invariant (Re : ℝ) :
    IsVectorInvariant (AxisIsometry3.reflection ![0, 0, 0]) (forcedTaylorGreenForce Re) ∧
      IsVectorInvariant (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi])
        (forcedTaylorGreenForce Re) := by
  have hb1 := (isVectorInvariant_iff_forward
    (AxisIsometry3.reflection ![0, 0, 0]) taylorGreenBase).mp taylorGreenBase_reflection_invariant
  have hb2 := (isVectorInvariant_iff_forward
    (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]) taylorGreenBase).mp
    taylorGreenBase_halfPeriod_invariant
  constructor
  · refine (isVectorInvariant_iff_forward (AxisIsometry3.reflection ![0, 0, 0]) _).mpr fun x j ↦ ?_
    simp only [forcedTaylorGreenForce, Pi.smul_apply, smul_eq_mul, hb1 x j]; ring
  · refine (isVectorInvariant_iff_forward
      (AxisIsometry3.translation ![Real.pi, Real.pi, Real.pi]) _).mpr fun x j ↦ ?_
    simp only [forcedTaylorGreenForce, Pi.smul_apply, smul_eq_mul, hb2 x j]; ring

end Papers.arxiv_2610_33115
