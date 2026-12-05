module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Moiola, Nicola Galante, Emile
   Parolin, "Trefftz methods with evanescent plane waves", arXiv:2604.18175,
   https://arxiv.org/abs/2604.18175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Definitions for "Trefftz methods with evanescent plane waves" (`arXiv:2604.18175`)

This module formalizes the core mathematical definitions and structures from
Andrea Moiola, Nicola Galante, and Emile Parolin, *Trefftz methods with evanescent plane waves*,
`arXiv:2604.18175`:

1. **Helmholtz equation and propagative plane waves (§1)**:
   - `unitBall` and `unitSphere` in `EuclideanSpace ℝ (Fin n)`.
   - `helmholtzOp`, `IsHelmholtzSolution`, and `IsHelmholtzSolutionOn` for the homogeneous
     Helmholtz equation $\Delta u + \kappa^2 u = 0$ (`\eqref{eq:Helmholtz}`).
   - `ppw` for propagative plane waves $\mathbf{x} \mapsto e^{i \kappa \mathbf{d} \cdot \mathbf{x}}$
     (`\eqref{eq:PPW}`) and `ppwCombo` for finite linear combinations $\sum_{p=1}^P \mu_p
     e^{i \kappa \mathbf{d}_p \cdot \mathbf{x}}$.
   - `coeffNorm` ($\|\boldsymbol{\mu}\|_{\mathbb{C}^P}$) and `coeffL1Norm`
     ($\|\boldsymbol{\mu}\|_{\ell^1}$).

2. **Sobolev $H^1(B)$ norm and inner product on the unit ball (§2)**:
   - `coordPartial`, `h1PointwiseNormSq`, `h1BallNormSq`, `h1BallNorm` ($\|u\|_{H^1(B)}$),
     `h1PointwiseInner`, and `h1BallInner` ($\langle u, v \rangle_{H^1(B)}$).

3. **Evanescent plane waves (§3)**:
   - `complexDot` ($\mathbf{d} \cdot \mathbf{x}$), `complexDotSelf` ($\mathbf{d} \cdot \mathbf{d}
     = \sum_{j=1}^n d_j^2$), and `IsEPWVector` ($\mathbf{d} \cdot \mathbf{d} = 1$).
   - `reVec` ($\Re(\mathbf{d})$), `imVec` ($\Im(\mathbf{d})$), and `realToComplexVec`.
   - `epw` for evanescent plane waves $\mathbf{x} \mapsto e^{i \kappa \mathbf{d} \cdot \mathbf{x}}$
     (`\eqref{eq:EPW}`).
   - `epwZeta` ($\zeta = \sqrt{1 + \eta^2}$), `epwComplexDir` ($\mathbf{d} = \zeta \mathbf{p} +
     i \eta \mathbf{e}$), `epwParam` ($\mathrm{EW}_{[\mathbf{p}, \mathbf{e}, \eta]}(\mathbf{x}) =
     e^{i \kappa \zeta \mathbf{p} \cdot \mathbf{x}} e^{-\kappa \eta \mathbf{e} \cdot \mathbf{x}}$,
     `\eqref{eq:EWy}`), `epwPropDir` ($\mathbf{p}$), `epwEvanDir` ($\mathbf{e}$), `epwStrength`
     ($\eta$), and `epwApparentStrength` ($\zeta$).

4. **EPW selection and 2D/3D sampling recipes (§4)**:
   - `propDir2D`, `evanDir2D`, and `epw2D` for the 2D polar parametrization.
   - `fourierTruncation2D` ($L = P / 4$), `fourierTruncation3D` ($L = \sqrt{P / 8}$),
     `sampledZeta2D`, `sampledEta`, and `sampledZeta3D`.
   - `SamplePoint2D`, `IsValidSamplePoint2D`, `sampledEPW2D`, `cellSupNorm`,
     `normalizedSampledEPW2D`, and `discreteEPWSpace2D` ($\mathbb{T}_P(K)$, `\eqref{eq:EPWspace}`).

5. **Ultraweak Variational Formulation (UWVF) and truncated SVD regularization (§5)**:
   - `robinTracePlus`, `robinTraceMinus`, `robinTracePlusVal`, `robinTraceMinusVal`
     ($\gamma_\pm^K v = \pm \partial_{\mathbf{n}_K} v - i \kappa \sigma v$).
   - `uwvfLocalDiagIntegrand`, `uwvfCouplingIntegrand`, and `uwvfRhsIntegrand` (`\eqref{eq:UWVF}`).
   - `truncatedSingularInv`, `truncatedSigmaPinverse` ($\mathbf{\Sigma}_{K,\epsilon}^\dagger$),
     `svdSigmaMatrix` ($\mathbf{\Sigma}_K$), `truncatedBlockPinverse`
     ($\mathbf{D}_{K,\epsilon}^\dagger = \mathbf{V}_K \mathbf{\Sigma}_{K,\epsilon}^\dagger
     \mathbf{U}_K^*$), `regularizedUWVFLhs`, `regularizedUWVFRhs`, and
     `IsRegularizedUWVFSolution` (`\eqref{eq:LSEreg}`).
-/

public section

namespace Papers.arxiv_2604_18175

open MeasureTheory Complex InnerProductSpace Laplacian
open scoped RealInnerProductSpace Matrix ContDiff

/-! ## §1. Domain, Helmholtz Equation, and Propagative Plane Waves -/

/-- The open unit ball $B = \{\mathbf{x} \in \mathbb{R}^n : |\mathbf{x}| < 1\}$ in
$\mathbb{R}^n$. -/
noncomputable def unitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball 0 1

theorem unitBall_def (n : ℕ) :
    unitBall n = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by rfl

@[simp]
theorem mem_unitBall_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ unitBall n ↔ ‖x‖ < 1 := by
  simp [unitBall]

/-- The unit sphere $\mathbb{S}^{n-1} = \{\mathbf{v} \in \mathbb{R}^n : |\mathbf{v}| = 1\}$ in
$\mathbb{R}^n$ (Section 1, line 77). -/
noncomputable def unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1

theorem unitSphere_def (n : ℕ) :
    unitSphere n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by rfl

@[simp]
theorem mem_unitSphere_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ unitSphere n ↔ ‖v‖ = 1 := by
  simp [unitSphere]

/-- The homogeneous Helmholtz differential operator $(\Delta + \kappa^2) u(\mathbf{x}) =
\Delta u(\mathbf{x}) + \kappa^2 u(\mathbf{x})$ (`\eqref{eq:Helmholtz}`, Section 1, line 68). -/
noncomputable def helmholtzOp {n : ℕ} (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Δ u x + (κ : ℂ) ^ 2 * u x

@[simp]
theorem helmholtzOp_apply {n : ℕ} (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    helmholtzOp κ u x = Δ u x + (κ : ℂ) ^ 2 * u x := by rfl

/-- A smooth ($C^\infty(\mathbb{R}^n)$) global solution of the homogeneous Helmholtz equation
$\Delta u + \kappa^2 u = 0$ on $\mathbb{R}^n$ (`\eqref{eq:Helmholtz}`, Section 1, line 68 and
Section 2, Theorem 1). -/
def IsHelmholtzSolution {n : ℕ} (κ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiff ℝ ⊤ u ∧ ∀ x : EuclideanSpace ℝ (Fin n), helmholtzOp κ u x = 0

theorem isHelmholtzSolution_iff {n : ℕ} (κ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsHelmholtzSolution κ u ↔
      ContDiff ℝ ⊤ u ∧ ∀ x : EuclideanSpace ℝ (Fin n), helmholtzOp κ u x = 0 := by rfl

/-- A $C^2(\Omega)$ solution of the homogeneous Helmholtz equation $\Delta u + \kappa^2 u = 0$
on a subdomain $\Omega \subset \mathbb{R}^n$ (`\eqref{eq:Helmholtz}`, Section 1, line 68). -/
def IsHelmholtzSolutionOn {n : ℕ} (κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, helmholtzOp κ u x = 0

theorem isHelmholtzSolutionOn_iff {n : ℕ} (κ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    IsHelmholtzSolutionOn κ Ω u ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, helmholtzOp κ u x = 0 := by rfl

/-- A propagative plane wave (PPW) $\mathbf{x} \mapsto e^{i \kappa \mathbf{d} \cdot \mathbf{x}}$
with wavenumber $\kappa \in \mathbb{R}$ and propagation direction $\mathbf{d} \in \mathbb{R}^n$
(`\eqref{eq:PPW}`, Section 1, line 75). -/
noncomputable def ppw {n : ℕ} (κ : ℝ) (d x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * (⟪d, x⟫_ℝ : ℂ))

@[simp]
theorem ppw_apply {n : ℕ} (κ : ℝ) (d x : EuclideanSpace ℝ (Fin n)) :
    ppw κ d x = Complex.exp (Complex.I * (κ : ℂ) * (⟪d, x⟫_ℝ : ℂ)) := by rfl

/-- A finite linear combination $\sum_{p=1}^P \mu_p e^{i \kappa \mathbf{d}_p \cdot \mathbf{x}}$
of propagative plane waves (Section 2, Theorem 1, line 94). -/
noncomputable def ppwCombo {n : ℕ} (κ : ℝ) (P : ℕ) (μ : Fin P → ℂ)
    (d : Fin P → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ p : Fin P, μ p * ppw κ (d p) x

@[simp]
theorem ppwCombo_apply {n : ℕ} (κ : ℝ) (P : ℕ) (μ : Fin P → ℂ)
    (d : Fin P → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ppwCombo κ P μ d x = ∑ p : Fin P, μ p * ppw κ (d p) x := by rfl

/-- The Euclidean norm $\|\boldsymbol{\mu}\|_{\mathbb{C}^P} = \sqrt{\sum_{p=1}^P |\mu_p|^2}$ of a
coefficient vector $\boldsymbol{\mu} \in \mathbb{C}^P$ (Section 2, Theorem 1, line 101). -/
noncomputable def coeffNorm (P : ℕ) (μ : Fin P → ℂ) : ℝ :=
  Real.sqrt (∑ p : Fin P, ‖μ p‖ ^ 2)

theorem coeffNorm_def (P : ℕ) (μ : Fin P → ℂ) :
    coeffNorm P μ = Real.sqrt (∑ p : Fin P, ‖μ p‖ ^ 2) := by rfl

/-- The $\ell^1$ norm $\|\boldsymbol{\mu}\|_{\ell^1} = \sum_{p=1}^P |\mu_p|$ of a coefficient
vector $\boldsymbol{\mu} \in \mathbb{C}^P$. -/
noncomputable def coeffL1Norm (P : ℕ) (μ : Fin P → ℂ) : ℝ :=
  ∑ p : Fin P, ‖μ p‖

theorem coeffL1Norm_def (P : ℕ) (μ : Fin P → ℂ) :
    coeffL1Norm P μ = ∑ p : Fin P, ‖μ p‖ := by rfl

/-! ## §2. Sobolev $H^1(B)$ Norm and Inner Product on the Unit Ball -/

/-- The $i$-th Cartesian partial derivative $\partial_{x_i} u(\mathbf{x})$ of a function
$u : \mathbb{R}^n \to \mathbb{C}$. -/
noncomputable def coordPartial {n : ℕ} (i : Fin n)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

theorem coordPartial_def {n : ℕ} (i : Fin n)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartial i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := by rfl

/-- The pointwise $H^1$ energy density $|u(\mathbf{x})|^2 + |\nabla u(\mathbf{x})|^2 =
|u(\mathbf{x})|^2 + \sum_{i=1}^n |\partial_{x_i} u(\mathbf{x})|^2$. -/
noncomputable def h1PointwiseNormSq {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖u x‖ ^ 2 + ∑ i : Fin n, ‖coordPartial i u x‖ ^ 2

theorem h1PointwiseNormSq_def {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    h1PointwiseNormSq u x = ‖u x‖ ^ 2 + ∑ i : Fin n, ‖coordPartial i u x‖ ^ 2 := by rfl

/-- The squared $H^1(B)$ norm $\|u\|_{H^1(B)}^2 = \int_B (|u|^2 + |\nabla u|^2)$ on the unit
ball $B \subset \mathbb{R}^n$ (Section 2, Theorem 1). -/
noncomputable def h1BallNormSq {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∫ x in unitBall n, h1PointwiseNormSq u x

theorem h1BallNormSq_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    h1BallNormSq u = ∫ x in unitBall n, h1PointwiseNormSq u x := by rfl

/-- The $H^1(B)$ norm $\|u\|_{H^1(B)} = \sqrt{\int_B (|u|^2 + |\nabla u|^2)}$ on the unit ball
$B \subset \mathbb{R}^n$ (Section 2, Theorem 1, lines 93--95). -/
noncomputable def h1BallNorm {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  Real.sqrt (h1BallNormSq u)

theorem h1BallNorm_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    h1BallNorm u = Real.sqrt (h1BallNormSq u) := by rfl

/-- The pointwise $H^1$ sesquilinear inner product density
$u(\mathbf{x}) \overline{v(\mathbf{x})} + \sum_{i=1}^n \partial_{x_i} u(\mathbf{x})
\overline{\partial_{x_i} v(\mathbf{x})}$. -/
noncomputable def h1PointwiseInner {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  u x * starRingEnd ℂ (v x) +
    ∑ i : Fin n, coordPartial i u x * starRingEnd ℂ (coordPartial i v x)

theorem h1PointwiseInner_def {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    h1PointwiseInner u v x =
      u x * starRingEnd ℂ (v x) +
        ∑ i : Fin n, coordPartial i u x * starRingEnd ℂ (coordPartial i v x) := by rfl

/-- The $H^1(B)$ inner product $\langle u, v \rangle_{H^1(B)} = \int_B (u \bar{v} + \nabla u \cdot
\overline{\nabla v})$ on the unit ball $B \subset \mathbb{R}^n$. -/
noncomputable def h1BallInner {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℂ) : ℂ :=
  ∫ x in unitBall n, h1PointwiseInner u v x

theorem h1BallInner_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n) → ℂ) :
    h1BallInner u v = ∫ x in unitBall n, h1PointwiseInner u v x := by rfl

/-! ## §3. Evanescent Plane Waves (EPWs) -/

/-- The complex bilinear dot product $\mathbf{d} \cdot \mathbf{x} = \sum_{j=1}^n d_j x_j$ between a
complex propagation vector $\mathbf{d} \in \mathbb{C}^n$ and a spatial position vector
$\mathbf{x} \in \mathbb{R}^n$ (`\eqref{eq:EPW}`, Section 3, line 120). -/
noncomputable def complexDot {n : ℕ} (d : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ j : Fin n, d j * (x j : ℂ)

@[simp]
theorem complexDot_apply {n : ℕ} (d : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    complexDot d x = ∑ j : Fin n, d j * (x j : ℂ) := by rfl

/-- The non-Hermitian complex self-dot product $\mathbf{d} \cdot \mathbf{d} = \sum_{j=1}^n d_j^2$
of $\mathbf{d} \in \mathbb{C}^n$ (`\eqref{eq:EPW}`, Section 3, line 120). -/
def complexDotSelf {n : ℕ} (d : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, d j ^ 2

theorem complexDotSelf_def {n : ℕ} (d : Fin n → ℂ) :
    complexDotSelf d = ∑ j : Fin n, d j ^ 2 := by rfl

/-- A complex vector $\mathbf{d} \in \mathbb{C}^n$ satisfies the evanescent plane wave dispersion
condition $\mathbf{d} \cdot \mathbf{d} = \sum_{j=1}^n d_j^2 = 1$ (`\eqref{eq:EPW}`, Section 3,
line 120). -/
def IsEPWVector {n : ℕ} (d : Fin n → ℂ) : Prop :=
  complexDotSelf d = 1

@[simp]
theorem isEPWVector_iff {n : ℕ} (d : Fin n → ℂ) :
    IsEPWVector d ↔ complexDotSelf d = 1 := by rfl

/-- The real part $\Re(\mathbf{d}) \in \mathbb{R}^n$ of a complex vector $\mathbf{d} \in
\mathbb{C}^n$ (`\eqref{eq:EPWcondition}`, Section 3, line 125). -/
noncomputable def reVec {n : ℕ} (d : Fin n → ℂ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ (d j).re)

theorem reVec_def {n : ℕ} (d : Fin n → ℂ) :
    reVec d = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ (d j).re) := by rfl

@[simp]
theorem reVec_apply {n : ℕ} (d : Fin n → ℂ) (j : Fin n) :
    reVec d j = (d j).re := by rfl

/-- The imaginary part $\Im(\mathbf{d}) \in \mathbb{R}^n$ of a complex vector $\mathbf{d} \in
\mathbb{C}^n$ (`\eqref{eq:EPWcondition}`, Section 3, line 125). -/
noncomputable def imVec {n : ℕ} (d : Fin n → ℂ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ (d j).im)

theorem imVec_def {n : ℕ} (d : Fin n → ℂ) :
    imVec d = (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ (d j).im) := by rfl

@[simp]
theorem imVec_apply {n : ℕ} (d : Fin n → ℂ) (j : Fin n) :
    imVec d j = (d j).im := by rfl

/-- The canonical embedding $\mathbb{R}^n \hookrightarrow \mathbb{C}^n$ sending $\mathbf{v} \in
\mathbb{R}^n$ to $(v_1, \dots, v_n) \in \mathbb{C}^n$ (Section 3, line 122). -/
def realToComplexVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Fin n → ℂ :=
  fun j ↦ (v j : ℂ)

@[simp]
theorem realToComplexVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    realToComplexVec v j = (v j : ℂ) := by rfl

/-- An evanescent plane wave (EPW) $\mathbf{x} \mapsto e^{i \kappa \mathbf{d} \cdot \mathbf{x}}$
with wavenumber $\kappa \in \mathbb{R}$ and complex propagation vector $\mathbf{d} \in
\mathbb{C}^n$ (`\eqref{eq:EPW}`, Section 3, line 120). -/
noncomputable def epw {n : ℕ} (κ : ℝ) (d : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * complexDot d x)

@[simp]
theorem epw_apply {n : ℕ} (κ : ℝ) (d : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    epw κ d x = Complex.exp (Complex.I * (κ : ℂ) * complexDot d x) := by rfl

/-- The second measure of evanescence strength $\zeta := \sqrt{1 + \eta^2} \in [1, +\infty)$
associated to evanescence strength $\eta \ge 0$ (Section 3, line 137). -/
noncomputable def epwZeta (η : ℝ) : ℝ :=
  Real.sqrt (1 + η ^ 2)

theorem epwZeta_def (η : ℝ) :
    epwZeta η = Real.sqrt (1 + η ^ 2) := by rfl

/-- The complex propagation vector $\mathbf{d} = \zeta \mathbf{p} + i \eta \mathbf{e} \in
\mathbb{C}^n$ reconstructed from propagation direction $\mathbf{p} \in \mathbb{S}^{n-1}$,
evanescence direction $\mathbf{e} \in \mathbb{S}^{n-1}$, and evanescence strength $\eta \ge 0$
(Section 3, lines 129--143). -/
noncomputable def epwComplexDir {n : ℕ} (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ) : Fin n → ℂ :=
  fun j ↦ ((epwZeta η * p j : ℝ) : ℂ) + Complex.I * ((η * e j : ℝ) : ℂ)

@[simp]
theorem epwComplexDir_apply {n : ℕ} (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ) (j : Fin n) :
    epwComplexDir p e η j =
      ((epwZeta η * p j : ℝ) : ℂ) + Complex.I * ((η * e j : ℝ) : ℂ) := by rfl

/-- The parametrized evanescent plane wave
$\mathrm{EW}_{[\mathbf{p}, \mathbf{e}, \eta]}(\mathbf{x}) :=
e^{i \kappa \zeta \mathbf{p} \cdot \mathbf{x}} e^{-\kappa \eta \mathbf{e} \cdot \mathbf{x}}$
with $\zeta = \sqrt{1 + \eta^2}$ (`\eqref{eq:EWy}`, Section 3, lines 141--143). -/
noncomputable def epwParam {n : ℕ} (κ : ℝ) (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (Complex.I * (κ : ℂ) * (epwZeta η : ℂ) * (⟪p, x⟫_ℝ : ℂ)) *
    Complex.exp (-((κ * η * ⟪e, x⟫_ℝ : ℝ) : ℂ))

theorem epwParam_def {n : ℕ} (κ : ℝ) (p e : EuclideanSpace ℝ (Fin n)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    epwParam κ p e η x =
      Complex.exp (Complex.I * (κ : ℂ) * (epwZeta η : ℂ) * (⟪p, x⟫_ℝ : ℂ)) *
        Complex.exp (-((κ * η * ⟪e, x⟫_ℝ : ℝ) : ℂ)) := by rfl

/-- The propagation direction $\mathbf{p} := \Re(\mathbf{d}) / |\Re(\mathbf{d})|$ of a complex
propagation vector $\mathbf{d} \in \mathbb{C}^n$ (Section 3, line 130). -/
noncomputable def epwPropDir {n : ℕ} (d : Fin n → ℂ) : EuclideanSpace ℝ (Fin n) :=
  ‖reVec d‖⁻¹ • reVec d

theorem epwPropDir_def {n : ℕ} (d : Fin n → ℂ) :
    epwPropDir d = ‖reVec d‖⁻¹ • reVec d := by rfl

/-- The evanescence direction $\mathbf{e} := \Im(\mathbf{d}) / |\Im(\mathbf{d})|$ of a complex
propagation vector $\mathbf{d} \in \mathbb{C}^n$ (Section 3, line 131). -/
noncomputable def epwEvanDir {n : ℕ} (d : Fin n → ℂ) : EuclideanSpace ℝ (Fin n) :=
  ‖imVec d‖⁻¹ • imVec d

theorem epwEvanDir_def {n : ℕ} (d : Fin n → ℂ) :
    epwEvanDir d = ‖imVec d‖⁻¹ • imVec d := by rfl

/-- The evanescence strength $\eta := |\Im(\mathbf{d})| \in [0, +\infty)$ of a complex propagation
vector $\mathbf{d} \in \mathbb{C}^n$ (Section 3, line 132). -/
noncomputable def epwStrength {n : ℕ} (d : Fin n → ℂ) : ℝ :=
  ‖imVec d‖

theorem epwStrength_def {n : ℕ} (d : Fin n → ℂ) :
    epwStrength d = ‖imVec d‖ := by rfl

/-- The apparent wavenumber factor $\zeta := |\Re(\mathbf{d})|$ of a complex propagation vector
$\mathbf{d} \in \mathbb{C}^n$ (Section 3, line 137). -/
noncomputable def epwApparentStrength {n : ℕ} (d : Fin n → ℂ) : ℝ :=
  ‖reVec d‖

theorem epwApparentStrength_def {n : ℕ} (d : Fin n → ℂ) :
    epwApparentStrength d = ‖reVec d‖ := by rfl

/-! ## §4. EPW Selection and 2D/3D Sampling Recipe -/

/-- The 2D propagation direction $\mathbf{p}(\theta) = (\cos\theta, \sin\theta)^\top \in
\mathbb{S}^1$ parametrized by the polar angle $\theta \in [0, 2\pi)$ (Section 4, lines 173--178). -/
noncomputable def propDir2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

theorem propDir2D_def (θ : ℝ) :
    propDir2D θ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ] := by rfl

@[simp]
theorem propDir2D_zero (θ : ℝ) : propDir2D θ 0 = Real.cos θ := by rfl

@[simp]
theorem propDir2D_one (θ : ℝ) : propDir2D θ 1 = Real.sin θ := by rfl

/-- The 2D evanescence direction $\mathbf{e}(\theta, \varphi) = \varphi (-\sin\theta,
\cos\theta)^\top \in \mathbb{S}^1$ parametrized by $\theta \in [0, 2\pi)$ and sign
$\varphi \in \{\pm 1\}$ (Section 4, lines 173--178). -/
noncomputable def evanDir2D (θ φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-φ * Real.sin θ, φ * Real.cos θ]

theorem evanDir2D_def (θ φ : ℝ) :
    evanDir2D θ φ = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-φ * Real.sin θ, φ * Real.cos θ] := by rfl

@[simp]
theorem evanDir2D_zero (θ φ : ℝ) : evanDir2D θ φ 0 = -φ * Real.sin θ := by rfl

@[simp]
theorem evanDir2D_one (θ φ : ℝ) : evanDir2D θ φ 1 = φ * Real.cos θ := by rfl

/-- The 2D evanescent plane wave
$\mathrm{EW}_{[\mathbf{p}(\theta), \mathbf{e}(\theta, \varphi), \eta]}(\mathbf{x}) =
e^{i \kappa \zeta \binom{\cos\theta}{\sin\theta} \cdot \mathbf{x}}
e^{-\kappa \eta \varphi \binom{-\sin\theta}{\cos\theta} \cdot \mathbf{x}}$
(Section 4, lines 176--178). -/
noncomputable def epw2D (κ θ φ η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  epwParam κ (propDir2D θ) (evanDir2D θ φ) η x

theorem epw2D_def (κ θ φ η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    epw2D κ θ φ η x = epwParam κ (propDir2D θ) (evanDir2D θ φ) η x := by rfl

/-- The 2D Fourier truncation level $L := P / 4$ associated to a DOF budget $P \in \mathbb{N}$
(Section 4.1, line 184). -/
noncomputable def fourierTruncation2D (P : ℕ) : ℝ :=
  (P : ℝ) / 4

theorem fourierTruncation2D_def (P : ℕ) :
    fourierTruncation2D P = (P : ℝ) / 4 := by rfl

/-- The 3D Fourier truncation level $L := \sqrt{P / 8}$ associated to a DOF budget $P \in
\mathbb{N}$ (Section 4.2, line 219). -/
noncomputable def fourierTruncation3D (P : ℕ) : ℝ :=
  Real.sqrt ((P : ℝ) / 8)

theorem fourierTruncation3D_def (P : ℕ) :
    fourierTruncation3D P = Real.sqrt ((P : ℝ) / 8) := by rfl

/-- The sampled apparent wavenumber parameter
$\zeta_p := \max\left\{1, \frac{2L}{\kappa \, \mathrm{diam}(K)} \xi_p\right\}$ in the 2D EPW
sampling recipe (Section 4.1, line 193). -/
noncomputable def sampledZeta2D (L κ diamK ξ : ℝ) : ℝ :=
  max 1 (2 * L / (κ * diamK) * ξ)

theorem sampledZeta2D_def (L κ diamK ξ : ℝ) :
    sampledZeta2D L κ diamK ξ = max 1 (2 * L / (κ * diamK) * ξ) := by rfl

/-- The sampled evanescence rate parameter $\eta_p := \sqrt{\zeta_p^2 - 1}$ satisfying
$\eta_p^2 = \zeta_p^2 - 1$ for $\zeta_p \ge 1$ (Section 4.1, line 195). -/
noncomputable def sampledEta (ζ : ℝ) : ℝ :=
  Real.sqrt (ζ ^ 2 - 1)

theorem sampledEta_def (ζ : ℝ) :
    sampledEta ζ = Real.sqrt (ζ ^ 2 - 1) := by rfl

/-- The sampled apparent wavenumber parameter
$\zeta_p := \max\left\{1, \frac{2L}{\kappa \, \mathrm{diam}(K)} \sqrt{\xi_p}\right\}$ in the 3D EPW
sampling recipe (Section 4.2, line 220). -/
noncomputable def sampledZeta3D (L κ diamK ξ : ℝ) : ℝ :=
  max 1 (2 * L / (κ * diamK) * Real.sqrt ξ)

theorem sampledZeta3D_def (L κ diamK ξ : ℝ) :
    sampledZeta3D L κ diamK ξ = max 1 (2 * L / (κ * diamK) * Real.sqrt ξ) := by rfl

/-- A sample point $\mathbf{y}_p = (\theta_p, \varphi_p, \xi_p)$ in the 2D EPW sampling domain
$Y = [0, 2\pi) \times \{\pm 1\} \times [0, 1]$ (Section 4.1, lines 186--188). -/
@[ext]
structure SamplePoint2D where
  /-- Polar propagation angle $\theta_p \in [0, 2\pi)$. -/
  θ : ℝ
  /-- Orthogonal orientation sign $\varphi_p \in \{\pm 1\}$. -/
  φ : ℝ
  /-- Evanescence quantile parameter $\xi_p \in [0, 1]$. -/
  ξ : ℝ

/-- Membership predicate $\mathbf{y}_p \in Y = [0, 2\pi) \times \{\pm 1\} \times [0, 1]$ for a
2D EPW sample point (Section 4.1, line 188). -/
def IsValidSamplePoint2D (y : SamplePoint2D) : Prop :=
  y.θ ∈ Set.Ico 0 (2 * Real.pi) ∧ (y.φ = 1 ∨ y.φ = -1) ∧ y.ξ ∈ Set.Icc 0 1

theorem isValidSamplePoint2D_iff (y : SamplePoint2D) :
    IsValidSamplePoint2D y ↔
      y.θ ∈ Set.Ico 0 (2 * Real.pi) ∧ (y.φ = 1 ∨ y.φ = -1) ∧ y.ξ ∈ Set.Icc 0 1 := by rfl

/-- The sampled 2D evanescent plane wave $\mathrm{EW}_{\mathbf{y}_p}(\mathbf{x}) =
e^{i \kappa \zeta_p \binom{\cos\theta_p}{\sin\theta_p} \cdot \mathbf{x}}
e^{-\kappa \eta_p \varphi_p \binom{-\sin\theta_p}{\cos\theta_p} \cdot \mathbf{x}}$
(`\eqref{eq:EPWspace}`, Section 4.1, lines 201--204). -/
noncomputable def sampledEPW2D (L κ diamK : ℝ) (y : SamplePoint2D)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let ζ := sampledZeta2D L κ diamK y.ξ
  let η := sampledEta ζ
  Complex.exp (Complex.I * (κ : ℂ) * (ζ : ℂ) * (⟪propDir2D y.θ, x⟫_ℝ : ℂ)) *
    Complex.exp (-((κ * η * ⟪evanDir2D y.θ y.φ, x⟫_ℝ : ℝ) : ℂ))

theorem sampledEPW2D_def (L κ diamK : ℝ) (y : SamplePoint2D)
    (x : EuclideanSpace ℝ (Fin 2)) :
    sampledEPW2D L κ diamK y x =
      Complex.exp (Complex.I * (κ : ℂ) * (sampledZeta2D L κ diamK y.ξ : ℂ) *
          (⟪propDir2D y.θ, x⟫_ℝ : ℂ)) *
        Complex.exp (-((κ * sampledEta (sampledZeta2D L κ diamK y.ξ) *
          ⟪evanDir2D y.θ y.φ, x⟫_ℝ : ℝ) : ℂ)) := by rfl

/-- The supremum norm $\|w\|_{L^\infty(K)} = \sup_{\mathbf{x} \in K} |w(\mathbf{x})|$ of a
continuous wave function $w$ over a cell $K \subset \mathbb{R}^n$ (`\eqref{eq:EPWspace}`,
Section 4.1, lines 199--206). -/
noncomputable def cellSupNorm {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  sSup ((fun x ↦ ‖w x‖) '' K)

theorem cellSupNorm_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℂ) :
    cellSupNorm K w = sSup ((fun x ↦ ‖w x‖) '' K) := by rfl

/-- The $L^\infty(K)$-normalized sampled 2D evanescent plane wave basis function
$\mathrm{EW}_{\mathbf{y}_p} / \|\mathrm{EW}_{\mathbf{y}_p}\|_{L^\infty(K)}$
(`\eqref{eq:EPWspace}`, Section 4.1, line 199). -/
noncomputable def normalizedSampledEPW2D (K : Set (EuclideanSpace ℝ (Fin 2)))
    (L κ diamK : ℝ) (y : SamplePoint2D) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((cellSupNorm K (sampledEPW2D L κ diamK y) : ℝ) : ℂ)⁻¹ * sampledEPW2D L κ diamK y x

theorem normalizedSampledEPW2D_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (L κ diamK : ℝ) (y : SamplePoint2D) (x : EuclideanSpace ℝ (Fin 2)) :
    normalizedSampledEPW2D K L κ diamK y x =
      ((cellSupNorm K (sampledEPW2D L κ diamK y) : ℝ) : ℂ)⁻¹ * sampledEPW2D L κ diamK y x := by
  rfl

/-- The discrete EPW Trefftz space
$\mathbb{T}_P(K) := \mathrm{span}\left\{\frac{\mathrm{EW}_{\mathbf{y}_p}}
{\|\mathrm{EW}_{\mathbf{y}_p}\|_{L^\infty(K)}}\right\}_{p=1}^P$
on a cell $K \subset \mathbb{R}^2$ (`\eqref{eq:EPWspace}`, Section 4.1, line 199). -/
noncomputable def discreteEPWSpace2D (K : Set (EuclideanSpace ℝ (Fin 2)))
    (P : ℕ) (κ diamK : ℝ) (y : Fin P → SamplePoint2D) :
    Submodule ℂ (EuclideanSpace ℝ (Fin 2) → ℂ) :=
  Submodule.span ℂ
    (Set.range (fun p : Fin P ↦ normalizedSampledEPW2D K (fourierTruncation2D P) κ diamK (y p)))

theorem discreteEPWSpace2D_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (P : ℕ) (κ diamK : ℝ) (y : Fin P → SamplePoint2D) :
    discreteEPWSpace2D K P κ diamK y =
      Submodule.span ℂ (Set.range (fun p : Fin P ↦
        normalizedSampledEPW2D K (fourierTruncation2D P) κ diamK (y p))) := by rfl

/-! ## §5. Ultraweak Variational Formulation (UWVF) and Truncated SVD Regularization -/

/-- The outgoing/positive Robin trace operator $\gamma_+^K v := \partial_{\mathbf{n}_K} v -
i \kappa \sigma v$ on $\partial K$ (Section 5, line 244). -/
noncomputable def robinTracePlus {X : Type*} (κ : ℝ) (σ : X → ℝ) (dn_v v : X → ℂ) (x : X) : ℂ :=
  dn_v x - Complex.I * (κ : ℂ) * (σ x : ℂ) * v x

@[simp]
theorem robinTracePlus_apply {X : Type*} (κ : ℝ) (σ : X → ℝ) (dn_v v : X → ℂ) (x : X) :
    robinTracePlus κ σ dn_v v x = dn_v x - Complex.I * (κ : ℂ) * (σ x : ℂ) * v x := by rfl

/-- The incoming/negative Robin trace operator $\gamma_-^K v := -\partial_{\mathbf{n}_K} v -
i \kappa \sigma v$ on $\partial K$ (Section 5, line 244). -/
noncomputable def robinTraceMinus {X : Type*} (κ : ℝ) (σ : X → ℝ) (dn_v v : X → ℂ) (x : X) : ℂ :=
  -dn_v x - Complex.I * (κ : ℂ) * (σ x : ℂ) * v x

@[simp]
theorem robinTraceMinus_apply {X : Type*} (κ : ℝ) (σ : X → ℝ) (dn_v v : X → ℂ) (x : X) :
    robinTraceMinus κ σ dn_v v x = -dn_v x - Complex.I * (κ : ℂ) * (σ x : ℂ) * v x := by rfl

/-- Pointwise value of the positive Robin trace $\gamma_+^K v = \partial_{\mathbf{n}_K} v -
i \kappa \sigma v$ (Section 5, line 244). -/
noncomputable def robinTracePlusVal (κ σ : ℝ) (dn_v v : ℂ) : ℂ :=
  dn_v - Complex.I * (κ : ℂ) * (σ : ℂ) * v

theorem robinTracePlusVal_def (κ σ : ℝ) (dn_v v : ℂ) :
    robinTracePlusVal κ σ dn_v v = dn_v - Complex.I * (κ : ℂ) * (σ : ℂ) * v := by rfl

/-- Pointwise value of the negative Robin trace $\gamma_-^K v = -\partial_{\mathbf{n}_K} v -
i \kappa \sigma v$ (Section 5, line 244). -/
noncomputable def robinTraceMinusVal (κ σ : ℝ) (dn_v v : ℂ) : ℂ :=
  -dn_v - Complex.I * (κ : ℂ) * (σ : ℂ) * v

theorem robinTraceMinusVal_def (κ σ : ℝ) (dn_v v : ℂ) :
    robinTraceMinusVal κ σ dn_v v = -dn_v - Complex.I * (κ : ℂ) * (σ : ℂ) * v := by rfl

/-- Pointwise integrand $\sigma^{-1} \gamma_-^K u_h \, \overline{\gamma_-^K v_h}$ of the local
diagonal UWVF sesquilinear form on $\partial K$ (`\eqref{eq:UWVF}`, Section 5, line 248). -/
noncomputable def uwvfLocalDiagIntegrand (κ σ : ℝ) (dn_u u dn_v v : ℂ) : ℂ :=
  ((σ : ℂ))⁻¹ * robinTraceMinusVal κ σ dn_u u * starRingEnd ℂ (robinTraceMinusVal κ σ dn_v v)

theorem uwvfLocalDiagIntegrand_def (κ σ : ℝ) (dn_u u dn_v v : ℂ) :
    uwvfLocalDiagIntegrand κ σ dn_u u dn_v v =
      ((σ : ℂ))⁻¹ * robinTraceMinusVal κ σ dn_u u *
        starRingEnd ℂ (robinTraceMinusVal κ σ dn_v v) := by rfl

/-- Pointwise integrand $\sigma^{-1} \gamma_-^{K_1} u_h \, \overline{\gamma_+^{K_2} v_h}$ of the
inter-element coupling UWVF sesquilinear form on $\partial K_1 \cap \partial K_2$
(`\eqref{eq:UWVF}`, Section 5, lines 249--250). -/
noncomputable def uwvfCouplingIntegrand (κ σ : ℝ) (dn_u1 u1 dn_v2 v2 : ℂ) : ℂ :=
  ((σ : ℂ))⁻¹ * robinTraceMinusVal κ σ dn_u1 u1 * starRingEnd ℂ (robinTracePlusVal κ σ dn_v2 v2)

theorem uwvfCouplingIntegrand_def (κ σ : ℝ) (dn_u1 u1 dn_v2 v2 : ℂ) :
    uwvfCouplingIntegrand κ σ dn_u1 u1 dn_v2 v2 =
      ((σ : ℂ))⁻¹ * robinTraceMinusVal κ σ dn_u1 u1 *
        starRingEnd ℂ (robinTracePlusVal κ σ dn_v2 v2) := by rfl

/-- Pointwise integrand $\sigma^{-1} g \, \overline{\gamma_+^K v_h}$ of the UWVF linear functional
on the exterior boundary $\partial K \cap \partial\Omega$ (`\eqref{eq:UWVF}`, Section 5,
line 253). -/
noncomputable def uwvfRhsIntegrand (κ σ : ℝ) (g dn_v v : ℂ) : ℂ :=
  ((σ : ℂ))⁻¹ * g * starRingEnd ℂ (robinTracePlusVal κ σ dn_v v)

theorem uwvfRhsIntegrand_def (κ σ : ℝ) (g dn_v v : ℂ) :
    uwvfRhsIntegrand κ σ g dn_v v =
      ((σ : ℂ))⁻¹ * g * starRingEnd ℂ (robinTracePlusVal κ σ dn_v v) := by rfl

/-- The truncated reciprocal singular value: $\sigma_q^{-1}$ if $\sigma_q \ge \epsilon \sigma_1$,
and $0$ otherwise (Section 5, lines 290--292). -/
noncomputable def truncatedSingularInv (ε σ₁ σ_q : ℝ) : ℝ :=
  if ε * σ₁ ≤ σ_q then σ_q⁻¹ else 0

theorem truncatedSingularInv_def (ε σ₁ σ_q : ℝ) :
    truncatedSingularInv ε σ₁ σ_q = if ε * σ₁ ≤ σ_q then σ_q⁻¹ else 0 := by rfl

/-- The rectangular diagonal singular value matrix $\mathbf{\Sigma}_K \in
\mathbb{C}^{N_K^{\mathrm{test}} \times N_K^{\mathrm{trial}}}$ with diagonal entries
$\sigma_1, \dots, \sigma_{N_K^{\mathrm{trial}}}$ (Section 5, lines 286--287). -/
def svdSigmaMatrix (N_trial N_test : ℕ) (σ : Fin N_trial → ℝ) :
    Matrix (Fin N_test) (Fin N_trial) ℂ :=
  Matrix.of (fun r q ↦ if r.1 = q.1 then (σ q : ℂ) else 0)

@[simp]
theorem svdSigmaMatrix_apply (N_trial N_test : ℕ) (σ : Fin N_trial → ℝ)
    (r : Fin N_test) (q : Fin N_trial) :
    svdSigmaMatrix N_trial N_test σ r q = if r.1 = q.1 then (σ q : ℂ) else 0 := by rfl

/-- The truncated pseudo-inverse diagonal matrix $\mathbf{\Sigma}_{K,\epsilon}^\dagger \in
\mathbb{C}^{N_K^{\mathrm{trial}} \times N_K^{\mathrm{test}}}$ whose $q$-th diagonal entry is
$\sigma_q^{-1}$ if $\sigma_q \ge \epsilon \sigma_1$ and $0$ otherwise (Section 5,
lines 290--292). -/
noncomputable def truncatedSigmaPinverse (N_trial N_test : ℕ) (ε σ₁ : ℝ)
    (σ : Fin N_trial → ℝ) : Matrix (Fin N_trial) (Fin N_test) ℂ :=
  Matrix.of (fun q r ↦ if q.1 = r.1 then (truncatedSingularInv ε σ₁ (σ q) : ℂ) else 0)

@[simp]
theorem truncatedSigmaPinverse_apply (N_trial N_test : ℕ) (ε σ₁ : ℝ)
    (σ : Fin N_trial → ℝ) (q : Fin N_trial) (r : Fin N_test) :
    truncatedSigmaPinverse N_trial N_test ε σ₁ σ q r =
      if q.1 = r.1 then (truncatedSingularInv ε σ₁ (σ q) : ℂ) else 0 := by rfl

/-- The elementwise truncated SVD pseudo-inverse block
$\mathbf{D}_{K,\epsilon}^\dagger := \mathbf{V}_K \mathbf{\Sigma}_{K,\epsilon}^\dagger
\mathbf{U}_K^* \in \mathbb{C}^{N_K^{\mathrm{trial}} \times N_K^{\mathrm{test}}}$
(Section 5, lines 294--295). -/
noncomputable def truncatedBlockPinverse (N_trial N_test : ℕ)
    (U : Matrix (Fin N_test) (Fin N_test) ℂ) (V : Matrix (Fin N_trial) (Fin N_trial) ℂ)
    (ε σ₁ : ℝ) (σ : Fin N_trial → ℝ) : Matrix (Fin N_trial) (Fin N_test) ℂ :=
  V * truncatedSigmaPinverse N_trial N_test ε σ₁ σ * U.conjTranspose

theorem truncatedBlockPinverse_def (N_trial N_test : ℕ)
    (U : Matrix (Fin N_test) (Fin N_test) ℂ) (V : Matrix (Fin N_trial) (Fin N_trial) ℂ)
    (ε σ₁ : ℝ) (σ : Fin N_trial → ℝ) :
    truncatedBlockPinverse N_trial N_test U V ε σ₁ σ =
      V * truncatedSigmaPinverse N_trial N_test ε σ₁ σ * U.conjTranspose := by rfl

/-- Left-hand side $(\mathbf{I} - \mathbf{D}_\epsilon^\dagger \mathbf{C}) \mathbf{u}_\epsilon$
of the regularised UWVF linear system (`\eqref{eq:LSEreg}`, Section 5, line 301). -/
def regularizedUWVFLhs {IdxTrial IdxTest : Type*} [Fintype IdxTrial] [DecidableEq IdxTrial]
    [Fintype IdxTest] (D_pinv : Matrix IdxTrial IdxTest ℂ) (C : Matrix IdxTest IdxTrial ℂ)
    (u : IdxTrial → ℂ) : IdxTrial → ℂ :=
  ((1 : Matrix IdxTrial IdxTrial ℂ) - D_pinv * C).mulVec u

theorem regularizedUWVFLhs_def {IdxTrial IdxTest : Type*} [Fintype IdxTrial]
    [DecidableEq IdxTrial] [Fintype IdxTest] (D_pinv : Matrix IdxTrial IdxTest ℂ)
    (C : Matrix IdxTest IdxTrial ℂ) (u : IdxTrial → ℂ) :
    regularizedUWVFLhs D_pinv C u =
      ((1 : Matrix IdxTrial IdxTrial ℂ) - D_pinv * C).mulVec u := by rfl

/-- Right-hand side $\mathbf{D}_\epsilon^\dagger \mathbf{b}$ of the regularised UWVF linear system
(`\eqref{eq:LSEreg}`, Section 5, line 301). -/
def regularizedUWVFRhs {IdxTrial IdxTest : Type*} [Fintype IdxTest]
    (D_pinv : Matrix IdxTrial IdxTest ℂ) (b : IdxTest → ℂ) : IdxTrial → ℂ :=
  D_pinv.mulVec b

theorem regularizedUWVFRhs_def {IdxTrial IdxTest : Type*} [Fintype IdxTest]
    (D_pinv : Matrix IdxTrial IdxTest ℂ) (b : IdxTest → ℂ) :
    regularizedUWVFRhs D_pinv b = D_pinv.mulVec b := by rfl

/-- The regularised $N^{\mathrm{trial}} \times N^{\mathrm{trial}}$ UWVF linear system
$(\mathbf{I} - \mathbf{D}_\epsilon^\dagger \mathbf{C}) \mathbf{u}_\epsilon =
\mathbf{D}_\epsilon^\dagger \mathbf{b}$ (`\eqref{eq:LSEreg}`, Section 5, line 301). -/
def IsRegularizedUWVFSolution {IdxTrial IdxTest : Type*} [Fintype IdxTrial]
    [DecidableEq IdxTrial] [Fintype IdxTest] (D_pinv : Matrix IdxTrial IdxTest ℂ)
    (C : Matrix IdxTest IdxTrial ℂ) (b : IdxTest → ℂ) (u : IdxTrial → ℂ) : Prop :=
  regularizedUWVFLhs D_pinv C u = regularizedUWVFRhs D_pinv b

theorem isRegularizedUWVFSolution_iff {IdxTrial IdxTest : Type*} [Fintype IdxTrial]
    [DecidableEq IdxTrial] [Fintype IdxTest] (D_pinv : Matrix IdxTrial IdxTest ℂ)
    (C : Matrix IdxTest IdxTrial ℂ) (b : IdxTest → ℂ) (u : IdxTrial → ℂ) :
    IsRegularizedUWVFSolution D_pinv C b u ↔
      regularizedUWVFLhs D_pinv C u = regularizedUWVFRhs D_pinv b := by rfl

end Papers.arxiv_2604_18175
