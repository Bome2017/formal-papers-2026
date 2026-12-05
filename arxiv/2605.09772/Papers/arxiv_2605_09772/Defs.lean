module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Tonini, Soroush Rastegarpour,
Hamid Reza Feyzmahdavian, Nicola Bastianello, Karl Henrik Johansson, "Safe Exploration for
Nonlinear Processes Using Online Gaussian Process Learning", arXiv:2605.09772 (v1),
https://arxiv.org/abs/2605.09772. Original paper copyright (c) 2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2605_09772/README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Posterior
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Shared Definitions for `arXiv:2605.09772v1`

Core definitions, canonical carrier abbreviations, and basic quadratic Lyapunov calculus for
S. Tonini, S. Rastegarpour, H. R. Feyzmahdavian, N. Bastianello, and K. H. Johansson,
*Safe Exploration for Nonlinear Processes Using Online Gaussian Process Learning*
(`arXiv:2605.09772v1`).

## Main declarations

- Gaussian process posterior carriers (Section 2.1): `gpKernelMatrix`, `gpCrossCov`,
  `gpNoisyGram`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorStd`, bridged directly to
  `PaperLib.Statistics.GaussianProcess.Posterior`.
- GP-UCB schedule, calibration, and exploration objective (Section 2.3): `gpUcbBeta`,
  `calibratedStd`, `explorationObjective`.
- Control-affine plant, quadratic Lyapunov functions, and box constraints (Section 3):
  `controlAffinePlant`, `nominalLinearFeedback`, `nominalClosedLoopMap`, `linearMeasurement`,
  `quadLyapunov`, `quadLyapunovGrad`, `lyapunovSublevelSet`, `boxSet`.
- Continuous-time and discrete-time GP-PCIS and CLF-QP predicates (Section 4):
  `contLyapunovSafetyLHS`, `contGPPCIS`, `InEuclideanGPEnvelope`, `clfQpCost`,
  `euclideanClfQpCost`, `IsContClfQpFeasible`, `IsNominalCLF`, `InComponentwiseEnvelope`,
  `discEulerModelDelta`, `InDiscretizationBound`, `InStateEstimateBound`,
  `discLyapunovSafetyLHS`, `IsDiscPcisConstraintFeasible`, `discGPPCIS`.
- Benchmark parameter carriers (Sections 5 and Appendix A): `poly2DPlant`, `poly2DMatA`,
  `poly2DMatB`, `poly2DResidual`, `poly2DLqrQ`, `poly2DLqrR`, `poly2DSamplingStep`,
  `ThreeTankParams`.
-/

namespace Papers.arxiv_2605_09772

open scoped Matrix Real

public section

/-! ### Section 2.1: Canonical Gaussian Process Posterior Carriers -/

section GPCarriers

variable {X n : Type*}

/-- Kernel Gram matrix $K(X, X)$ bridged to `ProbabilityTheory.gpGramMatrix`. -/
abbrev gpKernelMatrix (k : X → X → ℝ) (x : n → X) : Matrix n n ℝ :=
  ProbabilityTheory.gpGramMatrix k x

/-- Cross-covariance vector $K(X, x_\ast)$ bridged to `ProbabilityTheory.gpCrossCov`. -/
abbrev gpCrossCov (k : X → X → ℝ) (x : n → X) (xStar : X) : n → ℝ :=
  ProbabilityTheory.gpCrossCov k x xStar

/-- Regularized (noisy) kernel Gram matrix $K(X, X) + \sigma_n^2 I_n$. -/
def gpNoisyGram [DecidableEq n] (k : X → X → ℝ) (x : n → X) (σn : ℝ) : Matrix n n ℝ :=
  ProbabilityTheory.nuggetMatrix (gpKernelMatrix k x) (σn ^ 2)

/-- Definitional expansion of `gpNoisyGram`. -/
theorem gpNoisyGram_def [DecidableEq n] (k : X → X → ℝ) (x : n → X) (σn : ℝ) :
    gpNoisyGram k x σn = ProbabilityTheory.nuggetMatrix (gpKernelMatrix k x) (σn ^ 2) := by rfl

/-- Entrywise evaluation of `gpNoisyGram`. -/
@[simp, grind =]
lemma gpNoisyGram_apply [DecidableEq n] (k : X → X → ℝ) (x : n → X) (σn : ℝ) (i j : n) :
    gpNoisyGram k x σn i j = k (x i) (x j) + σn ^ 2 * (1 : Matrix n n ℝ) i j := by
  simp [gpNoisyGram, ProbabilityTheory.nuggetMatrix_apply, ProbabilityTheory.gpGramMatrix_apply]

/-- At zero noise $\sigma_n = 0$, `gpNoisyGram` reduces to `gpKernelMatrix`. -/
@[simp, grind =]
lemma gpNoisyGram_zero_noise [DecidableEq n] (k : X → X → ℝ) (x : n → X) :
    gpNoisyGram k x 0 = gpKernelMatrix k x := by
  ext i j
  simp [gpNoisyGram_apply, ProbabilityTheory.gpGramMatrix_apply]

/-- GP posterior predictive mean `\eqref{eq:gp_mean}` bridged to
`ProbabilityTheory.gpPosteriorMean`. -/
noncomputable abbrev gpPosteriorMean [Fintype n] [DecidableEq n] (m : X → ℝ)
    (k : X → X → ℝ) (x : n → X) (y : n → ℝ) (σn : ℝ) (xStar : X) : ℝ :=
  ProbabilityTheory.gpPosteriorMean m k x σn y xStar

/-- GP posterior predictive variance `\eqref{eq:gp_var}` bridged to
`ProbabilityTheory.gpPosteriorVar`. -/
noncomputable abbrev gpPosteriorVar [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σn : ℝ) (xStar : X) : ℝ :=
  ProbabilityTheory.gpPosteriorVar k x σn xStar

/-- GP posterior predictive standard deviation bridged to
`ProbabilityTheory.gpPosteriorStd`. -/
noncomputable abbrev gpPosteriorStd [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σn : ℝ) (xStar : X) : ℝ :=
  ProbabilityTheory.gpPosteriorStd k x σn xStar

end GPCarriers

/-! ### Section 2.3: Confidence Schedules, Calibration, and Exploration Objective -/

section ConfidenceDefs

/-- Finite-sample GP-UCB confidence multiplier
$\beta_t(\sigma_n, \gamma_{t-1}, \delta_t, B) =
\sigma_n \sqrt{2(\gamma_{t-1} + 1 + \ln(1 / \delta_t))} + B$ (Section 2.3, `main.tex:162`). -/
noncomputable def gpUcbBeta (σn γ δ B : ℝ) : ℝ :=
  σn * √(2 * (γ + 1 + Real.log (1 / δ))) + B

/-- Definitional expansion of `gpUcbBeta`. -/
theorem gpUcbBeta_def (σn γ δ B : ℝ) :
    gpUcbBeta σn γ δ B = σn * √(2 * (γ + 1 + Real.log (1 / δ))) + B := by rfl

/-- Coverage-calibrated GP predictive standard deviation
$\tilde{\sigma}(x) = \sqrt{\gamma^\star}\,\sigma(x)$ (Section 2.3, `main.tex:168`). -/
noncomputable def calibratedStd {X : Type*} (γStar : ℝ) (σ : X → ℝ) (x : X) : ℝ :=
  √γStar * σ x

/-- Definitional expansion of `calibratedStd`. -/
theorem calibratedStd_def {X : Type*} (γStar : ℝ) (σ : X → ℝ) :
    calibratedStd γStar σ = fun x ↦ √γStar * σ x := by rfl

/-- Pointwise evaluation of `calibratedStd`. -/
@[simp, grind =]
lemma calibratedStd_apply {X : Type*} (γStar : ℝ) (σ : X → ℝ) (x : X) :
    calibratedStd γStar σ x = √γStar * σ x := by rfl

/-- Linearized variance-seeking QP exploration objective
$J_{\mathrm{exp}}(u, s) = (u - u_{\mathrm{lin}})^\top R_s (u - u_{\mathrm{lin}}) + \rho s -
\alpha w^\top \sigma_t(x)$ (Section 2.3, `main.tex:173`). -/
def explorationObjective {m n : Type*} [Fintype m] [Fintype n]
    (Rs : Matrix m m ℝ) (uLin u : m → ℝ) (ρ s α : ℝ) (w σx : n → ℝ) : ℝ :=
  (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin)) + ρ * s - α * (w ⬝ᵥ σx)

/-- Definitional expansion of `explorationObjective`. -/
theorem explorationObjective_def {m n : Type*} [Fintype m] [Fintype n]
    (Rs : Matrix m m ℝ) (uLin u : m → ℝ) (ρ s α : ℝ) (w σx : n → ℝ) :
    explorationObjective Rs uLin u ρ s α w σx =
      (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin)) + ρ * s - α * (w ⬝ᵥ σx) := by rfl

end ConfidenceDefs

/-! ### Section 3: Control-Affine System, Quadratic Lyapunov Functions, and Box Constraints -/

section PlantAndLyapunovDefs

variable {n m p : Type*}

/-- Control-affine nonlinear plant $f(x, u) = A x + B u + g(x)$ (`\eqref{eq:plant}`). -/
def controlAffinePlant [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (g : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ u + g x

/-- Definitional expansion of `controlAffinePlant`. -/
theorem controlAffinePlant_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (g : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    controlAffinePlant A B g x u = A *ᵥ x + B *ᵥ u + g x := by rfl

/-- Coordinatewise evaluation of `controlAffinePlant`. -/
@[simp, grind =]
lemma controlAffinePlant_apply [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (g : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) (i : n) :
    controlAffinePlant A B g x u i = (A *ᵥ x) i + (B *ᵥ u) i + g x i := by rfl

/-- Nominal stabilizing linear feedback $u_{\mathrm{lin}}(x) = -K x$ (Section 3). -/
def nominalLinearFeedback [Fintype n] (K : Matrix m n ℝ) (x : n → ℝ) : m → ℝ :=
  -(K *ᵥ x)

/-- Definitional expansion of `nominalLinearFeedback`. -/
theorem nominalLinearFeedback_def [Fintype n] (K : Matrix m n ℝ) (x : n → ℝ) :
    nominalLinearFeedback K x = -(K *ᵥ x) := by rfl

/-- Coordinatewise evaluation of `nominalLinearFeedback`. -/
@[simp, grind =]
lemma nominalLinearFeedback_apply [Fintype n] (K : Matrix m n ℝ) (x : n → ℝ) (j : m) :
    nominalLinearFeedback K x j = -(K *ᵥ x) j := by rfl

/-- Discrete-time nominal closed-loop map $x_{\mathrm{nom}}^+ = A_d x + B_d u_{\mathrm{lin}}(x)$
(Assumption A1, `main.tex:279`). -/
def nominalClosedLoopMap [Fintype n] [Fintype m] (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x : n → ℝ) : n → ℝ :=
  Ad *ᵥ x + Bd *ᵥ nominalLinearFeedback K x

/-- Definitional expansion of `nominalClosedLoopMap`. -/
theorem nominalClosedLoopMap_def [Fintype n] [Fintype m] (Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (K : Matrix m n ℝ) (x : n → ℝ) :
    nominalClosedLoopMap Ad Bd K x = Ad *ᵥ x + Bd *ᵥ nominalLinearFeedback K x := by rfl

/-- Noisy linear output measurement $y_k = C x_k + \nu_k$ (`main.tex:186`). -/
def linearMeasurement [Fintype n] (C : Matrix p n ℝ) (x : n → ℝ) (ν : p → ℝ) : p → ℝ :=
  C *ᵥ x + ν

/-- Definitional expansion of `linearMeasurement`. -/
theorem linearMeasurement_def [Fintype n] (C : Matrix p n ℝ) (x : n → ℝ) (ν : p → ℝ) :
    linearMeasurement C x ν = C *ᵥ x + ν := by rfl

/-- Coordinatewise evaluation of `linearMeasurement`. -/
@[simp, grind =]
lemma linearMeasurement_apply [Fintype n] (C : Matrix p n ℝ) (x : n → ℝ) (ν : p → ℝ) (j : p) :
    linearMeasurement C x ν j = (C *ᵥ x) j + ν j := by rfl

/-- Quadratic Lyapunov function $V(x) = x^\top P x$. -/
def quadLyapunov [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

/-- Definitional expansion of `quadLyapunov`. -/
theorem quadLyapunov_def [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) :
    quadLyapunov P x = x ⬝ᵥ (P *ᵥ x) := by rfl

/-- The quadratic Lyapunov function vanishes at the origin. -/
@[simp, grind =]
lemma quadLyapunov_zero [Fintype n] (P : Matrix n n ℝ) :
    quadLyapunov P 0 = 0 := by
  simp [quadLyapunov_def]

/-- If $P$ is positive semidefinite, then $V(x) = x^\top P x \ge 0$. -/
theorem quadLyapunov_nonneg [Fintype n] {P : Matrix n n ℝ} (hP : P.PosSemidef) (x : n → ℝ) :
    0 ≤ quadLyapunov P x := by
  simpa [quadLyapunov_def] using hP.dotProduct_mulVec_nonneg x

/-- If $P$ is positive definite, then $V(x) = x^\top P x > 0$ for every nonzero $x \neq 0$. -/
theorem quadLyapunov_pos [Fintype n] {P : Matrix n n ℝ} (hP : P.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < quadLyapunov P x := by
  simpa [quadLyapunov_def] using hP.dotProduct_mulVec_pos hx

/-- Gradient $\nabla V(x) = 2 P x$ of the quadratic Lyapunov function $V(x) = x^\top P x$. -/
def quadLyapunovGrad [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) : n → ℝ :=
  (2 : ℝ) • (P *ᵥ x)

/-- Definitional expansion of `quadLyapunovGrad`. -/
theorem quadLyapunovGrad_def [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) :
    quadLyapunovGrad P x = (2 : ℝ) • (P *ᵥ x) := by rfl

/-- Coordinatewise evaluation of `quadLyapunovGrad`. -/
@[simp, grind =]
lemma quadLyapunovGrad_apply [Fintype n] (P : Matrix n n ℝ) (x : n → ℝ) (i : n) :
    quadLyapunovGrad P x i = 2 * (P *ᵥ x) i := by rfl

/-- The quadratic Lyapunov gradient vanishes at the origin. -/
@[simp, grind =]
lemma quadLyapunovGrad_zero [Fintype n] (P : Matrix n n ℝ) :
    quadLyapunovGrad P 0 = 0 := by
  ext i
  simp

/-- Ellipsoidal Lyapunov sublevel set $\Omega_\alpha(P) = \{x \mid V(x) \le \alpha\}$. -/
def lyapunovSublevelSet [Fintype n] (P : Matrix n n ℝ) (α : ℝ) : Set (n → ℝ) :=
  {x | quadLyapunov P x ≤ α}

/-- Definitional expansion of `lyapunovSublevelSet`. -/
theorem lyapunovSublevelSet_def [Fintype n] (P : Matrix n n ℝ) (α : ℝ) :
    lyapunovSublevelSet P α = {x | quadLyapunov P x ≤ α} := by rfl

/-- Membership characterization for `lyapunovSublevelSet`. -/
@[simp, grind =]
lemma mem_lyapunovSublevelSet_iff [Fintype n] (P : Matrix n n ℝ) (α : ℝ) (x : n → ℝ) :
    x ∈ lyapunovSublevelSet P α ↔ quadLyapunov P x ≤ α := by rfl

/-- Componentwise hyperrectangular box constraint set `\eqref{eq:box-constraints}`. -/
def boxSet {ι : Type*} (low high : ι → ℝ) : Set (ι → ℝ) :=
  Set.Icc low high

/-- Definitional expansion of `boxSet`. -/
theorem boxSet_def {ι : Type*} (low high : ι → ℝ) :
    boxSet low high = Set.Icc low high := by rfl

/-- Componentwise membership characterization for `boxSet`. -/
@[simp, grind =]
lemma mem_boxSet_iff {ι : Type*} (low high x : ι → ℝ) :
    x ∈ boxSet low high ↔ ∀ i, low i ≤ x i ∧ x i ≤ high i := by
  simp [boxSet_def, Set.mem_Icc, Pi.le_def, forall_and]

end PlantAndLyapunovDefs

/-! ### Section 4: GP-PCIS, CLF-QP, and Discrete-Time Assumption Predicates -/

section PcisDefs

variable {n m : Type*}

/-- Continuous-time GP-aware Lyapunov safety functional (`\eqref{eq:PCI}`, Algorithm 1):
$g_{\mathrm{safety}}(x, u) = \nabla V(x)^\top (A x + B u + \mu(x)) +
\beta \sigma(x) \|\nabla V(x)\|_2 + \lambda V(x)$. -/
noncomputable def contLyapunovSafetyLHS [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    (x : n → ℝ) (u : m → ℝ) : ℝ :=
  quadLyapunovGrad P x ⬝ᵥ (A *ᵥ x + B *ᵥ u + μ x) +
    β * σ x * √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) +
    lam * quadLyapunov P x

/-- Definitional expansion of `contLyapunovSafetyLHS`. -/
theorem contLyapunovSafetyLHS_def [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    contLyapunovSafetyLHS P A B μ σ β lam x u =
      quadLyapunovGrad P x ⬝ᵥ (A *ᵥ x + B *ᵥ u + μ x) +
        β * σ x * √(quadLyapunovGrad P x ⬝ᵥ quadLyapunovGrad P x) +
        lam * quadLyapunov P x := by rfl

/-- Continuous-time GP-aware probabilistic control-invariant set `\eqref{eq:PCI}`. -/
def contGPPCIS [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) : Set (n → ℝ) :=
  {x ∈ X | ∃ u ∈ U, contLyapunovSafetyLHS P A B μ σ β lam x u ≤ 0}

/-- Definitional expansion of `contGPPCIS`. -/
theorem contGPPCIS_def [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) :
    contGPPCIS P A B μ σ β lam X U =
      {x ∈ X | ∃ u ∈ U, contLyapunovSafetyLHS P A B μ σ β lam x u ≤ 0} := by rfl

/-- Membership characterization for `contGPPCIS`. -/
@[simp, grind =]
lemma mem_contGPPCIS_iff [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) (x : n → ℝ) :
    x ∈ contGPPCIS P A B μ σ β lam X U ↔
      x ∈ X ∧ ∃ u ∈ U, contLyapunovSafetyLHS P A B μ σ β lam x u ≤ 0 := by rfl

/-- Euclidean GP residual confidence envelope `\eqref{eq:hp-envelope}`, `\eqref{eq:gp_conf}`:
$\|g(x) - \mu(x)\|_2 \le \beta \sigma(x)$. -/
def InEuclideanGPEnvelope [Fintype n] (g μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ)
    (β : ℝ) (x : n → ℝ) : Prop :=
  √((g x - μ x) ⬝ᵥ (g x - μ x)) ≤ β * σ x

/-- Definitional expansion of `InEuclideanGPEnvelope`. -/
theorem inEuclideanGPEnvelope_def [Fintype n] (g μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ)
    (β : ℝ) (x : n → ℝ) :
    InEuclideanGPEnvelope g μ σ β x = (√((g x - μ x) ⬝ᵥ (g x - μ x)) ≤ β * σ x) := by rfl

/-- Characterization of `InEuclideanGPEnvelope`. -/
@[simp, grind =]
lemma inEuclideanGPEnvelope_iff [Fintype n] (g μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ)
    (β : ℝ) (x : n → ℝ) :
    InEuclideanGPEnvelope g μ σ β x ↔ √((g x - μ x) ⬝ᵥ (g x - μ x)) ≤ β * σ x := by rfl

/-- Weighted quadratic-plus-slack CLF-QP cost functional (`\eqref{eq:pcis_constraint}`). -/
def clfQpCost [Fintype m] (Rs : Matrix m m ℝ) (uLin u : m → ℝ) (ρ s : ℝ) : ℝ :=
  (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin)) + ρ * s

/-- Definitional expansion of `clfQpCost`. -/
theorem clfQpCost_def [Fintype m] (Rs : Matrix m m ℝ) (uLin u : m → ℝ) (ρ s : ℝ) :
    clfQpCost Rs uLin u ρ s = (u - uLin) ⬝ᵥ (Rs *ᵥ (u - uLin)) + ρ * s := by rfl

/-- Euclidean CLF-QP cost functional (`\eqref{eq:QP}`, Algorithm 1). -/
def euclideanClfQpCost [Fintype m] (uLin u : m → ℝ) (ρ s : ℝ) : ℝ :=
  (u - uLin) ⬝ᵥ (u - uLin) + ρ * s

/-- Definitional expansion of `euclideanClfQpCost`. -/
theorem euclideanClfQpCost_def [Fintype m] (uLin u : m → ℝ) (ρ s : ℝ) :
    euclideanClfQpCost uLin u ρ s = (u - uLin) ⬝ᵥ (u - uLin) + ρ * s := by rfl

/-- Feasibility predicate for the continuous-time relaxed CLF-QP `\eqref{eq:QP}`. -/
def IsContClfQpFeasible [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ) (U : Set (m → ℝ))
    (x : n → ℝ) (u : m → ℝ) (s : ℝ) : Prop :=
  u ∈ U ∧ 0 ≤ s ∧ contLyapunovSafetyLHS P A B μ σ β lam x u ≤ s

/-- Definitional expansion of `IsContClfQpFeasible`. -/
theorem isContClfQpFeasible_def [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    (U : Set (m → ℝ)) (x : n → ℝ) (u : m → ℝ) (s : ℝ) :
    IsContClfQpFeasible P A B μ σ β lam U x u s =
      (u ∈ U ∧ 0 ≤ s ∧ contLyapunovSafetyLHS P A B μ σ β lam x u ≤ s) := by rfl

/-- Characterization of `IsContClfQpFeasible`. -/
@[simp, grind =]
lemma isContClfQpFeasible_iff [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ : (n → ℝ) → (n → ℝ)) (σ : (n → ℝ) → ℝ) (β lam : ℝ)
    (U : Set (m → ℝ)) (x : n → ℝ) (u : m → ℝ) (s : ℝ) :
    IsContClfQpFeasible P A B μ σ β lam U x u s ↔
      u ∈ U ∧ 0 ≤ s ∧ contLyapunovSafetyLHS P A B μ σ β lam x u ≤ s := by rfl

/-- Assumption A1 (Nominal discrete-time control Lyapunov function, Section 4.4). -/
structure IsNominalCLF [Fintype n] [Fintype m] (P Ad : Matrix n n ℝ) (Bd : Matrix n m ℝ)
    (K : Matrix m n ℝ) (lam : ℝ) (D : Set (n → ℝ)) : Prop where
  /-- The Lyapunov matrix $P$ is positive definite. -/
  posDef_P : P.PosDef
  /-- The discrete-time Lyapunov decay rate $\lambda$ is strictly positive. -/
  decay_pos : 0 < lam
  /-- Along the nominal closed-loop map, $V(x_{\mathrm{nom}}^+) - V(x) \le -\lambda V(x)$ on $D$. -/
  nominal_decrease : ∀ x ∈ D,
    quadLyapunov P (nominalClosedLoopMap Ad Bd K x) - quadLyapunov P x ≤
      -lam * quadLyapunov P x

/-- Assumption A2 (Componentwise GP-UCB residual envelope, Section 4.4). -/
def InComponentwiseEnvelope (g μ σ : (n → ℝ) → (n → ℝ)) (β : ℝ) (x : n → ℝ) : Prop :=
  ∀ i : n, |g x i - μ x i| ≤ β * σ x i

/-- Definitional expansion of `InComponentwiseEnvelope`. -/
theorem inComponentwiseEnvelope_def (g μ σ : (n → ℝ) → (n → ℝ)) (β : ℝ) (x : n → ℝ) :
    InComponentwiseEnvelope g μ σ β x = (∀ i : n, |g x i - μ x i| ≤ β * σ x i) := by rfl

/-- Characterization of `InComponentwiseEnvelope`. -/
@[simp, grind =]
lemma inComponentwiseEnvelope_iff (g μ σ : (n → ℝ) → (n → ℝ)) (β : ℝ) (x : n → ℝ) :
    InComponentwiseEnvelope g μ σ β x ↔ ∀ i : n, |g x i - μ x i| ≤ β * σ x i := by rfl

/-- First-order discrete-time model Lyapunov increment
$\Delta V_{\mathrm{Euler}}(x, u) = V(A x + B u + \mu(x)) - V(x) +
\nabla V(x)^\top (g(x) - \mu(x))$ (Assumption A3, Section 4.4). -/
def discEulerModelDelta [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (g μ : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  quadLyapunov P (A *ᵥ x + B *ᵥ u + μ x) - quadLyapunov P x +
    quadLyapunovGrad P x ⬝ᵥ (g x - μ x)

/-- Definitional expansion of `discEulerModelDelta`. -/
theorem discEulerModelDelta_def [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (g μ : (n → ℝ) → (n → ℝ)) (x : n → ℝ) (u : m → ℝ) :
    discEulerModelDelta P A B g μ x u =
      quadLyapunov P (A *ᵥ x + B *ᵥ u + μ x) - quadLyapunov P x +
        quadLyapunovGrad P x ⬝ᵥ (g x - μ x) := by rfl

/-- Assumption A3 (Discretization truncation bound, Section 4.4). -/
def InDiscretizationBound [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (g μ : (n → ℝ) → (n → ℝ)) (η dt : ℝ) (x xNext : n → ℝ) (u : m → ℝ) : Prop :=
  |quadLyapunov P xNext - quadLyapunov P x - discEulerModelDelta P A B g μ x u| ≤ η * dt ^ 2

/-- Definitional expansion of `InDiscretizationBound`. -/
theorem inDiscretizationBound_def [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (g μ : (n → ℝ) → (n → ℝ)) (η dt : ℝ) (x xNext : n → ℝ) (u : m → ℝ) :
    InDiscretizationBound P A B g μ η dt x xNext u =
      (|quadLyapunov P xNext - quadLyapunov P x - discEulerModelDelta P A B g μ x u| ≤
        η * dt ^ 2) := by rfl

/-- Characterization of `InDiscretizationBound`. -/
@[simp, grind =]
lemma inDiscretizationBound_iff [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (g μ : (n → ℝ) → (n → ℝ)) (η dt : ℝ) (x xNext : n → ℝ) (u : m → ℝ) :
    InDiscretizationBound P A B g μ η dt x xNext u ↔
      |quadLyapunov P xNext - quadLyapunov P x - discEulerModelDelta P A B g μ x u| ≤
        η * dt ^ 2 := by rfl

/-- Assumption A4 (State estimation error bound $\|x - \hat{x}\|_2 \le \epsilon_x$, Section 4.4). -/
def InStateEstimateBound [Fintype n] (x xHat : n → ℝ) (εx : ℝ) : Prop :=
  √((x - xHat) ⬝ᵥ (x - xHat)) ≤ εx

/-- Definitional expansion of `InStateEstimateBound`. -/
theorem inStateEstimateBound_def [Fintype n] (x xHat : n → ℝ) (εx : ℝ) :
    InStateEstimateBound x xHat εx = (√((x - xHat) ⬝ᵥ (x - xHat)) ≤ εx) := by rfl

/-- Characterization of `InStateEstimateBound`. -/
@[simp, grind =]
lemma inStateEstimateBound_iff [Fintype n] (x xHat : n → ℝ) (εx : ℝ) :
    InStateEstimateBound x xHat εx ↔ √((x - xHat) ⬝ᵥ (x - xHat)) ≤ εx := by rfl

/-- Left-hand side of the discrete-time GP-PCIS QP safety constraint
`\eqref{eq:pcis_constraint}`. -/
def discLyapunovSafetyLHS [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ σ : (n → ℝ) → (n → ℝ)) (β η dt : ℝ) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  quadLyapunov P (A *ᵥ x + B *ᵥ u + μ x) - quadLyapunov P x +
    (∑ i : n, β * σ x i * |quadLyapunovGrad P x i|) + η * dt ^ 2

/-- Definitional expansion of `discLyapunovSafetyLHS`. -/
theorem discLyapunovSafetyLHS_def [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ σ : (n → ℝ) → (n → ℝ)) (β η dt : ℝ) (x : n → ℝ) (u : m → ℝ) :
    discLyapunovSafetyLHS P A B μ σ β η dt x u =
      quadLyapunov P (A *ᵥ x + B *ᵥ u + μ x) - quadLyapunov P x +
        (∑ i : n, β * σ x i * |quadLyapunovGrad P x i|) + η * dt ^ 2 := by rfl

/-- Feasibility predicate for the discrete-time GP-PCIS QP constraint
`\eqref{eq:pcis_constraint}`. -/
def IsDiscPcisConstraintFeasible [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ σ : (n → ℝ) → (n → ℝ)) (β η dt lam : ℝ) (U : Set (m → ℝ))
    (x : n → ℝ) (u : m → ℝ) (s : ℝ) : Prop :=
  u ∈ U ∧ 0 ≤ s ∧ discLyapunovSafetyLHS P A B μ σ β η dt x u ≤ -lam * quadLyapunov P x + s

/-- Definitional expansion of `IsDiscPcisConstraintFeasible`. -/
theorem isDiscPcisConstraintFeasible_def [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ σ : (n → ℝ) → (n → ℝ)) (β η dt lam : ℝ) (U : Set (m → ℝ))
    (x : n → ℝ) (u : m → ℝ) (s : ℝ) :
    IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u s =
      (u ∈ U ∧ 0 ≤ s ∧
        discLyapunovSafetyLHS P A B μ σ β η dt x u ≤ -lam * quadLyapunov P x + s) := by rfl

/-- Characterization of `IsDiscPcisConstraintFeasible`. -/
@[simp, grind =]
lemma isDiscPcisConstraintFeasible_iff [Fintype n] [Fintype m] (P A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (μ σ : (n → ℝ) → (n → ℝ)) (β η dt lam : ℝ) (U : Set (m → ℝ))
    (x : n → ℝ) (u : m → ℝ) (s : ℝ) :
    IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u s ↔
      u ∈ U ∧ 0 ≤ s ∧
        discLyapunovSafetyLHS P A B μ σ β η dt x u ≤ -lam * quadLyapunov P x + s := by rfl

/-- Discrete-time GP-aware probabilistic control-invariant set $\mathcal{S}_t$
(Theorem 4.1). -/
def discGPPCIS [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ σ : (n → ℝ) → (n → ℝ)) (β η dt lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) : Set (n → ℝ) :=
  {x ∈ X | ∃ u, IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u 0}

/-- Definitional expansion of `discGPPCIS`. -/
theorem discGPPCIS_def [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ σ : (n → ℝ) → (n → ℝ)) (β η dt lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) :
    discGPPCIS P A B μ σ β η dt lam X U =
      {x ∈ X | ∃ u, IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u 0} := by rfl

/-- Membership characterization for `discGPPCIS`. -/
@[simp, grind =]
lemma mem_discGPPCIS_iff [Fintype n] [Fintype m] (P A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (μ σ : (n → ℝ) → (n → ℝ)) (β η dt lam : ℝ)
    (X : Set (n → ℝ)) (U : Set (m → ℝ)) (x : n → ℝ) :
    x ∈ discGPPCIS P A B μ σ β η dt lam X U ↔
      x ∈ X ∧ ∃ u, IsDiscPcisConstraintFeasible P A B μ σ β η dt lam U x u 0 := by rfl

end PcisDefs

/-! ### Sections 5 and Appendix A: Benchmark Model Carriers -/

section BenchmarkDefs

/-- Continuous-time vector field $\dot{x}_1 = x_2$, $\dot{x}_2 = -2 x_2 + x_2^2 + u$
of the 2D polynomial benchmark (Section 5.1). -/
def poly2DPlant (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -2 * x 1 + (x 1) ^ 2 + u 0]

/-- Definitional expansion of `poly2DPlant`. -/
theorem poly2DPlant_def (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    poly2DPlant x u = ![x 1, -2 * x 1 + (x 1) ^ 2 + u 0] := by rfl

/-- Linearized state matrix $A = \begin{pmatrix} 0 & 1 \\ 0 & -2 \end{pmatrix}$ of the 2D
polynomial benchmark. -/
def poly2DMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![0, -2]]

/-- Definitional expansion of `poly2DMatA`. -/
theorem poly2DMatA_def :
    poly2DMatA = Matrix.of ![![0, 1], ![0, -2]] := by rfl

/-- Linearized input matrix $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$ of the 2D polynomial
benchmark. -/
def poly2DMatB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1]]

/-- Definitional expansion of `poly2DMatB`. -/
theorem poly2DMatB_def :
    poly2DMatB = Matrix.of ![![0], ![1]] := by rfl

/-- Quadratic unmodeled residual $g(x) = (0, x_2^2)^\top$ of the 2D polynomial benchmark. -/
def poly2DResidual (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![0, (x 1) ^ 2]

/-- Definitional expansion of `poly2DResidual`. -/
theorem poly2DResidual_def (x : Fin 2 → ℝ) :
    poly2DResidual x = ![0, (x 1) ^ 2] := by rfl

/-- Nominal LQR state weight $Q = 0.1 I_2$ for the 2D polynomial benchmark. -/
noncomputable def poly2DLqrQ : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional expansion of `poly2DLqrQ`. -/
theorem poly2DLqrQ_def :
    poly2DLqrQ = (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Nominal LQR control weight $R = 0.1 I_1$ for the 2D polynomial benchmark. -/
noncomputable def poly2DLqrR : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Definitional expansion of `poly2DLqrR`. -/
theorem poly2DLqrR_def :
    poly2DLqrR = (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Sampling interval $\Delta t = 0.01\,\mathrm{s}$ for the 2D polynomial benchmark. -/
noncomputable def poly2DSamplingStep : ℝ := 1 / 100

/-- Definitional value of `poly2DSamplingStep`. -/
theorem poly2DSamplingStep_def : poly2DSamplingStep = 1 / 100 := by rfl

/-- Physical and safety-band parameters for the three-tank cross-coupled water-level plant
(Section 5.2 and Appendix A, Table 8). -/
@[ext]
structure ThreeTankParams where
  /-- Cross-sectional areas $A_1, A_2, A_3$ of the three tanks ($\mathrm{m}^2$). -/
  area : Fin 3 → ℝ
  /-- Outlet Torricelli coefficients $c_{1\downarrow}, c_{2\downarrow}, c_{3\downarrow}$
  ($\mathrm{m}^{5/2}/\mathrm{s}$). -/
  cOut : Fin 3 → ℝ
  /-- Inter-tank Torricelli coefficient $c_{12}$ from tank $1$ to tank $2$. -/
  c12 : ℝ
  /-- Inter-tank Torricelli coefficient $c_{21}$ from tank $2$ to tank $1$. -/
  c21 : ℝ
  /-- Inter-tank Torricelli coefficient $c_{23}$ from tank $2$ to tank $3$. -/
  c23 : ℝ
  /-- Inter-tank Torricelli coefficient $c_{32}$ from tank $3$ to tank $2$. -/
  c32 : ℝ
  /-- Lower admissible water-level safety thresholds $h_1^{\min}, h_2^{\min}, h_3^{\min}$
  ($\mathrm{m}$). -/
  hMin : Fin 3 → ℝ
  /-- Upper admissible water-level safety thresholds $h_1^{\max}, h_2^{\max}, h_3^{\max}$
  ($\mathrm{m}$). -/
  hMax : Fin 3 → ℝ

end BenchmarkDefs

end

end Papers.arxiv_2605_09772
