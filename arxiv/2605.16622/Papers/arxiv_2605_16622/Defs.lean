module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Saether, Amir Kolic, Tomaso Poggio,
   Pierfrancesco Beneventano, "Does Weight Decay Enhance Training Stability?", arXiv:2605.16622
   (v1), https://arxiv.org/abs/2605.16622. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SimpleEigenvalueDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Weight Decay Dynamics at the Edge of Stability

Formalizes the foundational definitions, coordinate projections, structural assumptions, reduced
two-dimensional dynamical system, envelope vector field, and Neural Tangent Kernel (NTK)
quantities from Marius Saether, Amir Kolic, Tomaso Poggio, and Pierfrancesco Beneventano,
*"Does Weight Decay Enhance Training Stability?"* (`arXiv:2605.16622v1`).
-/

namespace Papers.arxiv_2605_16622

@[expose] public section

open scoped InnerProductSpace Matrix

/-! ### 1. Gradient Descent with Weight Decay and Regularized Objective -/

section GradientDescent

/-- One step of gradient descent with step size `η` and weight decay parameter `γ` on an
unregularized loss `L : E → ℝ` (`arXiv:2605.16622v1`, Appendix B, Eq. (7)):
`θ_{t+1} = (1 - η * γ) • θ_t - η • ∇ L(θ_t)`. -/
noncomputable def weightDecayStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η γ : ℝ) (θ : E) : E :=
  (1 - η * γ) • θ - η • gradient L θ

theorem weightDecayStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η γ : ℝ) (θ : E) :
    weightDecayStep L η γ θ = (1 - η * γ) • θ - η • gradient L θ := rfl

theorem weightDecayStep_eq_sub_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η γ : ℝ) (θ : E) :
    weightDecayStep L η γ θ = θ - η • (gradient L θ + γ • θ) := by
  rw [weightDecayStep_def, sub_smul, one_smul, smul_add, smul_smul]
  abel

/-- Iterated gradient descent trajectory with weight decay starting from `θ₀`. -/
noncomputable def weightDecayTrajectory {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η γ : ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 => weightDecayStep L η γ (weightDecayTrajectory L η γ θ₀ t)

@[simp]
theorem weightDecayTrajectory_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η γ : ℝ) (θ₀ : E) :
    weightDecayTrajectory L η γ θ₀ 0 = θ₀ := rfl

@[simp]
theorem weightDecayTrajectory_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (η γ : ℝ) (θ₀ : E) (t : ℕ) :
    weightDecayTrajectory L η γ θ₀ (t + 1) =
      weightDecayStep L η γ (weightDecayTrajectory L η γ θ₀ t) := rfl

/-- The `L²`-regularized loss `L̃(θ) = L(θ) + (γ / 2) * ‖θ‖ ^ 2` (`arXiv:2605.16622v1`,
Section 3). -/
noncomputable def regularizedLoss {E : Type*} [NormedAddCommGroup E]
    (L : E → ℝ) (γ : ℝ) (θ : E) : ℝ :=
  L θ + (γ / 2) * ‖θ‖ ^ 2

theorem regularizedLoss_def {E : Type*} [NormedAddCommGroup E] (L : E → ℝ) (γ : ℝ) (θ : E) :
    regularizedLoss L γ θ = L θ + (γ / 2) * ‖θ‖ ^ 2 := rfl

end GradientDescent

/-! ### 2. Loss Sharpness, Local Coordinates, and Structural Assumptions -/

section SharpnessAndSetup

/-- Loss sharpness `S(θ) = λ_max(∇² L(θ))`, defined as the top eigenvalue of the Hessian
operator `fderiv ℝ (gradient L) θ` (`arXiv:2605.16622v1`, Section 4.1 and Appendix B.1). -/
noncomputable def sharpness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θ : E) : ℝ :=
  (fderiv ℝ (gradient L) θ).maxEigenvalue

theorem sharpness_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θ : E) :
    sharpness L θ = (fderiv ℝ (gradient L) θ).maxEigenvalue := rfl

/-- Local coordinate `x(θ) = ⟪u, θ - θStar⟫` along the top sharpness eigenvector `u`
(`arXiv:2605.16622v1`, Appendix B.1, Eq. (8)). -/
noncomputable def localX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u θStar θ : E) : ℝ :=
  ⟪u, θ - θStar⟫_ℝ

theorem localX_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u θStar θ : E) :
    localX u θStar θ = ⟪u, θ - θStar⟫_ℝ := rfl

/-- Local coordinate `y(θ) = ⟪∇ S(θStar), θ - θStar⟫` along the sharpness gradient
(`arXiv:2605.16622v1`, Appendix B.1, Eq. (8)). -/
noncomputable def localY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θStar θ : E) : ℝ :=
  ⟪gradient (sharpness L) θStar, θ - θStar⟫_ℝ

theorem localY_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θStar θ : E) :
    localY L θStar θ = ⟪gradient (sharpness L) θStar, θ - θStar⟫_ℝ := rfl

/-- Global interaction offset `c_x = ⟪u, θStar⟫` (`arXiv:2605.16622v1`, Section 4.1 and
Appendix B.2). -/
noncomputable def globalOffsetX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u θStar : E) : ℝ :=
  ⟪u, θStar⟫_ℝ

theorem globalOffsetX_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u θStar : E) :
    globalOffsetX u θStar = ⟪u, θStar⟫_ℝ := rfl

/-- Global interaction offset `c_y = ⟪∇ S(θStar), θStar⟫` (`arXiv:2605.16622v1`, Section 4.1
and Appendix B.2). -/
noncomputable def globalOffsetY {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θStar : E) : ℝ :=
  ⟪gradient (sharpness L) θStar, θStar⟫_ℝ

theorem globalOffsetY_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θStar : E) :
    globalOffsetY L θStar = ⟪gradient (sharpness L) θStar, θStar⟫_ℝ := rfl

/-- Progressive sharpening coefficient `α = -⟪∇ L(θStar), ∇ S(θStar)⟫`
(`arXiv:2605.16622v1`, Section 4.1 and Appendix B.1, Assumption 3). -/
noncomputable def sharpeningCoeff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θStar : E) : ℝ :=
  -⟪gradient L θStar, gradient (sharpness L) θStar⟫_ℝ

theorem sharpeningCoeff_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θStar : E) :
    sharpeningCoeff L θStar = -⟪gradient L θStar, gradient (sharpness L) θStar⟫_ℝ := rfl

/-- Squared norm `β = ‖∇ S(θStar)‖ ^ 2` of the sharpness gradient (`arXiv:2605.16622v1`,
Appendix B.2). -/
noncomputable def sharpnessGradNormSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θStar : E) : ℝ :=
  ‖gradient (sharpness L) θStar‖ ^ 2

theorem sharpnessGradNormSq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (θStar : E) :
    sharpnessGradNormSq L θStar = ‖gradient (sharpness L) θStar‖ ^ 2 := rfl

/-- Structural assumptions at the Edge of Stability reference point `θStar`
(`arXiv:2605.16622v1`, Appendix B.1, Assumptions 1–3):
1. `L` is `C³` at `θStar`, `S(θStar) = 2 / η` is a simple top eigenvalue of `∇² L(θStar)` with
   unit eigenvector `u` and spectral gap `ε > 0` on `{u}ᗮ`;
2. `⟪∇ S(θStar), u⟫ = 0` and `∇ L(θStar), ∇ S(θStar) ∈ ker(∇² L(θStar))`;
3. `α = -⟪∇ L(θStar), ∇ S(θStar)⟫ > 0`. -/
structure EoSReferenceSetup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : E → ℝ) (η γ : ℝ) (θStar u : E) : Prop where
  eta_pos : 0 < η
  gamma_pos : 0 < γ
  contDiff_three : ContDiffAt ℝ 3 L θStar
  sharpness_eq_threshold : sharpness L θStar = 2 / η
  simple_top_eig : (fderiv ℝ (gradient L) θStar).IsSimpleTopEigenvalue
  u_unit : ‖u‖ = 1
  u_eigenvector : fderiv ℝ (gradient L) θStar u = sharpness L θStar • u
  spectral_gap : ∃ ε > 0, ∀ w : E, ⟪u, w⟫_ℝ = 0 →
    ⟪fderiv ℝ (gradient L) θStar w, w⟫_ℝ ≤ (2 / η - ε) * ‖w‖ ^ 2
  gradSharpness_orth_u : ⟪gradient (sharpness L) θStar, u⟫_ℝ = 0
  gradLoss_in_ker : fderiv ℝ (gradient L) θStar (gradient L θStar) = 0
  gradSharpness_in_ker : fderiv ℝ (gradient L) θStar (gradient (sharpness L) θStar) = 0
  alpha_pos : 0 < sharpeningCoeff L θStar

end SharpnessAndSetup

/-! ### 3. Reduced Discrete Dynamical System, Bifurcation Threshold, and Envelope ODE -/

section ReducedDynamics

/-- One step of the reduced two-dimensional discrete dynamical system for `(x_t, y_t)`
(`arXiv:2605.16622v1`, Section 4.1 Eqs. (1)–(2) and Appendix B.3):
`x_{t+1} = -x_t * (1 + η * y_t + η * γ) - η * γ * c_x`,
`y_{t+1} = y_t * (1 - η * γ) + η * (α - β * x_t ^ 2 / 2) - η * γ * c_y`. -/
noncomputable def reducedStep (η γ α β c_x c_y : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 * (1 + η * p.2 + η * γ) - η * γ * c_x,
   p.2 * (1 - η * γ) + η * (α - β * (p.1 ^ 2 / 2)) - η * γ * c_y)

@[simp]
theorem reducedStep_fst (η γ α β c_x c_y x y : ℝ) :
    (reducedStep η γ α β c_x c_y (x, y)).1 = -x * (1 + η * y + η * γ) - η * γ * c_x := rfl

@[simp]
theorem reducedStep_snd (η γ α β c_x c_y x y : ℝ) :
    (reducedStep η γ α β c_x c_y (x, y)).2 =
      y * (1 - η * γ) + η * (α - β * (x ^ 2 / 2)) - η * γ * c_y := rfl

/-- Iterated trajectory of the reduced discrete dynamical system starting from `(x₀, y₀)`. -/
noncomputable def reducedTrajectory (η γ α β c_x c_y x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | t + 1 => reducedStep η γ α β c_x c_y (reducedTrajectory η γ α β c_x c_y x₀ y₀ t)

@[simp]
theorem reducedTrajectory_zero (η γ α β c_x c_y x₀ y₀ : ℝ) :
    reducedTrajectory η γ α β c_x c_y x₀ y₀ 0 = (x₀, y₀) := rfl

@[simp]
theorem reducedTrajectory_succ (η γ α β c_x c_y x₀ y₀ : ℝ) (t : ℕ) :
    reducedTrajectory η γ α β c_x c_y x₀ y₀ (t + 1) =
      reducedStep η γ α β c_x c_y (reducedTrajectory η γ α β c_x c_y x₀ y₀ t) := rfl

/-- Critical global interaction threshold `c_y^crit = α / γ + γ` (`arXiv:2605.16622v1`,
Section 4.2 Eq. (4) and Appendix B.3 Theorem B.1). -/
noncomputable def criticalGlobalOffset (α γ : ℝ) : ℝ :=
  α / γ + γ

theorem criticalGlobalOffset_def (α γ : ℝ) :
    criticalGlobalOffset α γ = α / γ + γ := rfl

/-- Squared period-2 oscillation amplitude `Δ² = 2 * (α + γ ^ 2 - γ * c_y) / β`
(`arXiv:2605.16622v1`, Appendix B.3). -/
noncomputable def periodTwoAmplitudeSq (α β γ c_y : ℝ) : ℝ :=
  2 * (α + γ ^ 2 - γ * c_y) / β

theorem periodTwoAmplitudeSq_def (α β γ c_y : ℝ) :
    periodTwoAmplitudeSq α β γ c_y = 2 * (α + γ ^ 2 - γ * c_y) / β := rfl

/-- Resting period-2 oscillation amplitude `Δ = √(2 * (α + γ ^ 2 - γ * c_y) / β)`
(`arXiv:2605.16622v1`, Section 4.2 Eq. (3) and Appendix B.3). -/
noncomputable def periodTwoAmplitude (α β γ c_y : ℝ) : ℝ :=
  Real.sqrt (periodTwoAmplitudeSq α β γ c_y)

theorem periodTwoAmplitude_def (α β γ c_y : ℝ) :
    periodTwoAmplitude α β γ c_y = Real.sqrt (periodTwoAmplitudeSq α β γ c_y) := rfl

/-- Continuous-time envelope vector field for `(X(τ), Y(τ))` at `c_x = c_y = 0`
(`arXiv:2605.16622v1`, Appendix B.3):
`dX/dτ = X * (Y + γ)`, `dY/dτ = α - (β / 2) * X ^ 2 - γ * Y`. -/
noncomputable def envelopeVectorField (α β γ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (p.2 + γ), α - (β / 2) * p.1 ^ 2 - γ * p.2)

@[simp]
theorem envelopeVectorField_fst (α β γ X Y : ℝ) :
    (envelopeVectorField α β γ (X, Y)).1 = X * (Y + γ) := rfl

@[simp]
theorem envelopeVectorField_snd (α β γ X Y : ℝ) :
    (envelopeVectorField α β γ (X, Y)).2 = α - (β / 2) * X ^ 2 - γ * Y := rfl

/-- Underdamped angular oscillation frequency `ω_d = √(8 * α + 7 * γ ^ 2) / 2`
(`arXiv:2605.16622v1`, Appendix B.3). -/
noncomputable def underdampedFrequency (α γ : ℝ) : ℝ :=
  Real.sqrt (8 * α + 7 * γ ^ 2) / 2

theorem underdampedFrequency_def (α γ : ℝ) :
    underdampedFrequency α γ = Real.sqrt (8 * α + 7 * γ ^ 2) / 2 := rfl

end ReducedDynamics

/-! ### 4. Empirical Neural Tangent Kernel (NTK) and Rank-One Alignment Quantities -/

section NTKDefs

/-- Empirical Neural Tangent Kernel `Θ = J * Jᵀ ∈ ℝ^{N × N}` for Jacobian `J ∈ ℝ^{N × P}`
(`arXiv:2605.16622v1`, Section 5). -/
def empiricalNTK {N P : Type*} [Fintype P] (J : Matrix N P ℝ) : Matrix N N ℝ :=
  J * Jᵀ

theorem empiricalNTK_def {N P : Type*} [Fintype P] (J : Matrix N P ℝ) :
    empiricalNTK J = J * Jᵀ := rfl

/-- Gauss–Newton matrix `Jᵀ * J ∈ ℝ^{P × P}` for Jacobian `J ∈ ℝ^{N × P}`
(`arXiv:2605.16622v1`, Section 5, Eq. (5)). -/
def gaussNewtonMatrix {N P : Type*} [Fintype N] (J : Matrix N P ℝ) : Matrix P P ℝ :=
  Jᵀ * J

theorem gaussNewtonMatrix_def {N P : Type*} [Fintype N] (J : Matrix N P ℝ) :
    gaussNewtonMatrix J = Jᵀ * J := rfl

/-- Ratio `α_t = ‖v_t‖ ^ 2 / c_t ^ 2` between the output-norm component and the sharpness
component of the rank-1 NTK (`arXiv:2605.16622v1`, Section 5 Lemma 5.1 and Appendix C). -/
noncomputable def ntkOutputRatio (vNormSq cSq : ℝ) : ℝ :=
  vNormSq / cSq

theorem ntkOutputRatio_def (vNormSq cSq : ℝ) :
    ntkOutputRatio vNormSq cSq = vNormSq / cSq := rfl

/-- Rank-one NTK approximation `K_t = c_t ^ 2 • (Xᵀ * X) + vNormSq • vecMulVec yHat yHat`
(`arXiv:2605.16622v1`, Section 5 and Appendix C, Eq. (12)). -/
def rankOneNTK {d n : Type*} [Fintype d] (X : Matrix d n ℝ) (yHat : n → ℝ)
    (cSq vNormSq : ℝ) : Matrix n n ℝ :=
  cSq • (Xᵀ * X) + vNormSq • Matrix.vecMulVec yHat yHat

theorem rankOneNTK_def {d n : Type*} [Fintype d] (X : Matrix d n ℝ) (yHat : n → ℝ)
    (cSq vNormSq : ℝ) :
    rankOneNTK X yHat cSq vNormSq = cSq • (Xᵀ * X) + vNormSq • Matrix.vecMulVec yHat yHat := rfl

end NTKDefs

end

end Papers.arxiv_2605_16622
