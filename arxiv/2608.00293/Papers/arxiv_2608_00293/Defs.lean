module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Definitions for Phase-Field Curvature Flow with Triple Junction Drag

Shared definitions and `@[simp]` / `*_def` API for the sharp-interface network evolution,
multi-well potentials, Jacobian junction detector, matrix-valued mobility, Modica–Mortola
energy, stress-energy tensor, minimizing-movement variational scheme, exact translating
profiles, and discrete finite-difference Lyapunov functional.

## Main declarations

- `rot90`, `unitTangent`, `unitNormal`, `curvatureFromJet`, `normalVelocityFromJet`,
  `parametricLength`, `networkMetricInner`, `IsParametricNetworkSolution`,
  `IsCurvatureDragEvolution`: sharp-interface planar triple-junction network formulation.
- `cubeRootWell`, `tripleWellPotential`, `tetrahedralWell`, `fourPhasePotential`,
  `simplexWellPotential`, `geodesicCurveEnergy`, `geodesicDistance`: multi-well potentials and
  geodesic surface tensions.
- `gramMatrix`, `jacobianDet`, `mobilityKernel`, `mobilityMatrix`, `invMobilityMatrix`,
  `simplifiedInvMobilityMatrix`, `simplifiedMobilityMatrix`, `junctionCountIntegral`:
  Jacobian determinant, matrix-valued mobility, Woodbury inverse, and junction count.
- `modicaMortolaEnergy`, `stressEnergyTensor`, `minimizingMovementStep`,
  `tripleJunctionPenalty`, `grimReaperProfile`, `grimReaperVelocity`, `discreteModicaMortola`,
  `discreteProximalMajorant`: variational, asymptotic, traveling-wave, and discrete objects.

## Source correspondence

- `2-sharpinterface.tex` (`\eqref{curvaturemotion}`,
  `\eqref{drag}`, `\eqref{eq:parametricenergy}`, `\eqref{eq:metric}`, `\eqref{eq:pde}`).
- `4-ourmodel.tex` (`\eqref{triplewellpotential}`,
  `\eqref{eq:distance}`, `\eqref{eq:dragphasefield}`, `\eqref{eq:mobility}`,
  `\eqref{eq:jacobian}`, `\eqref{eq:woodbury}`, `\eqref{eq:mm}`).
- `5-jacobian.tex` (`\eqref{eq:ntj}`).
- `6-variational.tex` (`\eqref{minimizingmovement}`,
  `\eqref{eq:tjperturbation}`).
- `7-asymptotics.tex` (`\eqref{eq:tjprofile}`,
  `\eqref{eq:forcebalance}`, `\eqref{eq:simplifiedmob}`).
- `8-numerics.tex` (`\eqref{translating_solution}`,
  `\eqref{angle}`, `\eqref{exact_velocity}`, `\eqref{eq:stability0}`, `\eqref{eq:stability1}`).
- `9-generalization.tex` (`\eqref{eq:mobility4}`,
  `\eqref{eq:quantity}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix

/-! ### Sharp-Interface Planar Network Definitions -/

/-- Counterclockwise rotation by $\pi / 2$ on $\mathbb{R}^2$. -/
noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 1, v 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp

/-- Defining formula for `rot90`. -/
theorem rot90_def (v : EuclideanSpace ℝ (Fin 2)) : rot90 v = !₂[-v 1, v 0] := rfl

@[simp]
theorem rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := rfl

@[simp]
theorem rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := rfl

/-- Unit tangent vector $v / \|v\|$ of a planar tangent vector $v$ (equal to $0$ when $v = 0$). -/
noncomputable def unitTangent (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖v‖⁻¹ • v

/-- Defining formula for `unitTangent`. -/
theorem unitTangent_def (v : EuclideanSpace ℝ (Fin 2)) : unitTangent v = ‖v‖⁻¹ • v := rfl

@[simp]
theorem unitTangent_zero : unitTangent 0 = 0 := by
  simp [unitTangent_def]

/-- Counterclockwise unit normal $\nu = J (v / \|v\|)$ associated with a tangent vector $v$. -/
noncomputable def unitNormal (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  rot90 (unitTangent v)

/-- Defining formula for `unitNormal`. -/
theorem unitNormal_def (v : EuclideanSpace ℝ (Fin 2)) :
    unitNormal v = rot90 (unitTangent v) := rfl

@[simp]
theorem unitNormal_zero : unitNormal 0 = 0 := by
  simp [unitNormal_def]

/-- Signed curvature $\kappa = \langle \gamma_{xx}, \nu \rangle / \|\gamma_x\|^2$ from first and
second spatial derivatives. -/
noncomputable def curvatureFromJet (γ_x γ_xx : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ γ_xx (unitNormal γ_x) / ‖γ_x‖ ^ 2

/-- Defining formula for `curvatureFromJet`. -/
theorem curvatureFromJet_def (γ_x γ_xx : EuclideanSpace ℝ (Fin 2)) :
    curvatureFromJet γ_x γ_xx = inner ℝ γ_xx (unitNormal γ_x) / ‖γ_x‖ ^ 2 := rfl

/-- Normal velocity $v = \langle \gamma_t, \nu \rangle$ from tangent and velocity vectors. -/
noncomputable def normalVelocityFromJet (γ_x γ_t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ γ_t (unitNormal γ_x)

/-- Defining formula for `normalVelocityFromJet`. -/
theorem normalVelocityFromJet_def (γ_x γ_t : EuclideanSpace ℝ (Fin 2)) :
    normalVelocityFromJet γ_x γ_t = inner ℝ γ_t (unitNormal γ_x) := rfl

/-- Surface-tension weighted total length $\sum_{i=1}^3 \sigma_i \int_0^1 \|\partial_x \gamma_i\|
\, dx$ of a three-branch network. -/
noncomputable def parametricLength (σ : Fin 3 → ℝ)
    (γ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 3, σ i * ∫ x in (0 : ℝ)..1, ‖deriv (γ i) x‖

/-- Defining formula for `parametricLength`. -/
theorem parametricLength_def (σ : Fin 3 → ℝ) (γ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) :
    parametricLength σ γ = ∑ i : Fin 3, σ i * ∫ x in (0 : ℝ)..1, ‖deriv (γ i) x‖ := rfl

/-- Dissipation inner product on perturbations $(\xi^i)_{i=1}^3, (\eta^i)_{i=1}^3$ combining
normal $L^2$ curve dissipation and Euclidean triple-junction drag. -/
noncomputable def networkMetricInner (mGB : Fin 3 → ℝ) (mTJ : ℝ)
    (γ ξ η : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ i : Fin 3, (1 / mGB i) *
      ∫ x in (0 : ℝ)..1,
        inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
          inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) +
    (1 / mTJ) * inner ℝ (ξ 0 0) (η 0 0)

/-- Defining formula for `networkMetricInner`. -/
theorem networkMetricInner_def (mGB : Fin 3 → ℝ) (mTJ : ℝ)
    (γ ξ η : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) :
    networkMetricInner mGB mTJ γ ξ η =
      (∑ i : Fin 3, (1 / mGB i) *
          ∫ x in (0 : ℝ)..1,
            inner ℝ (ξ i x) (unitNormal (deriv (γ i) x)) *
              inner ℝ (η i x) (unitNormal (deriv (γ i) x)) * ‖deriv (γ i) x‖) +
        (1 / mTJ) * inner ℝ (ξ 0 0) (η 0 0) := rfl

/-- Parametrized initial-boundary value problem for a three-branch network moving by curvature
with triple junction drag on $[0, 1] \times [0, T]$. -/
def IsParametricNetworkSolution (σ mGB : Fin 3 → ℝ) (mTJ T : ℝ)
    (γ₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2))
    (γ : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
    deriv (fun s ↦ γ i x s) t =
      (σ i * mGB i / ‖deriv (fun y ↦ γ i y t) x‖ ^ 2) •
        deriv (deriv (fun y ↦ γ i y t)) x) ∧
  (∀ i j : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T, γ i 0 t = γ j 0 t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    deriv (fun s ↦ γ 0 0 s) t =
      mTJ • ∑ j : Fin 3, σ j • unitTangent (deriv (fun y ↦ γ j y t) 0)) ∧
  (∀ i : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T, γ i 1 t = γ₀ i 1) ∧
  (∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, γ i x 0 = γ₀ i x)

/-- Defining equivalence for `IsParametricNetworkSolution`. -/
theorem isParametricNetworkSolution_iff (σ mGB : Fin 3 → ℝ) (mTJ T : ℝ)
    (γ₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2))
    (γ : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsParametricNetworkSolution σ mGB mTJ T γ₀ γ ↔
      (∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
        deriv (fun s ↦ γ i x s) t =
          (σ i * mGB i / ‖deriv (fun y ↦ γ i y t) x‖ ^ 2) •
            deriv (deriv (fun y ↦ γ i y t)) x) ∧
      (∀ i j : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T, γ i 0 t = γ j 0 t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        deriv (fun s ↦ γ 0 0 s) t =
          mTJ • ∑ j : Fin 3, σ j • unitTangent (deriv (fun y ↦ γ j y t) 0)) ∧
      (∀ i : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T, γ i 1 t = γ₀ i 1) ∧
      (∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, γ i x 0 = γ₀ i x) := Iff.rfl

/-- Geometric evolution laws $v_i = \sigma_i m_{GB}^{(i)} \kappa_i$ along each branch and
$\dot{p}(t) = m_{TJ} \sum_{i=1}^3 \sigma_i \tau_i$ at the triple junction
$p(t) = \gamma_i(0, t)$. -/
def IsCurvatureDragEvolution (σ mGB : Fin 3 → ℝ) (mTJ T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2))
    (γ : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
    normalVelocityFromJet (deriv (fun y ↦ γ i y t) x) (deriv (fun s ↦ γ i x s) t) =
      σ i * mGB i *
        curvatureFromJet (deriv (fun y ↦ γ i y t) x)
          (deriv (deriv (fun y ↦ γ i y t)) x)) ∧
  (∀ i : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T, γ i 0 t = p t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T,
    deriv p t = mTJ • ∑ i : Fin 3, σ i • unitTangent (deriv (fun y ↦ γ i y t) 0))

/-- Defining equivalence for `IsCurvatureDragEvolution`. -/
theorem isCurvatureDragEvolution_iff (σ mGB : Fin 3 → ℝ) (mTJ T : ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin 2))
    (γ : Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCurvatureDragEvolution σ mGB mTJ T p γ ↔
      (∀ i : Fin 3, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
        normalVelocityFromJet (deriv (fun y ↦ γ i y t) x) (deriv (fun s ↦ γ i x s) t) =
          σ i * mGB i *
            curvatureFromJet (deriv (fun y ↦ γ i y t) x)
              (deriv (deriv (fun y ↦ γ i y t)) x)) ∧
      (∀ i : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) T, γ i 0 t = p t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        deriv p t = mTJ • ∑ i : Fin 3, σ i • unitTangent (deriv (fun y ↦ γ i y t) 0)) := Iff.rfl

/-! ### Multi-Well Potentials and Geodesic Distance -/

/-- The three cube roots of unity $\alpha_1, \alpha_2, \alpha_3 \in \mathbb{R}^2$ forming the wells
of the symmetric three-phase potential. -/
noncomputable def cubeRootWell : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[-1 / 2, Real.sqrt 3 / 2]
  | 2 => !₂[-1 / 2, -Real.sqrt 3 / 2]

@[simp]
theorem cubeRootWell_zero : cubeRootWell 0 = !₂[1, 0] := rfl

@[simp]
theorem cubeRootWell_one : cubeRootWell 1 = !₂[-1 / 2, Real.sqrt 3 / 2] := rfl

@[simp]
theorem cubeRootWell_two : cubeRootWell 2 = !₂[-1 / 2, -Real.sqrt 3 / 2] := rfl

/-- General $N$-well potential $W(x) = c \prod_{i=1}^N \|x - \alpha_i\|^2$ on
$\mathbb{R}^d$. -/
noncomputable def simplexWellPotential {N d : ℕ} (c : ℝ)
    (wells : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c * ∏ i : Fin N, ‖x - wells i‖ ^ 2

/-- Defining formula for `simplexWellPotential`. -/
theorem simplexWellPotential_def {N d : ℕ} (c : ℝ)
    (wells : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    simplexWellPotential c wells x = c * ∏ i : Fin N, ‖x - wells i‖ ^ 2 := rfl

/-- Symmetric triple-well potential $W(x) = C_\alpha \prod_{i=1}^3 \|x - \alpha_i\|^2$ on
$\mathbb{R}^2$. -/
noncomputable def tripleWellPotential (cAlpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  simplexWellPotential cAlpha cubeRootWell x

/-- Defining formula for `tripleWellPotential`. -/
theorem tripleWellPotential_def (cAlpha : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tripleWellPotential cAlpha x = cAlpha * ∏ i : Fin 3, ‖x - cubeRootWell i‖ ^ 2 := rfl

/-- The four regular tetrahedral vertices $\beta_1, \beta_2, \beta_3, \beta_4 \in \mathbb{R}^3$
forming the wells of the four-phase potential. -/
noncomputable def tetrahedralWell : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[2 / Real.sqrt 3, 0, -(1 / 2) * Real.sqrt (2 / 3)]
  | 1 => !₂[-1 / Real.sqrt 3, 1, -(1 / 2) * Real.sqrt (2 / 3)]
  | 2 => !₂[-1 / Real.sqrt 3, -1, -(1 / 2) * Real.sqrt (2 / 3)]
  | 3 => !₂[0, 0, (3 / 2) * Real.sqrt (2 / 3)]

@[simp]
theorem tetrahedralWell_zero :
    tetrahedralWell 0 = !₂[2 / Real.sqrt 3, 0, -(1 / 2) * Real.sqrt (2 / 3)] := rfl

@[simp]
theorem tetrahedralWell_one :
    tetrahedralWell 1 = !₂[-1 / Real.sqrt 3, 1, -(1 / 2) * Real.sqrt (2 / 3)] := rfl

@[simp]
theorem tetrahedralWell_two :
    tetrahedralWell 2 = !₂[-1 / Real.sqrt 3, -1, -(1 / 2) * Real.sqrt (2 / 3)] := rfl

@[simp]
theorem tetrahedralWell_three :
    tetrahedralWell 3 = !₂[0, 0, (3 / 2) * Real.sqrt (2 / 3)] := rfl

/-- Four-phase potential $W(x) = C_\beta \prod_{i=1}^4 \|x - \beta_i\|^2$ on
$\mathbb{R}^3$. -/
noncomputable def fourPhasePotential (cBeta : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  simplexWellPotential cBeta tetrahedralWell x

/-- Defining formula for `fourPhasePotential`. -/
theorem fourPhasePotential_def (cBeta : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    fourPhasePotential cBeta x = cBeta * ∏ i : Fin 4, ‖x - tetrahedralWell i‖ ^ 2 := rfl

/-- Weighted arclength $\int_0^1 \sqrt{2 W(c(s))} \|\dot{c}(s)\| \, ds$ of a path $c$. -/
noncomputable def geodesicCurveEnergy {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.sqrt (2 * W (c s)) * ‖deriv c s‖

/-- Defining formula for `geodesicCurveEnergy`. -/
theorem geodesicCurveEnergy_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin d)) :
    geodesicCurveEnergy W c = ∫ s in (0 : ℝ)..1, Real.sqrt (2 * W (c s)) * ‖deriv c s‖ := rfl

/-- Baldo geodesic distance $d(\alpha, \beta)$ induced by the potential $W$ between $\alpha$ and
$\beta$. -/
noncomputable def geodesicDistance {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf { E : ℝ | ∃ c : ℝ → EuclideanSpace ℝ (Fin d),
    ContDiff ℝ 1 c ∧ c 0 = α ∧ c 1 = β ∧ E = geodesicCurveEnergy W c }

/-- Defining formula for `geodesicDistance`. -/
theorem geodesicDistance_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : EuclideanSpace ℝ (Fin d)) :
    geodesicDistance W α β =
      sInf { E : ℝ | ∃ c : ℝ → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ 1 c ∧ c 0 = α ∧ c 1 = β ∧ E = geodesicCurveEnergy W c } := rfl

/-! ### Jacobian Determinant and Matrix-Valued Mobility -/

/-- The $2 \times 2$ Gram matrix $G^\top G$ of a spatial gradient matrix $G \in
\mathbb{R}^{d \times 2}$. -/
def gramMatrix {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Gᵀ * G

/-- Defining formula for `gramMatrix`. -/
theorem gramMatrix_def {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) :
    gramMatrix G = Gᵀ * G := rfl

/-- Jacobian determinant $J_u = \sqrt{\det(G^\top G)}$ of a gradient matrix
$G \in \mathbb{R}^{d \times 2}$. -/
noncomputable def jacobianDet {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (gramMatrix G).det

/-- Defining formula for `jacobianDet`. -/
theorem jacobianDet_def {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ) :
    jacobianDet G = Real.sqrt (gramMatrix G).det := rfl

/-- Inner $2 \times 2$ matrix $\varepsilon m_{TJ} (G^\top G + I_2)^2 + \frac{J_u}{A_W} G^\top G$
inverted in the matrix-valued mobility definition. -/
noncomputable def mobilityKernel {d : ℕ} (A_W eps m_TJ : ℝ)
    (G : Matrix (Fin d) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (eps * m_TJ) • (gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 +
    (jacobianDet G / A_W) • gramMatrix G

/-- Defining formula for `mobilityKernel`. -/
theorem mobilityKernel_def {d : ℕ} (A_W eps m_TJ : ℝ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    mobilityKernel A_W eps m_TJ G =
      (eps * m_TJ) • (gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 +
        (jacobianDet G / A_W) • gramMatrix G := rfl

/-- Matrix-valued mobility factor $M(\nabla u) \in \mathbb{R}^{d \times d}$ for general
$N = d + 1$ phases. -/
noncomputable def mobilityMatrix {d : ℕ} (A_W eps m_TJ : ℝ)
    (G : Matrix (Fin d) (Fin 2) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) -
    (jacobianDet G / A_W) • (G * (mobilityKernel A_W eps m_TJ G)⁻¹ * Gᵀ)

/-- Defining formula for `mobilityMatrix`. -/
theorem mobilityMatrix_def {d : ℕ} (A_W eps m_TJ : ℝ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    mobilityMatrix A_W eps m_TJ G =
      (1 : Matrix (Fin d) (Fin d) ℝ) -
        (jacobianDet G / A_W) • (G * (mobilityKernel A_W eps m_TJ G)⁻¹ * Gᵀ) := rfl

/-- Woodbury inverse mobility matrix $I_d + \frac{J_u}{\varepsilon m_{TJ} A_W}
G (G^\top G + I_2)^{-2} G^\top$. -/
noncomputable def invMobilityMatrix {d : ℕ} (A_W eps m_TJ : ℝ)
    (G : Matrix (Fin d) (Fin 2) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) +
    (jacobianDet G / (eps * m_TJ * A_W)) •
      (G * ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * Gᵀ)

/-- Defining formula for `invMobilityMatrix`. -/
theorem invMobilityMatrix_def {d : ℕ} (A_W eps m_TJ : ℝ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    invMobilityMatrix A_W eps m_TJ G =
      (1 : Matrix (Fin d) (Fin d) ℝ) +
        (jacobianDet G / (eps * m_TJ * A_W)) •
          (G * ((gramMatrix G + (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * Gᵀ) := rfl

/-- Simplified inverse mobility matrix $I_2 + \frac{J_u}{A_W \varepsilon m_{TJ}}
(G G^\top + I_2)^{-1}$ for $N = 3$ phases ($d = 2$). -/
noncomputable def simplifiedInvMobilityMatrix (A_W eps m_TJ : ℝ)
    (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (jacobianDet G / (A_W * eps * m_TJ)) • (G * Gᵀ + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹

/-- Defining formula for `simplifiedInvMobilityMatrix`. -/
theorem simplifiedInvMobilityMatrix_def (A_W eps m_TJ : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    simplifiedInvMobilityMatrix A_W eps m_TJ G =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (jacobianDet G / (A_W * eps * m_TJ)) •
          (G * Gᵀ + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := rfl

/-- Simplified $2 \times 2$ mobility matrix for $N = 3$ phases ($d = 2$). -/
noncomputable def simplifiedMobilityMatrix (A_W eps m_TJ : ℝ)
    (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (simplifiedInvMobilityMatrix A_W eps m_TJ G)⁻¹

/-- Defining formula for `simplifiedMobilityMatrix`. -/
theorem simplifiedMobilityMatrix_def (A_W eps m_TJ : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    simplifiedMobilityMatrix A_W eps m_TJ G =
      (simplifiedInvMobilityMatrix A_W eps m_TJ G)⁻¹ := rfl

/-- Normalized Jacobian integral $N_{TJ} = \frac{1}{A_W} \int_\Omega J(x) \, d\mu(x)$ estimating
the number of triple junctions in $\Omega$. -/
noncomputable def junctionCountIntegral (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
    (A_W : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / A_W) * ∫ x in Ω, J x ∂μ

/-- Defining formula for `junctionCountIntegral`. -/
theorem junctionCountIntegral_def (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
    (A_W : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (J : EuclideanSpace ℝ (Fin 2) → ℝ) :
    junctionCountIntegral μ A_W Ω J = (1 / A_W) * ∫ x in Ω, J x ∂μ := rfl

/-! ### Energies, Stress-Energy Tensor, Traveling Wave, and Discrete Scheme -/

section FrobeniusEnergy

open scoped Matrix.Norms.Frobenius

/-- Vectorial Modica–Mortola energy $E_\varepsilon(u) = \int_\Omega \left(\frac{\varepsilon}{2}
\|\nabla u\|_F^2 + \frac{1}{\varepsilon} W(u)\right) d\mu$. -/
noncomputable def modicaMortolaEnergy {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) (eps : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (gradU : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ) : ℝ :=
  ∫ x in Ω, ((eps / 2) * ‖gradU x‖ ^ 2 + (1 / eps) * W (u x)) ∂μ

/-- Defining formula for `modicaMortolaEnergy`. -/
theorem modicaMortolaEnergy_def {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) (eps : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (gradU : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ) :
    modicaMortolaEnergy μ eps Ω W u gradU =
      ∫ x in Ω, ((eps / 2) * ‖gradU x‖ ^ 2 + (1 / eps) * W (u x)) ∂μ := rfl

end FrobeniusEnergy

/-- Stress-energy tensor $T_{ij}(u^0) = \langle \partial_{y_i} u^0, \partial_{y_j} u^0 \rangle -
\delta_{ij}\left(\frac{1}{2} |\nabla u^0|^2 + W(u^0)\right)$ in stretched coordinates. -/
noncomputable def stressEnergyTensor {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : ℝ :=
  inner ℝ (du0 i y) (du0 j y) -
    (if i = j then (1 / 2) * (∑ k : Fin 2, ‖du0 k y‖ ^ 2) + W (u0 y) else 0)

/-- Defining formula for `stressEnergyTensor`. -/
theorem stressEnergyTensor_def {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (du0 : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    stressEnergyTensor W u0 du0 y i j =
      inner ℝ (du0 i y) (du0 j y) -
        (if i = j then (1 / 2) * (∑ k : Fin 2, ‖du0 k y‖ ^ 2) + W (u0 y) else 0) := rfl

/-- Abstract De Giorgi minimizing-movement objective $E(x) + \frac{1}{2 \delta t} d^2(x, x_n)$. -/
noncomputable def minimizingMovementStep {X : Type*} (E : X → ℝ) (distSq : X → X → ℝ) (dt : ℝ)
    (x_n x : X) : ℝ :=
  E x + (1 / (2 * dt)) * distSq x x_n

/-- Defining formula for `minimizingMovementStep`. -/
theorem minimizingMovementStep_def {X : Type*} (E : X → ℝ) (distSq : X → X → ℝ) (dt : ℝ)
    (x_n x : X) :
    minimizingMovementStep E distSq dt x_n x = E x + (1 / (2 * dt)) * distSq x x_n := rfl

/-- Phase-field proxy $\int_\Omega \frac{J_{u_n}(x)}{A_W} \|(G_n^\top G_n + I_2)^{-1} G_n^\top
(u(x) - u_n(x))\|^2 \, d\mu(x)$ for the squared triple-junction displacement $|p - p_n|^2$. -/
noncomputable def tripleJunctionPenalty {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) (A_W : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u_n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (gradU_n : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in Ω,
    (jacobianDet (gradU_n x) / A_W) *
      ∑ j : Fin 2,
        ((((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
            (gradU_n x)ᵀ).mulVec (fun i : Fin d ↦ u x i - u_n x i)) j) ^ 2 ∂μ

/-- Defining formula for `tripleJunctionPenalty`. -/
theorem tripleJunctionPenalty_def {d : ℕ}
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))) (A_W : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u_n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d))
    (gradU_n : EuclideanSpace ℝ (Fin 2) → Matrix (Fin d) (Fin 2) ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d)) :
    tripleJunctionPenalty μ A_W Ω u_n gradU_n u =
      ∫ x in Ω,
        (jacobianDet (gradU_n x) / A_W) *
          ∑ j : Fin 2,
            ((((gramMatrix (gradU_n x) + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
                (gradU_n x)ᵀ).mulVec (fun i : Fin d ↦ u x i - u_n x i)) j) ^ 2 ∂μ := rfl

/-- Exact traveling-wave ("grim-reaper" with triple junction drag) profile
$y(x) = -\frac{x_0}{\ln(\sin\theta)} \arccos\big(\exp(\frac{x}{x_0}\ln(\sin\theta))\big)$. -/
noncomputable def grimReaperProfile (x0 theta x : ℝ) : ℝ :=
  -(x0 / Real.log (Real.sin theta)) *
    Real.arccos (Real.exp ((x / x0) * Real.log (Real.sin theta)))

/-- Defining formula for `grimReaperProfile`. -/
theorem grimReaperProfile_def (x0 theta x : ℝ) :
    grimReaperProfile x0 theta x =
      -(x0 / Real.log (Real.sin theta)) *
        Real.arccos (Real.exp ((x / x0) * Real.log (Real.sin theta))) := rfl

/-- Exact traveling-wave translation speed $V = -\frac{1}{x_0} \ln(\sin\theta)$. -/
noncomputable def grimReaperVelocity (x0 theta : ℝ) : ℝ :=
  -(1 / x0) * Real.log (Real.sin theta)

/-- Defining formula for `grimReaperVelocity`. -/
theorem grimReaperVelocity_def (x0 theta : ℝ) :
    grimReaperVelocity x0 theta = -(1 / x0) * Real.log (Real.sin theta) := rfl

section FrobeniusDiscrete

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm $\sum_{i,j} A_{ij}^2$ in terms of the scoped Frobenius matrix norm. -/
theorem frobenius_norm_sq_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Discrete Modica–Mortola Lyapunov energy $E_{\delta x, \varepsilon}(u) =
\sum_i \left(\frac{\varepsilon}{2} \|\nabla_h u_i\|_F^2 + \frac{1}{\varepsilon} W(u_i)\right)$
on a finite grid $\iota$. -/
noncomputable def discreteModicaMortola {ι : Type*} [Fintype ι] {d : ℕ} (eps : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → Matrix (Fin d) (Fin 2) ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι, ((eps / 2) * ‖grad_h u i‖ ^ 2 + (1 / eps) * W (u i))

/-- Defining formula for `discreteModicaMortola`. -/
theorem discreteModicaMortola_def {ι : Type*} [Fintype ι] {d : ℕ} (eps : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (grad_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → Matrix (Fin d) (Fin 2) ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) :
    discreteModicaMortola eps W grad_h u =
      ∑ i : ι, ((eps / 2) * ‖grad_h u i‖ ^ 2 + (1 / eps) * W (u i)) := rfl

end FrobeniusDiscrete

/-- Proximal quadratic majorant $G_n(u)$ minimized at each explicit Euler time step of the
discrete phase-field scheme. -/
noncomputable def discreteProximalMajorant {ι : Type*} [Fintype ι] {d : ℕ}
    (A_W eps m_TJ dt : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (grad_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → Matrix (Fin d) (Fin 2) ℝ)
    (lap_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (u_n u : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  discreteModicaMortola eps W grad_h u_n +
    (∑ i : ι,
      (-eps * inner ℝ (lap_h u_n i) (u i - u_n i) +
        (1 / eps) * inner ℝ (gradW (u_n i)) (u i - u_n i))) +
    (∑ i : ι,
      (eps / (2 * dt)) *
        ∑ a : Fin d, ∑ b : Fin d,
          (u i - u_n i) a * invMobilityMatrix A_W eps m_TJ (grad_h u_n i) a b *
            (u i - u_n i) b)

/-- Defining formula for `discreteProximalMajorant`. -/
theorem discreteProximalMajorant_def {ι : Type*} [Fintype ι] {d : ℕ}
    (A_W eps m_TJ dt : ℝ)
    (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (grad_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → Matrix (Fin d) (Fin 2) ℝ)
    (lap_h : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (u_n u : ι → EuclideanSpace ℝ (Fin d)) :
    discreteProximalMajorant A_W eps m_TJ dt W gradW grad_h lap_h u_n u =
      discreteModicaMortola eps W grad_h u_n +
        (∑ i : ι,
          (-eps * inner ℝ (lap_h u_n i) (u i - u_n i) +
            (1 / eps) * inner ℝ (gradW (u_n i)) (u i - u_n i))) +
        (∑ i : ι,
          (eps / (2 * dt)) *
            ∑ a : Fin d, ∑ b : Fin d,
              (u i - u_n i) a * invMobilityMatrix A_W eps m_TJ (grad_h u_n i) a b *
                (u i - u_n i) b) := rfl

end Papers.arxiv_2608_00293
