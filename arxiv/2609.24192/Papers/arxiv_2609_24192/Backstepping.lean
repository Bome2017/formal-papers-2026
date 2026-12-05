module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstic, "Global Exponential Stabilization of a 3D Nonholonomic Vehicle in Spherical
   Coordinates", arXiv:2609.24192, https://arxiv.org/abs/2609.24192. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24192.Kinematics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Backstepping Transformation, Smooth Controls, and Barrier CLF Derivative

This module formalizes Section III of `arXiv:2609.24192`:
the backstepping error variables `(e₁, e₂)`, auxiliary smooth functions `(η, N, B, C, σ₁, σ₂)`,
continuous time-invariant feedback controls `(v, q, r̃, r)`, candidate barrier CLF `V(Θ)`,
exact closed-loop backstepped ODE identities, and the Lyapunov derivative decay bound
`V̇ ≤ -2 c V` together with quadratic bounds against `|Θ|_𝒟²`.

## Main declarations

- `eta`, `normN`, `coeffB`, `coeffC`, `errE₁`, `errE₂`: backstepping auxiliary quantities and
  errors.
- `sigma₁`, `sigma₂`, `sigma₁_def`, `sigma₂_def`, `sigma₁_zero`, `sigma₂_zero`: smooth
  trigonometric difference-quotient extensions defined via `Real.sinc`.
- `surgeCtrl`, `pitchCtrl`, `yawTildeCtrl`, `yawCtrl`, `lyapunovV`: feedback control laws and
  barrier control Lyapunov function `V(Θ) = ½ (ρ² + δ² + tan² ζ + e₁² + e₂²)`.
- `sin_gamma_decomp`, `cos_gamma_decomp`, `sin_theta_decomp`, `cos_theta_decomp`: exact
  backstepping trigonometric decompositions.
- `contDiff_sigma₁`, `contDiff_sigma₂`, `contDiffOn_lyapunovV`, `contDiffOn_surgeCtrl`,
  `contDiffOn_pitchCtrl`, `contDiffOn_yawTildeCtrl`, `contDiffOn_yawCtrl`,
  `contDiffOn_closedLoopSphericalField`, `closedLoopNormalizedField_eq_closedLoopSphericalField`:
  `C^∞` regularity of the backstepping functions, controls, CLF, and normalized closed-loop vector
  field on `domainOpenT`.
- `closedLoop_hasDerivWithinAt_coords`, `lyapunovV_hasDerivWithinAt`, `lyapunovV_deriv_le`,
  `lyapunovV_fderiv_normalized`, `lyapunovV_quadratic_bounds`: transformed closed-loop dynamics,
  exact `V̇` identity, decay rate `2 * c`, strict-CLF directional derivative bound, and quadratic
  comparison bounds in `|Θ|_𝒟`.

## Source correspondence

Corresponds to Section III of `CDC2026_Revised_pqr.tex` (`arXiv:2609.24192`):
- `\label{eq:e1_def}`–`\label{eq:eta_def}`: `errE₁`, `errE₂`, `eta`.
- `\label{eq:V_def}`: `lyapunovV`.
- `\label{eq:N_def}`–`\label{eq:yaw_ctrl}`: `normN`, `coeffB`, `coeffC`, `sigma₁`, `sigma₂`,
  `surgeCtrl`, `pitchCtrl`, `yawTildeCtrl`, `yawCtrl`.
- `\label{eq:sin_gamma_exp}`–`\label{eq:cos_psi_exp}`: `sin_gamma_decomp`–`cos_theta_decomp`.
- `\label{eq:backstepped_sys1}`–`\label{eq:Vdot_bound}`: `closedLoop_hasDerivWithinAt_coords`,
  `lyapunovV_hasDerivWithinAt`, `lyapunovV_deriv_le`, `lyapunovV_fderiv_normalized`,
  `lyapunovV_quadratic_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_2609_24192

/-! ## Auxiliary Functions, Backstepping Errors, and Smooth Controls -/

/-- Auxiliary function `η(δ, ζ) = (k₃ sin ζ + tan ζ) / √(1 + k₂² δ² cos² ζ)`. -/
noncomputable def eta (G : ControlGains) (δ ζ : ℝ) : ℝ :=
  (G.k₃ * Real.sin ζ + Real.tan ζ) / Real.sqrt (1 + G.k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2)

/-- Normalization factor `N(δ, ζ) = √(1 + k₂² δ² cos² ζ) ≥ 1`. -/
noncomputable def normN (G : ControlGains) (δ ζ : ℝ) : ℝ :=
  Real.sqrt (1 + G.k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2)

/-- Normalization factor `B(δ, ζ) = √(1 + η(δ, ζ)²) ≥ 1`. -/
noncomputable def coeffB (G : ControlGains) (δ ζ : ℝ) : ℝ :=
  Real.sqrt (1 + eta G δ ζ ^ 2)

/-- Auxiliary function `C(δ, ζ) = 1 + k₃ cos ζ + tan² ζ + k₂² δ² (2 + k₃ cos ζ - cos² ζ)`. -/
noncomputable def coeffC (G : ControlGains) (δ ζ : ℝ) : ℝ :=
  1 + G.k₃ * Real.cos ζ + Real.tan ζ ^ 2 +
    G.k₂ ^ 2 * δ ^ 2 * (2 + G.k₃ * Real.cos ζ - Real.cos ζ ^ 2)

/-- Azimuth/LOS backstepping error `e₁ = γ + arctan(k₂ δ cos ζ)`. -/
noncomputable def errE₁ (G : ControlGains) (Θ : SphericalState) : ℝ :=
  gamma Θ + Real.arctan (G.k₂ * delta Θ * Real.cos (zeta Θ))

/-- Pitch backstepping error `e₂ = θ + arctan(η(δ, ζ))`. -/
noncomputable def errE₂ (G : ControlGains) (Θ : SphericalState) : ℝ :=
  theta Θ + Real.arctan (eta G (delta Θ) (zeta Θ))

/-- Smooth trigonometric difference quotient `σ₁(a, b) = (sin(a - b) + sin b) / a`, extended
smoothly to `ℝ × ℝ` via `Real.sinc (a / 2) * Real.cos (b - a / 2)`. -/
noncomputable def sigma₁ (a b : ℝ) : ℝ :=
  Real.sinc (a / 2) * Real.cos (b - a / 2)

/-- Smooth partial derivative `σ₂(a, b) = (cos b - cos(a - b)) / a`, extended smoothly to
`ℝ × ℝ` via `-Real.sinc (a / 2) * Real.sin (b - a / 2)`. -/
noncomputable def sigma₂ (a b : ℝ) : ℝ :=
  -Real.sinc (a / 2) * Real.sin (b - a / 2)

/-- Candidate barrier control Lyapunov function
`V(Θ) = ½ (ρ² + δ² + tan² ζ + e₁² + e₂²)`. -/
noncomputable def lyapunovV (G : ControlGains) (Θ : SphericalState) : ℝ :=
  (1 / 2 : ℝ) * (rho Θ ^ 2 + delta Θ ^ 2 + Real.tan (zeta Θ) ^ 2 +
    errE₁ G Θ ^ 2 + errE₂ G Θ ^ 2)

/-- Forward surge velocity feedback control `v(Θ) = k₁ ρ N B`. -/
noncomputable def surgeCtrl (G : ControlGains) (Θ : SphericalState) : ℝ :=
  G.k₁ * rho Θ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ)

/-- Pitch rate feedback control `q(Θ)`. -/
noncomputable def pitchCtrl (G : ControlGains) (Θ : SphericalState) : ℝ :=
  let δ := delta Θ
  let γ := gamma Θ
  let ζ := zeta Θ
  let θ := theta Θ
  let ρ := rho Θ
  let N := normN G δ ζ
  let B := coeffB G δ ζ
  let C := coeffC G δ ζ
  let e₂ := errE₂ G Θ;
  -G.k₅ * e₂ + G.k₁ * G.k₂ * δ ^ 2 * sigma₂ e₂ θ * B +
    (G.k₁ / (N ^ 2 * B)) *
      (G.k₂ ^ 2 * δ * Real.cos θ * Real.cos ζ * Real.sin γ * (G.k₃ * Real.sin ζ + Real.tan ζ) -
        (Real.cos θ * Real.sin ζ * Real.cos γ + Real.sin θ * Real.cos ζ) * C) -
    G.k₁ * ρ ^ 2 * B * (Real.sin ζ * sigma₁ e₂ θ * N - Real.cos ζ * sigma₂ e₂ θ) -
    (G.k₁ * Real.tan ζ * B / Real.cos ζ ^ 2) *
      (Real.sin ζ * sigma₂ e₂ θ + Real.cos ζ * sigma₁ e₂ θ * N)

/-- Desingularized yaw rate feedback control `r̃(Θ)`. -/
noncomputable def yawTildeCtrl (G : ControlGains) (Θ : SphericalState) : ℝ :=
  let δ := delta Θ
  let γ := gamma Θ
  let ζ := zeta Θ
  let θ := theta Θ
  let ρ := rho Θ
  let N := normN G δ ζ
  let B := coeffB G δ ζ
  let e₁ := errE₁ G Θ
  let e₂ := errE₂ G Θ;
  G.k₄ * e₁ + (G.k₁ * N * B / Real.cos ζ) * Real.cos θ * Real.sin γ +
    (G.k₁ * G.k₂ * B / N) * (Real.cos θ * Real.sin γ -
      δ * (Real.cos θ * Real.sin ζ ^ 2 * Real.cos γ + Real.sin θ * Real.sin (2 * ζ) / 2)) -
    G.k₁ * ρ ^ 2 * Real.cos ζ * N *
      (sigma₂ e₁ γ + e₂ * sigma₂ e₁ γ * sigma₂ e₂ θ * B) +
    (G.k₁ * δ * sigma₁ e₁ γ * N / Real.cos ζ) * (1 + e₂ * sigma₂ e₂ θ * B) +
    (G.k₁ * Real.tan ζ * N / Real.cos ζ ^ 2) * Real.sin ζ *
      (sigma₂ e₁ γ + e₂ * sigma₂ e₁ γ * sigma₂ e₂ θ * B)

/-- Actual yaw rate feedback control `r(Θ) = r̃(Θ) cos θ`. -/
noncomputable def yawCtrl (G : ControlGains) (Θ : SphericalState) : ℝ :=
  yawRate (yawTildeCtrl G Θ) (theta Θ)

/-- Exponential decay rate `c = min {k₁, k₁ k₂, k₁ k₃, k₄, k₅} > 0`. -/
noncomputable def decayRateC (G : ControlGains) : ℝ :=
  min G.k₁ (min (G.k₁ * G.k₂) (min (G.k₁ * G.k₃) (min G.k₄ G.k₅)))

/-- Closed-loop spherical vector field on `domainD` (and away from `ρ = 0`). -/
noncomputable def closedLoopSphericalField (G : ControlGains) (Θ : SphericalState) :
    SphericalState :=
  sphericalField (surgeCtrl G Θ) (pitchCtrl G Θ) (yawTildeCtrl G Θ) Θ

/-- Normalized closed-loop spherical vector field using `v / ρ = k₁ N B`, extending `C^∞` across
`ρ = 0` on `domainOpenT`. -/
noncomputable def closedLoopNormalizedField (G : ControlGains) (Θ : SphericalState) :
    SphericalState :=
  sphericalNormalizedField (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ))
    (pitchCtrl G Θ) (yawTildeCtrl G Θ) Θ

/-- Closed-loop Cartesian vector field obtained by pulling back `(v, q, r̃)` via
`sphericalOfCartesian` on the slit-plane domain `(-x, -y) ∈ Complex.slitPlane`. -/
noncomputable def closedLoopCartesianField (G : ControlGains) (X : CartesianState) :
    CartesianState :=
  let Θ := sphericalOfCartesian X
  cartesianField (surgeCtrl G Θ) (pitchCtrl G Θ) (yawTildeCtrl G Θ) X

theorem eta_def (G : ControlGains) (δ ζ : ℝ) :
    eta G δ ζ = (G.k₃ * Real.sin ζ + Real.tan ζ) /
      Real.sqrt (1 + G.k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2) := rfl

theorem normN_def (G : ControlGains) (δ ζ : ℝ) :
    normN G δ ζ = Real.sqrt (1 + G.k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2) := rfl

theorem coeffB_def (G : ControlGains) (δ ζ : ℝ) :
    coeffB G δ ζ = Real.sqrt (1 + eta G δ ζ ^ 2) := rfl

theorem coeffC_def (G : ControlGains) (δ ζ : ℝ) :
    coeffC G δ ζ = 1 + G.k₃ * Real.cos ζ + Real.tan ζ ^ 2 +
      G.k₂ ^ 2 * δ ^ 2 * (2 + G.k₃ * Real.cos ζ - Real.cos ζ ^ 2) := rfl

theorem errE₁_def (G : ControlGains) (Θ : SphericalState) :
    errE₁ G Θ = gamma Θ + Real.arctan (G.k₂ * delta Θ * Real.cos (zeta Θ)) := rfl

theorem errE₂_def (G : ControlGains) (Θ : SphericalState) :
    errE₂ G Θ = theta Θ + Real.arctan (eta G (delta Θ) (zeta Θ)) := rfl

theorem sigma₁_def (a b : ℝ) :
    sigma₁ a b = Real.sinc (a / 2) * Real.cos (b - a / 2) := rfl

theorem sigma₂_def (a b : ℝ) :
    sigma₂ a b = -Real.sinc (a / 2) * Real.sin (b - a / 2) := rfl

theorem lyapunovV_def (G : ControlGains) (Θ : SphericalState) :
    lyapunovV G Θ = (1 / 2 : ℝ) * (rho Θ ^ 2 + delta Θ ^ 2 + Real.tan (zeta Θ) ^ 2 +
      errE₁ G Θ ^ 2 + errE₂ G Θ ^ 2) := rfl

theorem surgeCtrl_def (G : ControlGains) (Θ : SphericalState) :
    surgeCtrl G Θ = G.k₁ * rho Θ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) :=
  rfl

theorem pitchCtrl_def (G : ControlGains) (Θ : SphericalState) :
    pitchCtrl G Θ =
      -G.k₅ * errE₂ G Θ + G.k₁ * G.k₂ * delta Θ ^ 2 * sigma₂ (errE₂ G Θ) (theta Θ) *
          coeffB G (delta Θ) (zeta Θ) +
        (G.k₁ / (normN G (delta Θ) (zeta Θ) ^ 2 * coeffB G (delta Θ) (zeta Θ))) *
          (G.k₂ ^ 2 * delta Θ * Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.sin (gamma Θ) *
              (G.k₃ * Real.sin (zeta Θ) + Real.tan (zeta Θ)) -
            (Real.cos (theta Θ) * Real.sin (zeta Θ) * Real.cos (gamma Θ) +
              Real.sin (theta Θ) * Real.cos (zeta Θ)) * coeffC G (delta Θ) (zeta Θ)) -
        G.k₁ * rho Θ ^ 2 * coeffB G (delta Θ) (zeta Θ) *
          (Real.sin (zeta Θ) * sigma₁ (errE₂ G Θ) (theta Θ) * normN G (delta Θ) (zeta Θ) -
            Real.cos (zeta Θ) * sigma₂ (errE₂ G Θ) (theta Θ)) -
        (G.k₁ * Real.tan (zeta Θ) * coeffB G (delta Θ) (zeta Θ) / Real.cos (zeta Θ) ^ 2) *
          (Real.sin (zeta Θ) * sigma₂ (errE₂ G Θ) (theta Θ) +
            Real.cos (zeta Θ) * sigma₁ (errE₂ G Θ) (theta Θ) * normN G (delta Θ) (zeta Θ)) := rfl

theorem yawTildeCtrl_def (G : ControlGains) (Θ : SphericalState) :
    yawTildeCtrl G Θ =
      G.k₄ * errE₁ G Θ +
        (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) / Real.cos (zeta Θ)) *
          Real.cos (theta Θ) * Real.sin (gamma Θ) +
        (G.k₁ * G.k₂ * coeffB G (delta Θ) (zeta Θ) / normN G (delta Θ) (zeta Θ)) *
          (Real.cos (theta Θ) * Real.sin (gamma Θ) - delta Θ *
            (Real.cos (theta Θ) * Real.sin (zeta Θ) ^ 2 * Real.cos (gamma Θ) +
              Real.sin (theta Θ) * Real.sin (2 * zeta Θ) / 2)) -
        G.k₁ * rho Θ ^ 2 * Real.cos (zeta Θ) * normN G (delta Θ) (zeta Θ) *
          (sigma₂ (errE₁ G Θ) (gamma Θ) +
            errE₂ G Θ * sigma₂ (errE₁ G Θ) (gamma Θ) * sigma₂ (errE₂ G Θ) (theta Θ) *
              coeffB G (delta Θ) (zeta Θ)) +
        (G.k₁ * delta Θ * sigma₁ (errE₁ G Θ) (gamma Θ) * normN G (delta Θ) (zeta Θ) /
            Real.cos (zeta Θ)) *
          (1 + errE₂ G Θ * sigma₂ (errE₂ G Θ) (theta Θ) * coeffB G (delta Θ) (zeta Θ)) +
        (G.k₁ * Real.tan (zeta Θ) * normN G (delta Θ) (zeta Θ) / Real.cos (zeta Θ) ^ 2) *
          Real.sin (zeta Θ) * (sigma₂ (errE₁ G Θ) (gamma Θ) +
            errE₂ G Θ * sigma₂ (errE₁ G Θ) (gamma Θ) * sigma₂ (errE₂ G Θ) (theta Θ) *
              coeffB G (delta Θ) (zeta Θ)) := rfl

theorem yawCtrl_def (G : ControlGains) (Θ : SphericalState) :
    yawCtrl G Θ = yawRate (yawTildeCtrl G Θ) (theta Θ) := rfl

theorem decayRateC_def (G : ControlGains) :
    decayRateC G = min G.k₁ (min (G.k₁ * G.k₂) (min (G.k₁ * G.k₃) (min G.k₄ G.k₅))) := rfl

theorem closedLoopSphericalField_def (G : ControlGains) (Θ : SphericalState) :
    closedLoopSphericalField G Θ =
      sphericalField (surgeCtrl G Θ) (pitchCtrl G Θ) (yawTildeCtrl G Θ) Θ := rfl

theorem closedLoopNormalizedField_def (G : ControlGains) (Θ : SphericalState) :
    closedLoopNormalizedField G Θ =
      sphericalNormalizedField (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ))
        (pitchCtrl G Θ) (yawTildeCtrl G Θ) Θ := rfl

theorem closedLoopCartesianField_def (G : ControlGains) (X : CartesianState) :
    closedLoopCartesianField G X =
      cartesianField (surgeCtrl G (sphericalOfCartesian X))
        (pitchCtrl G (sphericalOfCartesian X))
        (yawTildeCtrl G (sphericalOfCartesian X)) X := rfl

/-- Along a Cartesian curve solving `Ẋ = closedLoopCartesianField G X` whose planar projection
lies in the slit plane `(-x, -y) ∈ Complex.slitPlane`, the lifted spherical curve
`sphericalOfCartesian ∘ X` solves `Θ̇ = closedLoopSphericalField G Θ`. -/
theorem hasDerivAt_sphericalOfCartesian_closedLoop (G : ControlGains) {X : ℝ → CartesianState}
    {t : ℝ} (hxy : 0 < xCoord (X t) ^ 2 + yCoord (X t) ^ 2)
    (hslit : (-xCoord (X t) : ℂ) + (-yCoord (X t) : ℂ) * Complex.I ∈ Complex.slitPlane)
    (hd : HasDerivAt X (closedLoopCartesianField G (X t)) t) :
    HasDerivAt (fun r ↦ sphericalOfCartesian (X r))
      (closedLoopSphericalField G (sphericalOfCartesian (X t))) t :=
  hasDerivAt_sphericalOfCartesian hxy hslit hd

/-! ## Elementary Positivity, Bounds, and Trigonometric Identities -/

theorem normN_ge_one (G : ControlGains) (δ ζ : ℝ) : 1 ≤ normN G δ ζ := by
  unfold normN
  have hnn : 0 ≤ G.k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2 := by positivity
  exact Real.one_le_sqrt.mpr (by linarith)

theorem normN_pos (G : ControlGains) (δ ζ : ℝ) : 0 < normN G δ ζ :=
  lt_of_lt_of_le zero_lt_one (normN_ge_one G δ ζ)

theorem normN_sq (G : ControlGains) (δ ζ : ℝ) :
    normN G δ ζ ^ 2 = 1 + G.k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2 := by
  unfold normN
  exact Real.sq_sqrt (by positivity)

theorem eta_eq_div_normN (G : ControlGains) (δ ζ : ℝ) :
    eta G δ ζ = (G.k₃ * Real.sin ζ + Real.tan ζ) / normN G δ ζ := rfl

theorem coeffB_ge_one (G : ControlGains) (δ ζ : ℝ) : 1 ≤ coeffB G δ ζ := by
  unfold coeffB
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (eta G δ ζ)])

theorem coeffB_pos (G : ControlGains) (δ ζ : ℝ) : 0 < coeffB G δ ζ :=
  lt_of_lt_of_le zero_lt_one (coeffB_ge_one G δ ζ)

theorem coeffB_sq (G : ControlGains) (δ ζ : ℝ) :
    coeffB G δ ζ ^ 2 = 1 + eta G δ ζ ^ 2 := by
  unfold coeffB
  exact Real.sq_sqrt (by positivity)

theorem coeffC_gt_one (G : ControlGains) {δ ζ : ℝ} (hζ : 0 < Real.cos ζ) :
    1 < coeffC G δ ζ := by
  have hk₃cos : 0 < G.k₃ * Real.cos ζ := mul_pos G.hk₃ hζ
  have hcos_le : Real.cos ζ ^ 2 ≤ 1 := by
    have := Real.cos_le_one ζ
    nlinarith [hζ]
  have h2 : 0 ≤ 2 + G.k₃ * Real.cos ζ - Real.cos ζ ^ 2 := by linarith
  have hprod : 0 ≤ G.k₂ ^ 2 * δ ^ 2 * (2 + G.k₃ * Real.cos ζ - Real.cos ζ ^ 2) := by
    positivity
  unfold coeffC
  linarith [sq_nonneg (Real.tan ζ)]

theorem decayRateC_pos (G : ControlGains) : 0 < decayRateC G := by
  unfold decayRateC
  have := G.hk₁
  have := G.hk₂
  have := G.hk₃
  have := G.hk₄
  have := G.hk₅
  positivity

@[simp] theorem sigma₁_zero (b : ℝ) : sigma₁ 0 b = Real.cos b := by
  simp [sigma₁]

@[simp] theorem sigma₂_zero (b : ℝ) : sigma₂ 0 b = -Real.sin b := by
  simp [sigma₂]

theorem sigma₁_of_ne_zero {a b : ℝ} (ha : a ≠ 0) :
    sigma₁ a b = (Real.sin (a - b) + Real.sin b) / a := by
  have ha2 : a / 2 ≠ 0 := div_ne_zero ha (by norm_num)
  rw [sigma₁, Real.sinc_of_ne_zero ha2]
  have hsin : Real.sin (a - b) + Real.sin b = 2 * Real.sin (a / 2) * Real.cos (b - a / 2) := by
    have hs : Real.sin ((a / 2) - (b - a / 2)) + Real.sin ((a / 2) + (b - a / 2)) =
        2 * Real.sin (a / 2) * Real.cos (b - a / 2) := by
      rw [Real.sin_sub, Real.sin_add]
      ring
    have ha1 : (a / 2) - (b - a / 2) = a - b := by ring
    have ha2' : (a / 2) + (b - a / 2) = b := by ring
    rwa [ha1, ha2'] at hs
  rw [hsin]
  field_simp [ha, ha2]

theorem sigma₂_of_ne_zero {a b : ℝ} (ha : a ≠ 0) :
    sigma₂ a b = (Real.cos b - Real.cos (a - b)) / a := by
  have ha2 : a / 2 ≠ 0 := div_ne_zero ha (by norm_num)
  rw [sigma₂, Real.sinc_of_ne_zero ha2]
  have hcos : Real.cos b - Real.cos (a - b) = -2 * Real.sin (a / 2) * Real.sin (b - a / 2) := by
    have hc := Real.cos_add (a / 2) (b - a / 2)
    have hs := Real.cos_sub (a / 2) (b - a / 2)
    have ha1 : a / 2 + (b - a / 2) = b := by ring
    have ha2' : a / 2 - (b - a / 2) = a - b := by ring
    rw [ha1] at hc
    rw [ha2'] at hs
    linarith
  rw [hcos]
  field_simp [ha, ha2]

theorem mul_sigma₁ (a b : ℝ) :
    a * sigma₁ a b = Real.sin (a - b) + Real.sin b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [sigma₁]
  · rw [sigma₁_of_ne_zero ha, mul_div_cancel₀ _ ha]

theorem mul_sigma₂ (a b : ℝ) :
    a * sigma₂ a b = Real.cos b - Real.cos (a - b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [sigma₂]
  · rw [sigma₂_of_ne_zero ha, mul_div_cancel₀ _ ha]

/-- Backstepping trigonometric decomposition for `sin γ` in terms of `e₁` and `σ₁`. -/
theorem sin_gamma_decomp (G : ControlGains) (Θ : SphericalState) :
    Real.sin (gamma Θ) =
      -(G.k₂ * delta Θ * Real.cos (zeta Θ)) / normN G (delta Θ) (zeta Θ) +
        errE₁ G Θ * sigma₁ (errE₁ G Θ) (gamma Θ) := by
  have heq : errE₁ G Θ - gamma Θ = Real.arctan (G.k₂ * delta Θ * Real.cos (zeta Θ)) := by
    unfold errE₁; ring
  rw [mul_sigma₁, heq, Real.sin_arctan]
  have hsq : Real.sqrt (1 + (G.k₂ * delta Θ * Real.cos (zeta Θ)) ^ 2) =
      normN G (delta Θ) (zeta Θ) := by
    unfold normN; congr 1; ring
  rw [hsq]
  ring

/-- Backstepping trigonometric decomposition for `cos γ` in terms of `e₁` and `σ₂`. -/
theorem cos_gamma_decomp (G : ControlGains) (Θ : SphericalState) :
    Real.cos (gamma Θ) =
      1 / normN G (delta Θ) (zeta Θ) +
        errE₁ G Θ * sigma₂ (errE₁ G Θ) (gamma Θ) := by
  have heq : errE₁ G Θ - gamma Θ = Real.arctan (G.k₂ * delta Θ * Real.cos (zeta Θ)) := by
    unfold errE₁; ring
  rw [mul_sigma₂, heq, Real.cos_arctan]
  have hsq : Real.sqrt (1 + (G.k₂ * delta Θ * Real.cos (zeta Θ)) ^ 2) =
      normN G (delta Θ) (zeta Θ) := by
    unfold normN; congr 1; ring
  rw [hsq]
  ring

/-- Backstepping trigonometric decomposition for `sin θ` in terms of `e₂` and `σ₁`. -/
theorem sin_theta_decomp (G : ControlGains) (Θ : SphericalState) :
    Real.sin (theta Θ) =
      -(eta G (delta Θ) (zeta Θ)) / coeffB G (delta Θ) (zeta Θ) +
        errE₂ G Θ * sigma₁ (errE₂ G Θ) (theta Θ) := by
  have heq : errE₂ G Θ - theta Θ = Real.arctan (eta G (delta Θ) (zeta Θ)) := by
    unfold errE₂; ring
  rw [mul_sigma₁, heq, Real.sin_arctan]
  unfold coeffB
  ring

/-- Backstepping trigonometric decomposition for `cos θ` in terms of `e₂` and `σ₂`. -/
theorem cos_theta_decomp (G : ControlGains) (Θ : SphericalState) :
    Real.cos (theta Θ) =
      1 / coeffB G (delta Θ) (zeta Θ) +
        errE₂ G Θ * sigma₂ (errE₂ G Θ) (theta Θ) := by
  have heq : errE₂ G Θ - theta Θ = Real.arctan (eta G (delta Θ) (zeta Θ)) := by
    unfold errE₂; ring
  rw [mul_sigma₂, heq, Real.cos_arctan]
  unfold coeffB
  ring

theorem closedLoopSphericalField_eq_closedLoopNormalizedField (G : ControlGains)
    {Θ : SphericalState} (hρ : rho Θ ≠ 0) :
    closedLoopSphericalField G Θ = closedLoopNormalizedField G Θ := by
  unfold closedLoopSphericalField closedLoopNormalizedField
  rw [sphericalField_eq_sphericalNormalizedField hρ]
  have hdiv : surgeCtrl G Θ / rho Θ =
      G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) := by
    unfold surgeCtrl
    field_simp [hρ]
  rw [hdiv]

theorem closedLoopNormalizedField_eq_closedLoopSphericalField (G : ControlGains)
    {Θ : SphericalState} (hρ : rho Θ ≠ 0) :
    closedLoopNormalizedField G Θ = closedLoopSphericalField G Θ :=
  (closedLoopSphericalField_eq_closedLoopNormalizedField G hρ).symm

/-! ## Infinite Differentiability ($C^\infty$) on `domainOpenT` -/

private lemma contDiff_sinc {n : WithTop ℕ∞} : ContDiff ℝ n Real.sinc := by
  rw [Real.sinc_eq_dslope]
  exact ((Real.analyticOnNhd_sin (s := univ)).dslope 0).contDiff

theorem contDiff_sigma₁ {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ sigma₁ p.1 p.2) := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.sinc (p.1 / 2) * Real.cos (p.2 - p.1 / 2))
  have hsinc : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.sinc (p.1 / 2)) :=
    contDiff_sinc.comp (contDiff_fst.div_const 2)
  have hcos : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.cos (p.2 - p.1 / 2)) :=
    Real.contDiff_cos.comp (contDiff_snd.sub (contDiff_fst.div_const 2))
  exact hsinc.mul hcos

theorem contDiff_sigma₂ {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ sigma₂ p.1 p.2) := by
  change ContDiff ℝ n (fun p : ℝ × ℝ ↦ -Real.sinc (p.1 / 2) * Real.sin (p.2 - p.1 / 2))
  have hsinc : ContDiff ℝ n (fun p : ℝ × ℝ ↦ -Real.sinc (p.1 / 2)) :=
    (contDiff_sinc.comp (contDiff_fst.div_const 2)).neg
  have hsin : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.sin (p.2 - p.1 / 2)) :=
    Real.contDiff_sin.comp (contDiff_snd.sub (contDiff_fst.div_const 2))
  exact hsinc.mul hsin

theorem contDiffOn_tan_zeta (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ Real.tan (zeta Θ)) domainOpenT := by
  have htan : ContDiffOn ℝ n (fun Θ : SphericalState ↦
      Real.sin (zeta Θ) / Real.cos (zeta Θ)) domainOpenT := by
    refine (Real.contDiff_sin.contDiffOn.comp (contDiff_zeta (n := n)).contDiffOn
      (mapsTo_univ _ _)).div
      (Real.contDiff_cos.contDiffOn.comp (contDiff_zeta (n := n)).contDiffOn
        (mapsTo_univ _ _)) ?_
    intro Θ hΘ
    exact (cos_zeta_pos_of_mem_domainOpenT hΘ).ne'
  refine htan.congr fun Θ _ ↦ Real.tan_eq_sin_div_cos (zeta Θ)

theorem contDiffOn_normN (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ normN G (delta Θ) (zeta Θ)) domainOpenT := by
  have hrad : ContDiffOn ℝ n
      (fun Θ : SphericalState ↦ 1 + G.k₂ ^ 2 * delta Θ ^ 2 * Real.cos (zeta Θ) ^ 2)
      domainOpenT := by
    fun_prop
  refine hrad.sqrt fun Θ _ ↦ ?_
  have hge : 1 ≤ 1 + G.k₂ ^ 2 * delta Θ ^ 2 * Real.cos (zeta Θ) ^ 2 := by
    linarith [mul_nonneg (mul_nonneg (sq_nonneg G.k₂) (sq_nonneg (delta Θ)))
      (sq_nonneg (Real.cos (zeta Θ)))]
  linarith

theorem contDiffOn_eta (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ eta G (delta Θ) (zeta Θ)) domainOpenT := by
  have hnum : ContDiffOn ℝ n
      (fun Θ : SphericalState ↦ G.k₃ * Real.sin (zeta Θ) + Real.tan (zeta Θ)) domainOpenT :=
    (contDiffOn_const.mul (Real.contDiff_sin.contDiffOn.comp
      (contDiff_zeta (n := n)).contDiffOn (mapsTo_univ _ _))).add (contDiffOn_tan_zeta n)
  exact hnum.div (contDiffOn_normN G) fun Θ _ ↦ (normN_pos G (delta Θ) (zeta Θ)).ne'

theorem contDiffOn_coeffB (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ coeffB G (delta Θ) (zeta Θ)) domainOpenT := by
  have hrad : ContDiffOn ℝ n
      (fun Θ : SphericalState ↦ 1 + eta G (delta Θ) (zeta Θ) ^ 2) domainOpenT :=
    contDiffOn_const.add ((contDiffOn_eta G).pow 2)
  refine hrad.sqrt fun Θ _ ↦ ?_
  linarith [sq_nonneg (eta G (delta Θ) (zeta Θ))]

theorem contDiffOn_coeffC (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ coeffC G (delta Θ) (zeta Θ)) domainOpenT := by
  have h1 : ContDiffOn ℝ n
      (fun Θ : SphericalState ↦ 1 + G.k₃ * Real.cos (zeta Θ) + Real.tan (zeta Θ) ^ 2)
      domainOpenT :=
    (contDiffOn_const.add (contDiffOn_const.mul (Real.contDiff_cos.contDiffOn.comp
      (contDiff_zeta (n := n)).contDiffOn (mapsTo_univ _ _)))).add
      ((contDiffOn_tan_zeta n).pow 2)
  have h2 : ContDiffOn ℝ n
      (fun Θ : SphericalState ↦ G.k₂ ^ 2 * delta Θ ^ 2 *
        (2 + G.k₃ * Real.cos (zeta Θ) - Real.cos (zeta Θ) ^ 2)) domainOpenT := by
    fun_prop
  exact h1.add h2

theorem contDiffOn_errE₁ (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (errE₁ G) domainOpenT := by
  have harg : ContDiffOn ℝ n (fun Θ : SphericalState ↦ G.k₂ * delta Θ * Real.cos (zeta Θ))
      domainOpenT := by fun_prop
  exact (contDiff_gamma (n := n)).contDiffOn.add
    ((Real.contDiff_arctan.of_le le_top).comp_contDiffOn harg)

theorem contDiffOn_errE₂ (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (errE₂ G) domainOpenT :=
  (contDiff_theta (n := n)).contDiffOn.add
    ((Real.contDiff_arctan.of_le le_top).comp_contDiffOn (contDiffOn_eta G))

theorem contDiffOn_lyapunovV (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (lyapunovV G) domainOpenT :=
  contDiffOn_const.mul
    ((((((contDiff_rho (n := n)).contDiffOn.pow 2).add
      ((contDiff_delta (n := n)).contDiffOn.pow 2)).add
      ((contDiffOn_tan_zeta n).pow 2)).add
      ((contDiffOn_errE₁ G).pow 2)).add
      ((contDiffOn_errE₂ G).pow 2))

theorem contDiffOn_surgeCtrl (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (surgeCtrl G) domainOpenT :=
  (((contDiffOn_const.mul (contDiff_rho (n := n)).contDiffOn).mul
    (contDiffOn_normN G)).mul (contDiffOn_coeffB G))

private theorem contDiffOn_sigma₁_errE₁ (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ sigma₁ (errE₁ G Θ) (gamma Θ)) domainOpenT :=
  contDiff_sigma₁.comp_contDiffOn ((contDiffOn_errE₁ G).prodMk
    (contDiff_gamma (n := n)).contDiffOn)

private theorem contDiffOn_sigma₂_errE₁ (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ sigma₂ (errE₁ G Θ) (gamma Θ)) domainOpenT :=
  contDiff_sigma₂.comp_contDiffOn ((contDiffOn_errE₁ G).prodMk
    (contDiff_gamma (n := n)).contDiffOn)

private theorem contDiffOn_sigma₁_errE₂ (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ sigma₁ (errE₂ G Θ) (theta Θ)) domainOpenT :=
  contDiff_sigma₁.comp_contDiffOn ((contDiffOn_errE₂ G).prodMk
    (contDiff_theta (n := n)).contDiffOn)

private theorem contDiffOn_sigma₂_errE₂ (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun Θ : SphericalState ↦ sigma₂ (errE₂ G Θ) (theta Θ)) domainOpenT :=
  contDiff_sigma₂.comp_contDiffOn ((contDiffOn_errE₂ G).prodMk
    (contDiff_theta (n := n)).contDiffOn)

theorem contDiffOn_pitchCtrl (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (pitchCtrl G) domainOpenT := by
  have hcos : ContDiffOn ℝ n (fun Θ ↦ Real.cos (zeta Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_zeta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsin : ContDiffOn ℝ n (fun Θ ↦ Real.sin (zeta Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_zeta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hcosθ : ContDiffOn ℝ n (fun Θ ↦ Real.cos (theta Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_theta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsinθ : ContDiffOn ℝ n (fun Θ ↦ Real.sin (theta Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_theta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsinγ : ContDiffOn ℝ n (fun Θ ↦ Real.sin (gamma Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_gamma (n := n)).contDiffOn (mapsTo_univ _ _)
  have hcosγ : ContDiffOn ℝ n (fun Θ ↦ Real.cos (gamma Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_gamma (n := n)).contDiffOn (mapsTo_univ _ _)
  have htan := contDiffOn_tan_zeta n
  have hN := contDiffOn_normN G (n := n)
  have hB := contDiffOn_coeffB G (n := n)
  have hs₁ := contDiffOn_sigma₁_errE₂ G (n := n)
  have hs₂ := contDiffOn_sigma₂_errE₂ G (n := n)
  have ht1 := ((contDiffOn_const (c := -G.k₅)).mul (contDiffOn_errE₂ G)).add
    ((((contDiffOn_const (c := G.k₁ * G.k₂)).mul
      ((contDiff_delta (n := n)).contDiffOn.pow 2)).mul hs₂).mul hB)
  have ht2_den := (contDiffOn_const (c := G.k₁)).div ((hN.pow 2).mul hB) fun Θ _ ↦
    mul_ne_zero (pow_ne_zero 2 (normN_pos G _ _).ne') (coeffB_pos G _ _).ne'
  have ht2_num :=
    ((((((contDiffOn_const (c := G.k₂ ^ 2)).mul (contDiff_delta (n := n)).contDiffOn).mul
      hcosθ).mul hcos).mul hsinγ).mul
      (((contDiffOn_const (c := G.k₃)).mul hsin).add htan)).sub
      ((((hcosθ.mul hsin).mul hcosγ).add (hsinθ.mul hcos)).mul (contDiffOn_coeffC G))
  have ht3 := (((contDiffOn_const (c := G.k₁)).mul
    ((contDiff_rho (n := n)).contDiffOn.pow 2)).mul hB).mul
    (((hsin.mul hs₁).mul hN).sub (hcos.mul hs₂))
  have ht4_pre := (((contDiffOn_const (c := G.k₁)).mul htan).mul hB).div (hcos.pow 2)
    fun Θ hΘ ↦ pow_ne_zero 2 (cos_zeta_pos_of_mem_domainOpenT hΘ).ne'
  have ht4 := ht4_pre.mul ((hsin.mul hs₂).add ((hcos.mul hs₁).mul hN))
  exact (((ht1.add (ht2_den.mul ht2_num)).sub ht3).sub ht4).congr fun Θ _ ↦
    (pitchCtrl_def G Θ).symm

theorem contDiffOn_yawTildeCtrl (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (yawTildeCtrl G) domainOpenT := by
  have hcos : ContDiffOn ℝ n (fun Θ ↦ Real.cos (zeta Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_zeta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsin : ContDiffOn ℝ n (fun Θ ↦ Real.sin (zeta Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_zeta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsin2 : ContDiffOn ℝ n (fun Θ ↦ Real.sin (2 * zeta Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp
      (contDiffOn_const.mul (contDiff_zeta (n := n)).contDiffOn) (mapsTo_univ _ _)
  have hcosθ : ContDiffOn ℝ n (fun Θ ↦ Real.cos (theta Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_theta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsinθ : ContDiffOn ℝ n (fun Θ ↦ Real.sin (theta Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_theta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsinγ : ContDiffOn ℝ n (fun Θ ↦ Real.sin (gamma Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_gamma (n := n)).contDiffOn (mapsTo_univ _ _)
  have hcosγ : ContDiffOn ℝ n (fun Θ ↦ Real.cos (gamma Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_gamma (n := n)).contDiffOn (mapsTo_univ _ _)
  have hN := contDiffOn_normN G (n := n)
  have hB := contDiffOn_coeffB G (n := n)
  have he₂ := contDiffOn_errE₂ G (n := n)
  have hs₂₁ := contDiffOn_sigma₂_errE₁ G (n := n)
  have hs₂₂ := contDiffOn_sigma₂_errE₂ G (n := n)
  have h12 := ((contDiffOn_const (c := G.k₄)).mul (contDiffOn_errE₁ G)).add
    ((((((contDiffOn_const (c := G.k₁)).mul hN).mul hB).div hcos fun Θ hΘ ↦
      (cos_zeta_pos_of_mem_domainOpenT hΘ).ne').mul hcosθ).mul hsinγ)
  have h3 := (((contDiffOn_const (c := G.k₁ * G.k₂)).mul hB).div hN
    fun Θ _ ↦ (normN_pos G _ _).ne').mul
    ((hcosθ.mul hsinγ).sub ((contDiff_delta (n := n)).contDiffOn.mul
      (((hcosθ.mul (hsin.pow 2)).mul hcosγ).add ((hsinθ.mul hsin2).div_const 2))))
  have hfac := hs₂₁.add (((he₂.mul hs₂₁).mul hs₂₂).mul hB)
  have h4 := ((((contDiffOn_const (c := G.k₁)).mul
    ((contDiff_rho (n := n)).contDiffOn.pow 2)).mul hcos).mul hN).mul hfac
  have h5 := (((((contDiffOn_const (c := G.k₁)).mul (contDiff_delta (n := n)).contDiffOn).mul
    (contDiffOn_sigma₁_errE₁ G)).mul hN).div hcos fun Θ hΘ ↦
      (cos_zeta_pos_of_mem_domainOpenT hΘ).ne').mul
    ((contDiffOn_const (c := (1 : ℝ))).add ((he₂.mul hs₂₂).mul hB))
  have h6 := (((((contDiffOn_const (c := G.k₁)).mul (contDiffOn_tan_zeta n)).mul hN).div
    (hcos.pow 2) fun Θ hΘ ↦ pow_ne_zero 2 (cos_zeta_pos_of_mem_domainOpenT hΘ).ne').mul
    hsin).mul hfac
  exact ((((h12.add h3).sub h4).add h5).add h6).congr fun Θ _ ↦ (yawTildeCtrl_def G Θ).symm

theorem contDiffOn_yawCtrl (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (yawCtrl G) domainOpenT :=
  (contDiffOn_yawTildeCtrl G).mul
    (Real.contDiff_cos.contDiffOn.comp (contDiff_theta (n := n)).contDiffOn (mapsTo_univ _ _))

theorem contDiffOn_closedLoopNormalizedField (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (closedLoopNormalizedField G) domainOpenT := by
  have huv : ContDiffOn ℝ n
      (fun Θ : SphericalState ↦ G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ))
      domainOpenT :=
    (contDiffOn_const.mul (contDiffOn_normN G)).mul (contDiffOn_coeffB G)
  have hcos : ContDiffOn ℝ n (fun Θ ↦ Real.cos (zeta Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_zeta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsin : ContDiffOn ℝ n (fun Θ ↦ Real.sin (zeta Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_zeta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hcosθ : ContDiffOn ℝ n (fun Θ ↦ Real.cos (theta Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_theta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsinθ : ContDiffOn ℝ n (fun Θ ↦ Real.sin (theta Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_theta (n := n)).contDiffOn (mapsTo_univ _ _)
  have hcosγ : ContDiffOn ℝ n (fun Θ ↦ Real.cos (gamma Θ)) domainOpenT :=
    Real.contDiff_cos.contDiffOn.comp (contDiff_gamma (n := n)).contDiffOn (mapsTo_univ _ _)
  have hsinγ : ContDiffOn ℝ n (fun Θ ↦ Real.sin (gamma Θ)) domainOpenT :=
    Real.contDiff_sin.contDiffOn.comp (contDiff_gamma (n := n)).contDiffOn (mapsTo_univ _ _)
  have hdδ := ((huv.mul hcosθ).div hcos fun Θ hΘ ↦
    (cos_zeta_pos_of_mem_domainOpenT hΘ).ne').mul hsinγ
  have hmk : ContDiffOn ℝ n (fun Θ : SphericalState ↦
      mkState
        (rho Θ * (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ)) *
          (Real.sin (theta Θ) * Real.sin (zeta Θ) -
            Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.cos (gamma Θ)))
        (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) *
          Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ))
        (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) *
          Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ) - yawTildeCtrl G Θ)
        (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) *
          (Real.cos (theta Θ) * Real.sin (zeta Θ) * Real.cos (gamma Θ) +
            Real.sin (theta Θ) * Real.cos (zeta Θ)))
        (pitchCtrl G Θ)) domainOpenT :=
    contDiffOn_mkState
      (((contDiff_rho (n := n)).contDiffOn.mul huv).mul
        ((hsinθ.mul hsin).sub ((hcosθ.mul hcos).mul hcosγ)))
      hdδ (hdδ.sub (contDiffOn_yawTildeCtrl G))
      (huv.mul (((hcosθ.mul hsin).mul hcosγ).add (hsinθ.mul hcos)))
      (contDiffOn_pitchCtrl G)
  exact hmk.congr fun Θ _ ↦ by rw [closedLoopNormalizedField_def, sphericalNormalizedField_def]

theorem contDiffOn_closedLoopSphericalField (G : ControlGains) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (closedLoopSphericalField G) domainD :=
  ((contDiffOn_closedLoopNormalizedField G).mono domainD_subset_domainOpenT).congr fun _ hΘ ↦
    closedLoopSphericalField_eq_closedLoopNormalizedField G (mem_domainD_iff.mp hΘ).1.ne'

/-! ## Transformed Closed-Loop Dynamics and Barrier CLF Derivative -/

section ClosedLoopAlgebra

private lemma eta_deriv_alg {k₁ k₂ k₃ δ γ ζ θ N B : ℝ}
    (hN : N ≠ 0) (hB : B ≠ 0) (hζ : Real.cos ζ ≠ 0)
    (hN2 : N ^ 2 = 1 + k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2)
    (hsc : Real.sin ζ ^ 2 + Real.cos ζ ^ 2 = 1) :
    let C := 1 + k₃ * Real.cos ζ + Real.tan ζ ^ 2 +
      k₂ ^ 2 * δ ^ 2 * (2 + k₃ * Real.cos ζ - Real.cos ζ ^ 2)
    let u_v := k₁ * N * B
    let dδ := u_v * Real.cos θ / Real.cos ζ * Real.sin γ
    let dζ := u_v * (Real.cos θ * Real.sin ζ * Real.cos γ + Real.sin θ * Real.cos ζ)
    (1 / B ^ 2) * ((-k₂ ^ 2 * δ * Real.cos ζ ^ 2 * (k₃ * Real.sin ζ + Real.tan ζ) / N ^ 3) * dδ +
      ((N ^ 2 * (k₃ * Real.cos ζ + 1 / Real.cos ζ ^ 2) +
        (k₃ * Real.sin ζ + Real.tan ζ) * k₂ ^ 2 * δ ^ 2 * Real.cos ζ * Real.sin ζ) /
        N ^ 3) * dζ) =
      -(k₁ / (N ^ 2 * B)) *
        (k₂ ^ 2 * δ * Real.cos θ * Real.cos ζ * Real.sin γ * (k₃ * Real.sin ζ + Real.tan ζ) -
          (Real.cos θ * Real.sin ζ * Real.cos γ + Real.sin θ * Real.cos ζ) * C) := by
  intro C u_v dδ dζ
  dsimp only [dδ, dζ, u_v, C]
  rw [Real.tan_eq_sin_div_cos]
  have hcos_num : N ^ 2 * (k₃ * Real.cos ζ ^ 3 + 1) +
      (k₃ * Real.sin ζ * Real.cos ζ + Real.sin ζ) * k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2 *
        Real.sin ζ =
      Real.cos ζ ^ 2 *
        (1 + k₃ * Real.cos ζ + (Real.sin ζ / Real.cos ζ) ^ 2 +
          k₂ ^ 2 * δ ^ 2 * (2 + k₃ * Real.cos ζ - Real.cos ζ ^ 2)) := by
    have hsin2 : Real.sin ζ ^ 2 = 1 - Real.cos ζ ^ 2 := by linarith
    field_simp [hζ]
    rw [hN2, hsin2]
    ring
  have h1 : N ^ 2 * (k₃ * Real.cos ζ + 1 / Real.cos ζ ^ 2) +
      (k₃ * Real.sin ζ + Real.sin ζ / Real.cos ζ) * k₂ ^ 2 * δ ^ 2 * Real.cos ζ * Real.sin ζ =
      1 + k₃ * Real.cos ζ + (Real.sin ζ / Real.cos ζ) ^ 2 +
        k₂ ^ 2 * δ ^ 2 * (2 + k₃ * Real.cos ζ - Real.cos ζ ^ 2) := by
    have hleft :
        N ^ 2 * (k₃ * Real.cos ζ + 1 / Real.cos ζ ^ 2) +
          (k₃ * Real.sin ζ + Real.sin ζ / Real.cos ζ) * k₂ ^ 2 * δ ^ 2 * Real.cos ζ * Real.sin ζ =
        (N ^ 2 * (k₃ * Real.cos ζ ^ 3 + 1) +
          (k₃ * Real.sin ζ * Real.cos ζ + Real.sin ζ) * k₂ ^ 2 * δ ^ 2 * Real.cos ζ ^ 2 *
            Real.sin ζ) / Real.cos ζ ^ 2 := by
      field_simp [hζ]
    rw [hleft, hcos_num]
    field_simp [hζ]
  rw [h1]
  field_simp [hN, hB, hζ]
  ring

private lemma dot_rho_formula (G : ControlGains) {Θ : SphericalState} (hζ : 0 < Real.cos (zeta Θ)) :
    (rho Θ * (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ)) *
      (Real.sin (theta Θ) * Real.sin (zeta Θ) -
        Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.cos (gamma Θ))) =
      -G.k₁ * rho Θ * (1 / Real.cos (zeta Θ) + G.k₃ * Real.sin (zeta Θ) ^ 2) +
        G.k₁ * rho Θ * coeffB G (delta Θ) (zeta Θ) *
          (Real.sin (zeta Θ) * sigma₁ (errE₂ G Θ) (theta Θ) * normN G (delta Θ) (zeta Θ) -
            Real.cos (zeta Θ) * sigma₂ (errE₂ G Θ) (theta Θ)) * errE₂ G Θ -
        G.k₁ * rho Θ * Real.cos (zeta Θ) * normN G (delta Θ) (zeta Θ) *
          (sigma₂ (errE₁ G Θ) (gamma Θ) + errE₂ G Θ * sigma₂ (errE₁ G Θ) (gamma Θ) *
            sigma₂ (errE₂ G Θ) (theta Θ) * coeffB G (delta Θ) (zeta Θ)) * errE₁ G Θ := by
  have hN : normN G (delta Θ) (zeta Θ) ≠ 0 := (normN_pos G _ _).ne'
  have hB : coeffB G (delta Θ) (zeta Θ) ≠ 0 := (coeffB_pos G _ _).ne'
  have hsc : Real.sin (zeta Θ) ^ 2 + Real.cos (zeta Θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [sin_theta_decomp G Θ, cos_theta_decomp G Θ, cos_gamma_decomp G Θ, eta_eq_div_normN,
    Real.tan_eq_sin_div_cos]
  field_simp [hN, hB, hζ.ne']
  linear_combination (-rho Θ * G.k₁) * hsc

private lemma dot_delta_formula (G : ControlGains) {Θ : SphericalState}
    (hζ : 0 < Real.cos (zeta Θ)) :
    (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) *
      Real.cos (theta Θ) / Real.cos (zeta Θ) * Real.sin (gamma Θ)) =
      -G.k₁ * G.k₂ * delta Θ - G.k₁ * G.k₂ * delta Θ * sigma₂ (errE₂ G Θ) (theta Θ) *
        coeffB G (delta Θ) (zeta Θ) * errE₂ G Θ +
        (G.k₁ * sigma₁ (errE₁ G Θ) (gamma Θ) * normN G (delta Θ) (zeta Θ) / Real.cos (zeta Θ)) *
          (1 + errE₂ G Θ * sigma₂ (errE₂ G Θ) (theta Θ) * coeffB G (delta Θ) (zeta Θ)) *
          errE₁ G Θ := by
  have hN : normN G (delta Θ) (zeta Θ) ≠ 0 := (normN_pos G _ _).ne'
  have hB : coeffB G (delta Θ) (zeta Θ) ≠ 0 := (coeffB_pos G _ _).ne'
  rw [cos_theta_decomp G Θ, sin_gamma_decomp G Θ]
  field_simp [hN, hB, hζ.ne']
  ring

private lemma dot_zeta_formula (G : ControlGains) {Θ : SphericalState}
    (hζ : 0 < Real.cos (zeta Θ)) :
    (G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) *
      (Real.cos (theta Θ) * Real.sin (zeta Θ) * Real.cos (gamma Θ) +
        Real.sin (theta Θ) * Real.cos (zeta Θ))) =
      -G.k₁ * G.k₃ * Real.tan (zeta Θ) * Real.cos (zeta Θ) ^ 2 +
        G.k₁ * coeffB G (delta Θ) (zeta Θ) *
          (Real.sin (zeta Θ) * sigma₂ (errE₂ G Θ) (theta Θ) +
            Real.cos (zeta Θ) * sigma₁ (errE₂ G Θ) (theta Θ) * normN G (delta Θ) (zeta Θ)) *
          errE₂ G Θ +
        G.k₁ * normN G (delta Θ) (zeta Θ) * Real.sin (zeta Θ) *
          (sigma₂ (errE₁ G Θ) (gamma Θ) + errE₂ G Θ * sigma₂ (errE₁ G Θ) (gamma Θ) *
            sigma₂ (errE₂ G Θ) (theta Θ) * coeffB G (delta Θ) (zeta Θ)) * errE₁ G Θ := by
  have hN : normN G (delta Θ) (zeta Θ) ≠ 0 := (normN_pos G _ _).ne'
  have hB : coeffB G (delta Θ) (zeta Θ) ≠ 0 := (coeffB_pos G _ _).ne'
  rw [sin_theta_decomp G Θ, cos_theta_decomp G Θ, cos_gamma_decomp G Θ, eta_eq_div_normN,
    Real.tan_eq_sin_div_cos]
  field_simp [hN, hB, hζ.ne']
  ring

end ClosedLoopAlgebra

/-- Along any curve `Θ` on `s` solving the normalized closed-loop spherical ODE in `domainOpenT`,
the backstepping coordinates `(ρ, δ, ζ, e₁, e₂)` satisfy the transformed dynamics. -/
theorem closedLoop_hasDerivWithinAt_coords (G : ControlGains) {Θ : ℝ → SphericalState}
    {s : Set ℝ} {t : ℝ} (hΘ : Θ t ∈ domainOpenT)
    (hd : HasDerivWithinAt Θ (closedLoopNormalizedField G (Θ t)) s t) :
    let δ := delta (Θ t)
    let γ := gamma (Θ t)
    let ζ := zeta (Θ t)
    let θ := theta (Θ t)
    let ρ := rho (Θ t)
    let N := normN G δ ζ
    let B := coeffB G δ ζ
    let C := coeffC G δ ζ
    let e₁ := errE₁ G (Θ t)
    let e₂ := errE₂ G (Θ t)
    HasDerivWithinAt (fun r ↦ rho (Θ r))
      (-G.k₁ * ρ * (1 / Real.cos ζ + G.k₃ * Real.sin ζ ^ 2) +
        G.k₁ * ρ * B * (Real.sin ζ * sigma₁ e₂ θ * N - Real.cos ζ * sigma₂ e₂ θ) * e₂ -
        G.k₁ * ρ * Real.cos ζ * N *
          (sigma₂ e₁ γ + e₂ * sigma₂ e₁ γ * sigma₂ e₂ θ * B) * e₁) s t ∧
    HasDerivWithinAt (fun r ↦ delta (Θ r))
      (-G.k₁ * G.k₂ * δ - G.k₁ * G.k₂ * δ * sigma₂ e₂ θ * B * e₂ +
        (G.k₁ * sigma₁ e₁ γ * N / Real.cos ζ) * (1 + e₂ * sigma₂ e₂ θ * B) * e₁) s t ∧
    HasDerivWithinAt (fun r ↦ zeta (Θ r))
      (-G.k₁ * G.k₃ * Real.tan ζ * Real.cos ζ ^ 2 +
        G.k₁ * B * (Real.sin ζ * sigma₂ e₂ θ + Real.cos ζ * sigma₁ e₂ θ * N) * e₂ +
        G.k₁ * N * Real.sin ζ *
          (sigma₂ e₁ γ + e₂ * sigma₂ e₁ γ * sigma₂ e₂ θ * B) * e₁) s t ∧
    HasDerivWithinAt (fun r ↦ errE₁ G (Θ r))
      (-yawTildeCtrl G (Θ t) + (G.k₁ * N * B / Real.cos ζ) * Real.cos θ * Real.sin γ +
        (G.k₁ * G.k₂ * B / N) * (Real.cos θ * Real.sin γ -
          δ * (Real.cos θ * Real.sin ζ ^ 2 * Real.cos γ + Real.sin θ * Real.sin (2 * ζ) / 2)))
        s t ∧
    HasDerivWithinAt (fun r ↦ errE₂ G (Θ r))
      (pitchCtrl G (Θ t) - (G.k₁ / (N ^ 2 * B)) *
        (G.k₂ ^ 2 * δ * Real.cos θ * Real.cos ζ * Real.sin γ * (G.k₃ * Real.sin ζ + Real.tan ζ) -
          (Real.cos θ * Real.sin ζ * Real.cos γ + Real.sin θ * Real.cos ζ) * C)) s t := by
  have hcos_pos : 0 < Real.cos (zeta (Θ t)) := cos_zeta_pos_of_mem_domainOpenT hΘ
  have hcos_ne : Real.cos (zeta (Θ t)) ≠ 0 := hcos_pos.ne'
  set u_v := G.k₁ * normN G (delta (Θ t)) (zeta (Θ t)) * coeffB G (delta (Θ t)) (zeta (Θ t))
  set q₀ := pitchCtrl G (Θ t)
  set r₀ := yawTildeCtrl G (Θ t)
  have hcf := closedLoopNormalizedField_def G (Θ t)
  have hd0 : HasDerivWithinAt (fun r ↦ rho (Θ r))
      (rho (Θ t) * u_v * (Real.sin (theta (Θ t)) * Real.sin (zeta (Θ t)) -
        Real.cos (theta (Θ t)) * Real.cos (zeta (Θ t)) * Real.cos (gamma (Θ t)))) s t := by
    simpa [hcf] using hasDerivWithinAt_rho hd
  have hd1 : HasDerivWithinAt (fun r ↦ delta (Θ r))
      (u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t))) s t := by
    simpa [hcf] using hasDerivWithinAt_delta hd
  have hd2 : HasDerivWithinAt (fun r ↦ gamma (Θ r))
      (u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t)) - r₀)
      s t := by
    simpa [hcf] using hasDerivWithinAt_gamma hd
  have hd3 : HasDerivWithinAt (fun r ↦ zeta (Θ r))
      (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
        Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t)))) s t := by
    simpa [hcf] using hasDerivWithinAt_zeta hd
  have hd4 : HasDerivWithinAt (fun r ↦ theta (Θ r)) q₀ s t := by
    simpa [hcf] using hasDerivWithinAt_theta hd
  have hdρ := hd0.congr_deriv (dot_rho_formula G hcos_pos)
  have hdδ := hd1.congr_deriv (dot_delta_formula G hcos_pos)
  have hdζ := hd3.congr_deriv (dot_zeta_formula G hcos_pos)
  have hcosζ : HasDerivWithinAt (fun r ↦ Real.cos (zeta (Θ r)))
      (-Real.sin (zeta (Θ t)) *
        (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
          Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))) s t :=
    hd3.cos.congr_deriv (by ring)
  have hsinζ : HasDerivWithinAt (fun r ↦ Real.sin (zeta (Θ r)))
      (Real.cos (zeta (Θ t)) *
        (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
          Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))) s t :=
    hd3.sin.congr_deriv (by ring)
  have htanζ : HasDerivWithinAt (fun r ↦ Real.tan (zeta (Θ r)))
      ((u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
        Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t)))) / Real.cos (zeta (Θ t)) ^ 2) s t := by
    have ht := (Real.hasDerivAt_tan hcos_ne).comp_hasDerivWithinAt t hd3
    refine ht.congr_deriv ?_
    ring
  have he₁_arg : HasDerivWithinAt (fun r ↦ G.k₂ * delta (Θ r) * Real.cos (zeta (Θ r)))
      (G.k₂ * ((u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t))) *
        Real.cos (zeta (Θ t)) + delta (Θ t) * (-Real.sin (zeta (Θ t)) *
        (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
          Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))))) s t := by
    have hmul : HasDerivWithinAt (fun r ↦ G.k₂ * (delta (Θ r) * Real.cos (zeta (Θ r))))
        (G.k₂ * ((u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t))) *
          Real.cos (zeta (Θ t)) + delta (Θ t) * (-Real.sin (zeta (Θ t)) *
          (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
            Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))))) s t :=
      ((hd1.mul hcosζ).const_mul G.k₂).congr_deriv (by
        field_simp [hcos_ne])
    have hfun : (fun r ↦ G.k₂ * delta (Θ r) * Real.cos (zeta (Θ r))) =
        (fun r ↦ G.k₂ * (delta (Θ r) * Real.cos (zeta (Θ r)))) := by
      ext r; ring
    simpa only [hfun] using hmul
  have hatan₁ : HasDerivWithinAt
      (fun r ↦ Real.arctan (G.k₂ * delta (Θ r) * Real.cos (zeta (Θ r))))
      ((G.k₂ * ((u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t))) *
        Real.cos (zeta (Θ t)) + delta (Θ t) * (-Real.sin (zeta (Θ t)) *
        (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
          Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))))) /
        normN G (delta (Θ t)) (zeta (Θ t)) ^ 2) s t := by
    have ha := (Real.hasDerivAt_arctan (G.k₂ * delta (Θ t) *
      Real.cos (zeta (Θ t)))).comp_hasDerivWithinAt t he₁_arg
    refine ha.congr_deriv ?_
    have hN2 : normN G (delta (Θ t)) (zeta (Θ t)) ^ 2 =
        1 + (G.k₂ * delta (Θ t) * Real.cos (zeta (Θ t))) ^ 2 := by
      rw [normN_sq]; ring
    rw [hN2]
    ring
  have hde₁ : HasDerivWithinAt (fun r ↦ errE₁ G (Θ r))
      (-r₀ + (G.k₁ * normN G (delta (Θ t)) (zeta (Θ t)) * coeffB G (delta (Θ t)) (zeta (Θ t)) /
          Real.cos (zeta (Θ t))) * Real.cos (theta (Θ t)) * Real.sin (gamma (Θ t)) +
        (G.k₁ * G.k₂ * coeffB G (delta (Θ t)) (zeta (Θ t)) / normN G (delta (Θ t)) (zeta (Θ t))) *
          (Real.cos (theta (Θ t)) * Real.sin (gamma (Θ t)) - delta (Θ t) *
            (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) ^ 2 * Real.cos (gamma (Θ t)) +
              Real.sin (theta (Θ t)) * Real.sin (2 * zeta (Θ t)) / 2))) s t := by
    refine (hd2.add hatan₁).congr_deriv ?_
    have hN : normN G (delta (Θ t)) (zeta (Θ t)) ≠ 0 := (normN_pos G _ _).ne'
    have hsin2 : Real.sin (2 * zeta (Θ t)) = 2 * Real.sin (zeta (Θ t)) * Real.cos (zeta (Θ t)) :=
      Real.sin_two_mul _
    rw [hsin2]
    dsimp only [u_v]
    field_simp [hN, hcos_ne]
    ring
  have hN_deriv : HasDerivWithinAt (fun r ↦ normN G (delta (Θ r)) (zeta (Θ r)))
      ((G.k₂ ^ 2 * delta (Θ t) * Real.cos (zeta (Θ t)) ^ 2 *
          (u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t))) -
        G.k₂ ^ 2 * delta (Θ t) ^ 2 * Real.cos (zeta (Θ t)) * Real.sin (zeta (Θ t)) *
          (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
            Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))) /
        normN G (delta (Θ t)) (zeta (Θ t))) s t := by
    have hrad_sq_d :
        HasDerivWithinAt (fun r ↦ 1 + G.k₂ ^ 2 * delta (Θ r) ^ 2 * Real.cos (zeta (Θ r)) ^ 2)
        (G.k₂ ^ 2 * ((2 * delta (Θ t) *
          (u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t)))) *
          Real.cos (zeta (Θ t)) ^ 2 + delta (Θ t) ^ 2 * (2 * Real.cos (zeta (Θ t)) *
          (-Real.sin (zeta (Θ t)) *
          (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
            Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t)))))))) s t := by
      have hδ2 : HasDerivWithinAt (fun r ↦ delta (Θ r) ^ 2)
          (2 * delta (Θ t) *
            (u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t))))
          s t :=
        (hd1.fun_pow 2).congr_deriv (by ring)
      have hc2 : HasDerivWithinAt (fun r ↦ Real.cos (zeta (Θ r)) ^ 2)
          (2 * Real.cos (zeta (Θ t)) * (-Real.sin (zeta (Θ t)) *
            (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
              Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t)))))) s t :=
        (hcosζ.fun_pow 2).congr_deriv (by ring)
      have hprod : HasDerivWithinAt
          (fun r ↦ 1 + G.k₂ ^ 2 * (delta (Θ r) ^ 2 * Real.cos (zeta (Θ r)) ^ 2)) _ s t :=
        (hasDerivWithinAt_const t s (1 : ℝ)).add ((hδ2.mul hc2).const_mul (G.k₂ ^ 2))
      have hfun : (fun r ↦ 1 + G.k₂ ^ 2 * delta (Θ r) ^ 2 * Real.cos (zeta (Θ r)) ^ 2) =
          (fun r ↦ 1 + G.k₂ ^ 2 * (delta (Θ r) ^ 2 * Real.cos (zeta (Θ r)) ^ 2)) := by
        ext r; ring
      rw [hfun]
      exact hprod.congr_deriv (by ring)
    have hpos_rad : 1 + G.k₂ ^ 2 * delta (Θ t) ^ 2 * Real.cos (zeta (Θ t)) ^ 2 ≠ 0 := by
      linarith [mul_nonneg (mul_nonneg (sq_nonneg G.k₂) (sq_nonneg (delta (Θ t))))
        (sq_nonneg (Real.cos (zeta (Θ t))))]
    have hsq := hrad_sq_d.sqrt hpos_rad
    refine hsq.congr_deriv ?_
    change _ / (2 * normN G (delta (Θ t)) (zeta (Θ t))) = _
    have hN : normN G (delta (Θ t)) (zeta (Θ t)) ≠ 0 := (normN_pos G _ _).ne'
    field_simp [hN]
    ring
  have heta_num : HasDerivWithinAt (fun r ↦ G.k₃ * Real.sin (zeta (Θ r)) + Real.tan (zeta (Θ r)))
      ((G.k₃ * Real.cos (zeta (Θ t)) + 1 / Real.cos (zeta (Θ t)) ^ 2) *
        (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
          Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))) s t := by
    refine ((hsinζ.const_mul G.k₃).add htanζ).congr_deriv ?_
    field_simp [hcos_ne]
  have heta_deriv : HasDerivWithinAt (fun r ↦ eta G (delta (Θ r)) (zeta (Θ r)))
      ((-G.k₂ ^ 2 * delta (Θ t) * Real.cos (zeta (Θ t)) ^ 2 *
          (G.k₃ * Real.sin (zeta (Θ t)) + Real.tan (zeta (Θ t))) /
          normN G (delta (Θ t)) (zeta (Θ t)) ^ 3) *
          (u_v * Real.cos (theta (Θ t)) / Real.cos (zeta (Θ t)) * Real.sin (gamma (Θ t))) +
        ((normN G (delta (Θ t)) (zeta (Θ t)) ^ 2 *
          (G.k₃ * Real.cos (zeta (Θ t)) + 1 / Real.cos (zeta (Θ t)) ^ 2) +
          (G.k₃ * Real.sin (zeta (Θ t)) + Real.tan (zeta (Θ t))) * G.k₂ ^ 2 * delta (Θ t) ^ 2 *
            Real.cos (zeta (Θ t)) * Real.sin (zeta (Θ t))) /
          normN G (delta (Θ t)) (zeta (Θ t)) ^ 3) *
          (u_v * (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
            Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))))) s t := by
    have hdiv := heta_num.div hN_deriv (normN_pos G (delta (Θ t)) (zeta (Θ t))).ne'
    refine hdiv.congr_deriv ?_
    have hN : normN G (delta (Θ t)) (zeta (Θ t)) ≠ 0 := (normN_pos G _ _).ne'
    have hN2 : normN G (delta (Θ t)) (zeta (Θ t)) ^ 2 =
        1 + G.k₂ ^ 2 * delta (Θ t) ^ 2 * Real.cos (zeta (Θ t)) ^ 2 := normN_sq G _ _
    field_simp [hN, hcos_ne]
    ring
  have hatan₂ : HasDerivWithinAt (fun r ↦ Real.arctan (eta G (delta (Θ r)) (zeta (Θ r))))
      (-(G.k₁ / (normN G (delta (Θ t)) (zeta (Θ t)) ^ 2 * coeffB G (delta (Θ t)) (zeta (Θ t)))) *
        (G.k₂ ^ 2 * delta (Θ t) * Real.cos (theta (Θ t)) * Real.cos (zeta (Θ t)) *
          Real.sin (gamma (Θ t)) * (G.k₃ * Real.sin (zeta (Θ t)) + Real.tan (zeta (Θ t))) -
          (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
            Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))) *
            coeffC G (delta (Θ t)) (zeta (Θ t)))) s t := by
    have ha := (Real.hasDerivAt_arctan (eta G (delta (Θ t)) (zeta (Θ t)))).comp_hasDerivWithinAt
      t heta_deriv
    refine ha.congr_deriv ?_
    have hB2 : coeffB G (delta (Θ t)) (zeta (Θ t)) ^ 2 =
        1 + eta G (delta (Θ t)) (zeta (Θ t)) ^ 2 := coeffB_sq G _ _
    rw [← hB2]
    exact eta_deriv_alg (normN_pos G _ _).ne' (coeffB_pos G _ _).ne' hcos_ne
      (normN_sq G _ _) (Real.sin_sq_add_cos_sq _)
  have hde₂ : HasDerivWithinAt (fun r ↦ errE₂ G (Θ r))
      (q₀ - (G.k₁ / (normN G (delta (Θ t)) (zeta (Θ t)) ^ 2 *
          coeffB G (delta (Θ t)) (zeta (Θ t)))) *
        (G.k₂ ^ 2 * delta (Θ t) * Real.cos (theta (Θ t)) * Real.cos (zeta (Θ t)) *
          Real.sin (gamma (Θ t)) * (G.k₃ * Real.sin (zeta (Θ t)) + Real.tan (zeta (Θ t))) -
          (Real.cos (theta (Θ t)) * Real.sin (zeta (Θ t)) * Real.cos (gamma (Θ t)) +
            Real.sin (theta (Θ t)) * Real.cos (zeta (Θ t))) *
            coeffC G (delta (Θ t)) (zeta (Θ t)))) s t := by
    refine (hd4.add hatan₂).congr_deriv ?_
    ring
  exact ⟨hdρ, hdδ, hdζ, hde₁, hde₂⟩

private lemma lyapunovV_alg_cancel {k₁ k₂ k₃ k₄ k₅ ρ δ ζ θ γ N B C e₁ e₂ : ℝ}
    (hN : N ≠ 0) (hB : B ≠ 0) (hcos_ne : Real.cos ζ ≠ 0) :
    let q₀ := -k₅ * e₂ + k₁ * k₂ * δ ^ 2 * sigma₂ e₂ θ * B +
      (k₁ / (N ^ 2 * B)) *
        (k₂ ^ 2 * δ * Real.cos θ * Real.cos ζ * Real.sin γ * (k₃ * Real.sin ζ + Real.tan ζ) -
          (Real.cos θ * Real.sin ζ * Real.cos γ + Real.sin θ * Real.cos ζ) * C) -
      k₁ * ρ ^ 2 * B * (Real.sin ζ * sigma₁ e₂ θ * N - Real.cos ζ * sigma₂ e₂ θ) -
      (k₁ * Real.tan ζ * B / Real.cos ζ ^ 2) *
        (Real.sin ζ * sigma₂ e₂ θ + Real.cos ζ * sigma₁ e₂ θ * N)
    let r₀ := k₄ * e₁ + (k₁ * N * B / Real.cos ζ) * Real.cos θ * Real.sin γ +
      (k₁ * k₂ * B / N) * (Real.cos θ * Real.sin γ -
        δ * (Real.cos θ * Real.sin ζ ^ 2 * Real.cos γ + Real.sin θ * Real.sin (2 * ζ) / 2)) -
      k₁ * ρ ^ 2 * Real.cos ζ * N *
        (sigma₂ e₁ γ + e₂ * sigma₂ e₁ γ * sigma₂ e₂ θ * B) +
      (k₁ * δ * sigma₁ e₁ γ * N / Real.cos ζ) * (1 + e₂ * sigma₂ e₂ θ * B) +
      (k₁ * Real.tan ζ * N / Real.cos ζ ^ 2) * Real.sin ζ *
        (sigma₂ e₁ γ + e₂ * sigma₂ e₁ γ * sigma₂ e₂ θ * B)
    let dρ := -k₁ * ρ * (1 / Real.cos ζ + k₃ * Real.sin ζ ^ 2) +
      k₁ * ρ * B * (Real.sin ζ * sigma₁ e₂ θ * N - Real.cos ζ * sigma₂ e₂ θ) * e₂ -
      k₁ * ρ * Real.cos ζ * N *
        (sigma₂ e₁ γ + e₂ * sigma₂ e₁ γ * sigma₂ e₂ θ * B) * e₁
    let dδ := -k₁ * k₂ * δ - k₁ * k₂ * δ * sigma₂ e₂ θ * B * e₂ +
      (k₁ * sigma₁ e₁ γ * N / Real.cos ζ) * (1 + e₂ * sigma₂ e₂ θ * B) * e₁
    let dtan := (-k₁ * k₃ * Real.tan ζ * Real.cos ζ ^ 2 +
      k₁ * B * (Real.sin ζ * sigma₂ e₂ θ + Real.cos ζ * sigma₁ e₂ θ * N) * e₂ +
      k₁ * N * Real.sin ζ *
        (sigma₂ e₁ γ + e₂ * sigma₂ e₁ γ * sigma₂ e₂ θ * B) * e₁) / Real.cos ζ ^ 2
    let de₁ := -r₀ + (k₁ * N * B / Real.cos ζ) * Real.cos θ * Real.sin γ +
      (k₁ * k₂ * B / N) * (Real.cos θ * Real.sin γ -
        δ * (Real.cos θ * Real.sin ζ ^ 2 * Real.cos γ + Real.sin θ * Real.sin (2 * ζ) / 2))
    let de₂ := q₀ - (k₁ / (N ^ 2 * B)) *
      (k₂ ^ 2 * δ * Real.cos θ * Real.cos ζ * Real.sin γ * (k₃ * Real.sin ζ + Real.tan ζ) -
        (Real.cos θ * Real.sin ζ * Real.cos γ + Real.sin θ * Real.cos ζ) * C)
    (1 / 2 : ℝ) * (2 * ρ * dρ + 2 * δ * dδ + 2 * Real.tan ζ * dtan + 2 * e₁ * de₁ + 2 * e₂ * de₂) =
      -k₁ * ρ ^ 2 * (1 / Real.cos ζ + k₃ * Real.sin ζ ^ 2) - k₁ * k₂ * δ ^ 2 -
        k₁ * k₃ * Real.tan ζ ^ 2 - k₄ * e₁ ^ 2 - k₅ * e₂ ^ 2 := by
  intro q₀ r₀ dρ dδ dtan de₁ de₂
  dsimp only [de₁, de₂, r₀, q₀, dρ, dδ, dtan]
  field_simp [hN, hB, hcos_ne]
  ring

/-- Exact Lyapunov derivative identity along any normalized closed-loop curve in `domainOpenT`:
`V̇ = -k₁ ρ² (1 / cos ζ + k₃ sin² ζ) - k₁ k₂ δ² - k₁ k₃ tan² ζ - k₄ e₁² - k₅ e₂²`. -/
theorem lyapunovV_hasDerivWithinAt (G : ControlGains) {Θ : ℝ → SphericalState}
    {s : Set ℝ} {t : ℝ} (hΘ : Θ t ∈ domainOpenT)
    (hd : HasDerivWithinAt Θ (closedLoopNormalizedField G (Θ t)) s t) :
    HasDerivWithinAt (fun r ↦ lyapunovV G (Θ r))
      (-G.k₁ * rho (Θ t) ^ 2 * (1 / Real.cos (zeta (Θ t)) + G.k₃ * Real.sin (zeta (Θ t)) ^ 2) -
        G.k₁ * G.k₂ * delta (Θ t) ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta (Θ t)) ^ 2 -
        G.k₄ * errE₁ G (Θ t) ^ 2 - G.k₅ * errE₂ G (Θ t) ^ 2) s t := by
  have hcos_pos : 0 < Real.cos (zeta (Θ t)) := cos_zeta_pos_of_mem_domainOpenT hΘ
  have hcos_ne : Real.cos (zeta (Θ t)) ≠ 0 := hcos_pos.ne'
  obtain ⟨hdρ, hdδ, hdζ, hde₁, hde₂⟩ := closedLoop_hasDerivWithinAt_coords G hΘ hd
  have htan : HasDerivWithinAt (fun r ↦ Real.tan (zeta (Θ r)))
      ((-G.k₁ * G.k₃ * Real.tan (zeta (Θ t)) * Real.cos (zeta (Θ t)) ^ 2 +
        G.k₁ * coeffB G (delta (Θ t)) (zeta (Θ t)) *
          (Real.sin (zeta (Θ t)) * sigma₂ (errE₂ G (Θ t)) (theta (Θ t)) +
            Real.cos (zeta (Θ t)) * sigma₁ (errE₂ G (Θ t)) (theta (Θ t)) *
              normN G (delta (Θ t)) (zeta (Θ t))) * errE₂ G (Θ t) +
        G.k₁ * normN G (delta (Θ t)) (zeta (Θ t)) * Real.sin (zeta (Θ t)) *
          (sigma₂ (errE₁ G (Θ t)) (gamma (Θ t)) + errE₂ G (Θ t) *
            sigma₂ (errE₁ G (Θ t)) (gamma (Θ t)) * sigma₂ (errE₂ G (Θ t)) (theta (Θ t)) *
            coeffB G (delta (Θ t)) (zeta (Θ t))) * errE₁ G (Θ t)) /
        Real.cos (zeta (Θ t)) ^ 2) s t := by
    have ht := (Real.hasDerivAt_tan hcos_ne).comp_hasDerivWithinAt t hdζ
    refine ht.congr_deriv ?_
    ring
  have hρ2 := hdρ.fun_pow 2
  have hδ2 := hdδ.fun_pow 2
  have htan2 := htan.fun_pow 2
  have he₁2 := hde₁.fun_pow 2
  have he₂2 := hde₂.fun_pow 2
  have hsum : HasDerivWithinAt (fun r ↦
      (1 / 2 : ℝ) * (rho (Θ r) ^ 2 + delta (Θ r) ^ 2 + Real.tan (zeta (Θ r)) ^ 2 +
        errE₁ G (Θ r) ^ 2 + errE₂ G (Θ r) ^ 2)) _ s t :=
    ((((hρ2.add hδ2).add htan2).add he₁2).add he₂2).const_mul (1 / 2 : ℝ)
  change HasDerivWithinAt (fun r ↦
      (1 / 2 : ℝ) * (rho (Θ r) ^ 2 + delta (Θ r) ^ 2 + Real.tan (zeta (Θ r)) ^ 2 +
        errE₁ G (Θ r) ^ 2 + errE₂ G (Θ r) ^ 2)) _ s t
  refine hsum.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, pitchCtrl_def, yawTildeCtrl_def]
  exact lyapunovV_alg_cancel (normN_pos G _ _).ne' (coeffB_pos G _ _).ne' hcos_ne

/-- Decay bound `V̇ ≤ -2 c V` on `domainOpenT`. -/
theorem lyapunovV_deriv_le (G : ControlGains) {Θ : SphericalState} (hΘ : Θ ∈ domainOpenT) :
    -G.k₁ * rho Θ ^ 2 * (1 / Real.cos (zeta Θ) + G.k₃ * Real.sin (zeta Θ) ^ 2) -
      G.k₁ * G.k₂ * delta Θ ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta Θ) ^ 2 -
      G.k₄ * errE₁ G Θ ^ 2 - G.k₅ * errE₂ G Θ ^ 2 ≤
      -(2 * decayRateC G) * lyapunovV G Θ := by
  have hcos_pos : 0 < Real.cos (zeta Θ) := cos_zeta_pos_of_mem_domainOpenT hΘ
  have hcos_le : Real.cos (zeta Θ) ≤ 1 := Real.cos_le_one _
  have h1 : 1 ≤ 1 / Real.cos (zeta Θ) + G.k₃ * Real.sin (zeta Θ) ^ 2 := by
    have hdiv : 1 ≤ 1 / Real.cos (zeta Θ) := (one_le_div hcos_pos).mpr hcos_le
    linarith [mul_nonneg G.hk₃.le (sq_nonneg (Real.sin (zeta Θ)))]
  have hc1 : decayRateC G ≤ G.k₁ := min_le_left _ _
  have hc2 : decayRateC G ≤ G.k₁ * G.k₂ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : decayRateC G ≤ G.k₁ * G.k₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : decayRateC G ≤ G.k₄ :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc5 : decayRateC G ≤ G.k₅ :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hp1 : decayRateC G * rho Θ ^ 2 ≤
      G.k₁ * rho Θ ^ 2 * (1 / Real.cos (zeta Θ) + G.k₃ * Real.sin (zeta Θ) ^ 2) := by
    have hρ1 : G.k₁ * rho Θ ^ 2 ≤
        G.k₁ * rho Θ ^ 2 * (1 / Real.cos (zeta Θ) + G.k₃ * Real.sin (zeta Θ) ^ 2) :=
      le_mul_of_one_le_right (mul_nonneg G.hk₁.le (sq_nonneg _)) h1
    nlinarith [sq_nonneg (rho Θ)]
  have hp2 : decayRateC G * delta Θ ^ 2 ≤ G.k₁ * G.k₂ * delta Θ ^ 2 :=
    mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
  have hp3 : decayRateC G * Real.tan (zeta Θ) ^ 2 ≤ G.k₁ * G.k₃ * Real.tan (zeta Θ) ^ 2 :=
    mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
  have hp4 : decayRateC G * errE₁ G Θ ^ 2 ≤ G.k₄ * errE₁ G Θ ^ 2 :=
    mul_le_mul_of_nonneg_right hc4 (sq_nonneg _)
  have hp5 : decayRateC G * errE₂ G Θ ^ 2 ≤ G.k₅ * errE₂ G Θ ^ 2 :=
    mul_le_mul_of_nonneg_right hc5 (sq_nonneg _)
  unfold lyapunovV
  linarith

/-- Fréchet derivative evaluation `DV(Θ)(f_norm(Θ))` along the normalized closed-loop vector field
on `domainOpenT`, showing `(v/ρ, q, r̃)` yields strict negativity in `IsStrictCLF`. -/
theorem lyapunovV_fderiv_normalized (G : ControlGains) {Θ : SphericalState}
    (hΘ : Θ ∈ domainOpenT) :
    fderiv ℝ (lyapunovV G) Θ (closedLoopNormalizedField G Θ) =
      -G.k₁ * rho Θ ^ 2 * (1 / Real.cos (zeta Θ) + G.k₃ * Real.sin (zeta Θ) ^ 2) -
        G.k₁ * G.k₂ * delta Θ ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta Θ) ^ 2 -
        G.k₄ * errE₁ G Θ ^ 2 - G.k₅ * errE₂ G Θ ^ 2 := by
  have hV_diff : DifferentiableAt ℝ (lyapunovV G) Θ :=
    ((contDiffOn_lyapunovV G (n := 1)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_domainOpenT.mem_nhds hΘ)
  let γ : ℝ → SphericalState := fun s ↦ Θ + s • closedLoopNormalizedField G Θ
  have hγ_d : HasDerivAt γ (closedLoopNormalizedField G Θ) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (closedLoopNormalizedField G Θ)).const_add Θ
    simpa [γ] using h1
  have h0 : γ 0 = Θ := by simp [γ]
  have hcomp1 : HasDerivWithinAt (fun s ↦ lyapunovV G (γ s))
      (fderiv ℝ (lyapunovV G) Θ (closedLoopNormalizedField G Θ)) (Ici 0) 0 := by
    have hfd : HasFDerivAt (lyapunovV G) (fderiv ℝ (lyapunovV G) Θ) (γ 0) := by
      simpa only [h0] using hV_diff.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hγ_d).hasDerivWithinAt
  have hγ_mem : γ 0 ∈ domainOpenT := by rwa [h0]
  have hγ_dw : HasDerivWithinAt γ (closedLoopNormalizedField G (γ 0)) (Ici 0) 0 := by
    rw [h0]
    exact hγ_d.hasDerivWithinAt
  have hcomp2 := lyapunovV_hasDerivWithinAt G hγ_mem hγ_dw
  rw [h0] at hcomp2
  exact (uniqueDiffOn_Ici (0 : ℝ)).uniqueDiffWithinAt le_rfl |>.eq_deriv (Ici 0) hcomp1 hcomp2

/-- Strict negativity of `lyapunovV` along `closedLoopNormalizedField` on `domainSigma \ {0}`. -/
theorem lyapunovV_fderiv_normalized_neg (G : ControlGains) {Θ : SphericalState}
    (hΘ : Θ ∈ domainSigma) (hne : Θ ≠ 0) :
    fderiv ℝ (lyapunovV G) Θ (closedLoopNormalizedField G Θ) < 0 := by
  have hVpos : 0 < lyapunovV G Θ := by
    by_contra hnot
    have hle : lyapunovV G Θ ≤ 0 := not_lt.mp hnot
    have hnn : 0 ≤ lyapunovV G Θ := by unfold lyapunovV; positivity
    have hzero : lyapunovV G Θ = 0 := le_antisymm hle hnn
    have h1 : rho Θ ^ 2 + delta Θ ^ 2 + Real.tan (zeta Θ) ^ 2 +
        errE₁ G Θ ^ 2 + errE₂ G Θ ^ 2 = 0 := by
      unfold lyapunovV at hzero; linarith
    have hs0 : rho Θ ^ 2 = 0 := by
      nlinarith [sq_nonneg (delta Θ), sq_nonneg (Real.tan (zeta Θ)),
        sq_nonneg (errE₁ G Θ), sq_nonneg (errE₂ G Θ)]
    have hs1 : delta Θ ^ 2 = 0 := by
      nlinarith [sq_nonneg (rho Θ), sq_nonneg (Real.tan (zeta Θ)),
        sq_nonneg (errE₁ G Θ), sq_nonneg (errE₂ G Θ)]
    have hs2 : Real.tan (zeta Θ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (rho Θ), sq_nonneg (delta Θ),
        sq_nonneg (errE₁ G Θ), sq_nonneg (errE₂ G Θ)]
    have hs3 : errE₁ G Θ ^ 2 = 0 := by
      nlinarith [sq_nonneg (rho Θ), sq_nonneg (delta Θ),
        sq_nonneg (Real.tan (zeta Θ)), sq_nonneg (errE₂ G Θ)]
    have hs4 : errE₂ G Θ ^ 2 = 0 := by
      nlinarith [sq_nonneg (rho Θ), sq_nonneg (delta Θ),
        sq_nonneg (Real.tan (zeta Θ)), sq_nonneg (errE₁ G Θ)]
    have hρ : rho Θ = 0 := sq_eq_zero_iff.mp hs0
    have hδ : delta Θ = 0 := sq_eq_zero_iff.mp hs1
    have htan : Real.tan (zeta Θ) = 0 := sq_eq_zero_iff.mp hs2
    have he₁ : errE₁ G Θ = 0 := sq_eq_zero_iff.mp hs3
    have he₂ : errE₂ G Θ = 0 := sq_eq_zero_iff.mp hs4
    have hζ : zeta Θ = 0 := by
      have hmem := (mem_domainSigma_iff.mp hΘ).2
      have hIoo : zeta Θ ∈ Ioo (-(π / 2)) (π / 2) := abs_lt.mp hmem
      have hsin : Real.sin (zeta Θ) = 0 := by
        rw [Real.tan_eq_sin_div_cos] at htan
        exact (div_eq_zero_iff.mp htan).resolve_right (cos_zeta_pos_of_mem_domainOpenT hmem).ne'
      rw [← Real.arcsin_sin hIoo.1.le hIoo.2.le, hsin, Real.arcsin_zero]
    have hγ : gamma Θ = 0 := by
      unfold errE₁ at he₁
      rw [hδ, hζ] at he₁
      simpa using he₁
    have hθ : theta Θ = 0 := by
      unfold errE₂ eta at he₂
      rw [hδ, hζ] at he₂
      simpa using he₂
    apply hne
    ext i
    rw [rho_def] at hρ
    rw [delta_def] at hδ
    rw [gamma_def] at hγ
    rw [zeta_def] at hζ
    rw [theta_def] at hθ
    fin_cases i
    · exact hρ
    · exact hδ
    · exact hγ
    · exact hζ
    · exact hθ
  have hmem := (mem_domainSigma_iff.mp hΘ).2
  rw [lyapunovV_fderiv_normalized G hmem]
  have hc := decayRateC_pos G
  have hle := lyapunovV_deriv_le G hmem
  nlinarith

/-! ## Explicit Class-$\mathcal{K}_\infty$ Quadratic Bounds for `lyapunovV` -/

/-- Explicit lower quadratic constant `c_low = 1 / (10 * max (1 + k₂) (2 + k₃) ^ 2)`. -/
noncomputable def clfLowerConst (G : ControlGains) : ℝ :=
  1 / (10 * max (1 + G.k₂) (2 + G.k₃) ^ 2)

/-- Explicit upper quadratic constant `c_up = 3 + k₂² + (k₃ + 1)²`. -/
noncomputable def clfUpperConst (G : ControlGains) : ℝ :=
  3 + G.k₂ ^ 2 + (G.k₃ + 1) ^ 2

theorem clfLowerConst_def (G : ControlGains) :
    clfLowerConst G = 1 / (10 * max (1 + G.k₂) (2 + G.k₃) ^ 2) := rfl

theorem clfUpperConst_def (G : ControlGains) :
    clfUpperConst G = 3 + G.k₂ ^ 2 + (G.k₃ + 1) ^ 2 := rfl

theorem clfLowerConst_pos (G : ControlGains) : 0 < clfLowerConst G := by
  unfold clfLowerConst
  have h1 : 0 < max (1 + G.k₂) (2 + G.k₃) := lt_max_of_lt_left (by linarith [G.hk₂])
  positivity

theorem clfUpperConst_pos (G : ControlGains) : 0 < clfUpperConst G := by
  unfold clfUpperConst
  positivity

private lemma quadratic_upper_helper (k₂ k₃ ρ δ tanζ γ θ e₁ e₂ : ℝ)
    (he₁ : e₁ ^ 2 ≤ 2 * γ ^ 2 + 2 * k₂ ^ 2 * δ ^ 2)
    (he₂ : e₂ ^ 2 ≤ 2 * θ ^ 2 + 2 * (k₃ + 1) ^ 2 * tanζ ^ 2) :
    (1 / 2 : ℝ) * (ρ ^ 2 + δ ^ 2 + tanζ ^ 2 + e₁ ^ 2 + e₂ ^ 2) ≤
      (3 + k₂ ^ 2 + (k₃ + 1) ^ 2) * (ρ ^ 2 + δ ^ 2 + tanζ ^ 2 + γ ^ 2 + θ ^ 2) := by
  set M := 2 * (3 + k₂ ^ 2 + (k₃ + 1) ^ 2)
  have hk2 : 0 ≤ k₂ ^ 2 := sq_nonneg _
  have hk3 : 0 ≤ (k₃ + 1) ^ 2 := sq_nonneg _
  have p1 : ρ ^ 2 ≤ M * ρ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by dsimp only [M]; linarith)
  have p2 : (1 + 2 * k₂ ^ 2) * δ ^ 2 ≤ M * δ ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)
  have p3 : (1 + 2 * (k₃ + 1) ^ 2) * tanζ ^ 2 ≤ M * tanζ ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)
  have p4 : 2 * γ ^ 2 ≤ M * γ ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)
  have p5 : 2 * θ ^ 2 ≤ M * θ ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (sq_nonneg _)
  dsimp only [M] at p1 p2 p3 p4 p5
  linarith

private lemma quadratic_lower_helper (m ρ δ tanζ e₁ e₂ : ℝ) (hm : 0 ≤ m)
    (hsum_sq : (ρ + δ + tanζ + e₁ + e₂) ^ 2 ≤
      5 * (ρ ^ 2 + δ ^ 2 + tanζ ^ 2 + e₁ ^ 2 + e₂ ^ 2))
    {M : ℝ} (hM : M ≤ m * (ρ + δ + tanζ + e₁ + e₂)) (hM_nn : 0 ≤ M) :
    (1 / (10 * m ^ 2)) * M ^ 2 ≤ (1 / 2 : ℝ) * (ρ ^ 2 + δ ^ 2 + tanζ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hM0 : M = 0 := le_antisymm (by simpa using hM) hM_nn
    rw [hM0]
    have hnn : 0 ≤ (1 / 2 : ℝ) * (ρ ^ 2 + δ ^ 2 + tanζ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by positivity
    simpa using hnn
  · have hm_pos : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have h1 : M ^ 2 ≤ m ^ 2 * (ρ + δ + tanζ + e₁ + e₂) ^ 2 := by
      calc M ^ 2 ≤ (m * (ρ + δ + tanζ + e₁ + e₂)) ^ 2 := pow_le_pow_left₀ hM_nn hM 2
        _ = m ^ 2 * (ρ + δ + tanζ + e₁ + e₂) ^ 2 := by ring
    have h2 : M ^ 2 ≤ 5 * m ^ 2 * (ρ ^ 2 + δ ^ 2 + tanζ ^ 2 + e₁ ^ 2 + e₂ ^ 2) :=
      h1.trans (by
        calc m ^ 2 * (ρ + δ + tanζ + e₁ + e₂) ^ 2
            ≤ m ^ 2 * (5 * (ρ ^ 2 + δ ^ 2 + tanζ ^ 2 + e₁ ^ 2 + e₂ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg m)
          _ = 5 * m ^ 2 * (ρ ^ 2 + δ ^ 2 + tanζ ^ 2 + e₁ ^ 2 + e₂ ^ 2) := by ring)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith

private lemma five_sum_sq_le_sq_sum (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤ (a + b + c + d + e) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg ha he,
    mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hb he, mul_nonneg hc hd,
    mul_nonneg hc he, mul_nonneg hd he]

private lemma sq_add_le_two_sum_sq {x a b : ℝ} (hle : |x| ≤ a + b) :
    x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : x ^ 2 ≤ (a + b) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  nlinarith [sq_nonneg (a - b)]

/-- Explicit quadratic class-`𝒦_∞` comparison bounds
`clfLowerConst G * |Θ|_𝒟² ≤ V(Θ) ≤ clfUpperConst G * |Θ|_𝒟²` for all `Θ ∈ domainSigma`. -/
theorem lyapunovV_quadratic_bounds (G : ControlGains) {Θ : SphericalState}
    (hΘ : Θ ∈ domainSigma) :
    clfLowerConst G * metricD Θ ^ 2 ≤ lyapunovV G Θ ∧
      lyapunovV G Θ ≤ clfUpperConst G * metricD Θ ^ 2 := by
  have hmem := mem_domainSigma_iff.mp hΘ
  have hρ0 : 0 ≤ rho Θ := hmem.1
  have hcos_pos : 0 < Real.cos (zeta Θ) := cos_zeta_pos_of_mem_domainOpenT hmem.2
  have hcos_le : Real.cos (zeta Θ) ≤ 1 := Real.cos_le_one _
  have harctan_le : ∀ x : ℝ, |Real.arctan x| ≤ |x| := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hx), abs_of_nonneg hx]
      exact Real.arctan_le_self hx
    · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
      have h1 : |Real.arctan (-x)| ≤ |-x| := by
        rw [abs_of_nonneg (Real.arctan_nonneg.mpr hnx), abs_of_nonneg hnx]
        exact Real.arctan_le_self hnx
      simpa only [Real.arctan_neg, abs_neg] using h1
  have hsin_le_tan : |Real.sin (zeta Θ)| ≤ |Real.tan (zeta Θ)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos]
    exact le_div_self (abs_nonneg _) hcos_pos hcos_le
  have hN_ge : 1 ≤ normN G (delta Θ) (zeta Θ) := normN_ge_one G _ _
  have he₁_bd : |Real.arctan (G.k₂ * delta Θ * Real.cos (zeta Θ))| ≤ G.k₂ * |delta Θ| := by
    calc |Real.arctan (G.k₂ * delta Θ * Real.cos (zeta Θ))|
        ≤ |G.k₂ * delta Θ * Real.cos (zeta Θ)| := harctan_le _
      _ = G.k₂ * |delta Θ| * |Real.cos (zeta Θ)| := by
          rw [abs_mul, abs_mul, abs_of_pos G.hk₂]
      _ ≤ G.k₂ * |delta Θ| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg G.hk₂.le (abs_nonneg _))
      _ = G.k₂ * |delta Θ| := mul_one _
  have heta_bd : |eta G (delta Θ) (zeta Θ)| ≤ (G.k₃ + 1) * |Real.tan (zeta Θ)| := by
    rw [eta_eq_div_normN, abs_div, abs_of_pos (normN_pos G _ _)]
    have hnum : |G.k₃ * Real.sin (zeta Θ) + Real.tan (zeta Θ)| ≤
        (G.k₃ + 1) * |Real.tan (zeta Θ)| := by
      calc |G.k₃ * Real.sin (zeta Θ) + Real.tan (zeta Θ)|
          ≤ |G.k₃ * Real.sin (zeta Θ)| + |Real.tan (zeta Θ)| := abs_add_le _ _
        _ = G.k₃ * |Real.sin (zeta Θ)| + |Real.tan (zeta Θ)| := by
            rw [abs_mul, abs_of_pos G.hk₃]
        _ ≤ G.k₃ * |Real.tan (zeta Θ)| + |Real.tan (zeta Θ)| :=
            add_le_add_left (mul_le_mul_of_nonneg_left hsin_le_tan G.hk₃.le) _
        _ = (G.k₃ + 1) * |Real.tan (zeta Θ)| := by ring
    exact (div_le_self (abs_nonneg _) hN_ge).trans hnum
  have he₂_bd : |Real.arctan (eta G (delta Θ) (zeta Θ))| ≤ (G.k₃ + 1) * |Real.tan (zeta Θ)| :=
    (harctan_le _).trans heta_bd
  have hγ_bd : |gamma Θ| ≤ |errE₁ G Θ| + G.k₂ * |delta Θ| := by
    have h1 : gamma Θ = errE₁ G Θ - Real.arctan (G.k₂ * delta Θ * Real.cos (zeta Θ)) := by
      unfold errE₁; ring
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add_right he₁_bd _)
  have hθ_bd : |theta Θ| ≤ |errE₂ G Θ| + (G.k₃ + 1) * |Real.tan (zeta Θ)| := by
    have h1 : theta Θ = errE₂ G Θ - Real.arctan (eta G (delta Θ) (zeta Θ)) := by
      unfold errE₂; ring
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add_right he₂_bd _)
  set m : ℝ := max (1 + G.k₂) (2 + G.k₃)
  have hm_pos : 0 < m := lt_max_of_lt_left (by linarith [G.hk₂])
  have hm2 : 1 + G.k₂ ≤ m := le_max_left _ _
  have hm3 : 2 + G.k₃ ≤ m := le_max_right _ _
  have hm_metric : metricD Θ ≤
      m * (rho Θ + |delta Θ| + |Real.tan (zeta Θ)| + |errE₁ G Θ| + |errE₂ G Θ|) := by
    have hsum : metricD Θ ≤ rho Θ + (1 + G.k₂) * |delta Θ| + (2 + G.k₃) * |Real.tan (zeta Θ)| +
        |errE₁ G Θ| + |errE₂ G Θ| := by
      rw [metricD_def]
      linarith
    have h1 : (1 + G.k₂) * |delta Θ| ≤ m * |delta Θ| :=
      mul_le_mul_of_nonneg_right hm2 (abs_nonneg _)
    have h2 : (2 + G.k₃) * |Real.tan (zeta Θ)| ≤ m * |Real.tan (zeta Θ)| :=
      mul_le_mul_of_nonneg_right hm3 (abs_nonneg _)
    have h3 : rho Θ ≤ m * rho Θ := le_mul_of_one_le_left hρ0 (by linarith [G.hk₂, hm2])
    have h4 : |errE₁ G Θ| ≤ m * |errE₁ G Θ| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith [G.hk₂, hm2])
    have h5 : |errE₂ G Θ| ≤ m * |errE₂ G Θ| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith [G.hk₂, hm2])
    linarith
  have hmetric_nn : 0 ≤ metricD Θ := metricD_nonneg hΘ
  have hsq_sum : (rho Θ + |delta Θ| + |Real.tan (zeta Θ)| + |errE₁ G Θ| + |errE₂ G Θ|) ^ 2 ≤
      5 * (rho Θ ^ 2 + delta Θ ^ 2 + Real.tan (zeta Θ) ^ 2 + errE₁ G Θ ^ 2 + errE₂ G Θ ^ 2) := by
    have hcs : ∀ a b c d e : ℝ,
        (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
      intro a b c d e
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d),
        sq_nonneg (c - e), sq_nonneg (d - e)]
    simpa only [sq_abs] using hcs (rho Θ) |delta Θ| |Real.tan (zeta Θ)| |errE₁ G Θ| |errE₂ G Θ|
  have hlow : clfLowerConst G * metricD Θ ^ 2 ≤ lyapunovV G Θ := by
    simpa only [clfLowerConst, lyapunovV, sq_abs] using
      quadratic_lower_helper m (rho Θ) |delta Θ| |Real.tan (zeta Θ)| |errE₁ G Θ| |errE₂ G Θ|
        hm_pos.le (by simpa only [sq_abs] using hsq_sum) hm_metric hmetric_nn
  have he₁_sq : errE₁ G Θ ^ 2 ≤ 2 * gamma Θ ^ 2 + 2 * G.k₂ ^ 2 * delta Θ ^ 2 := by
    have hle : |errE₁ G Θ| ≤ |gamma Θ| + G.k₂ * |delta Θ| := by
      unfold errE₁
      exact (abs_add_le _ _).trans (add_le_add_right he₁_bd _)
    simpa only [mul_pow, sq_abs, mul_assoc] using
      sq_add_le_two_sum_sq (x := errE₁ G Θ) (a := |gamma Θ|) (b := G.k₂ * |delta Θ|) hle
  have he₂_sq : errE₂ G Θ ^ 2 ≤ 2 * theta Θ ^ 2 + 2 * (G.k₃ + 1) ^ 2 * Real.tan (zeta Θ) ^ 2 := by
    have hle : |errE₂ G Θ| ≤ |theta Θ| + (G.k₃ + 1) * |Real.tan (zeta Θ)| := by
      unfold errE₂
      exact (abs_add_le _ _).trans (add_le_add_right he₂_bd _)
    simpa only [mul_pow, sq_abs, mul_assoc] using
      sq_add_le_two_sum_sq (x := errE₂ G Θ) (a := |theta Θ|)
        (b := (G.k₃ + 1) * |Real.tan (zeta Θ)|) hle
  have hsq_metric :
      rho Θ ^ 2 + delta Θ ^ 2 + Real.tan (zeta Θ) ^ 2 + gamma Θ ^ 2 + theta Θ ^ 2 ≤
        metricD Θ ^ 2 := by
    have hcomb := five_sum_sq_le_sq_sum (rho Θ) |delta Θ| |gamma Θ| |Real.tan (zeta Θ)| |theta Θ|
      hρ0 (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    rw [← metricD_def] at hcomb
    simp only [sq_abs] at hcomb
    linarith
  have hup : lyapunovV G Θ ≤ clfUpperConst G * metricD Θ ^ 2 := by
    calc lyapunovV G Θ
        = (1 / 2 : ℝ) * (rho Θ ^ 2 + delta Θ ^ 2 + Real.tan (zeta Θ) ^ 2 +
            errE₁ G Θ ^ 2 + errE₂ G Θ ^ 2) := rfl
      _ ≤ clfUpperConst G *
            (rho Θ ^ 2 + delta Θ ^ 2 + Real.tan (zeta Θ) ^ 2 + gamma Θ ^ 2 + theta Θ ^ 2) :=
          quadratic_upper_helper G.k₂ G.k₃ (rho Θ) (delta Θ) (Real.tan (zeta Θ))
            (gamma Θ) (theta Θ) (errE₁ G Θ) (errE₂ G Θ) he₁_sq he₂_sq
      _ ≤ clfUpperConst G * metricD Θ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_metric (clfUpperConst_pos G).le
  exact ⟨hlow, hup⟩

end Papers.arxiv_2609_24192
