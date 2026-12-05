module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Mamadou Diagne, Miroslav
   Krstic, "Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical
   Coordinates", arXiv:2609.36212, https://arxiv.org/abs/2609.36212. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PeanoDissipative
public import Papers.arxiv_2609_36212.LegendreFenchel
public import Papers.arxiv_2609_36212.StrictCLF

import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse Optimal Redesign: Feedback Laws, `V̇` Identities, and Global Forward Existence

First half of Section III (`\label{sec:ioc_general}`, Theorem 1) from
`3D_IOC_ACC_V2.tex`:

1. **Feedback laws, running cost, and infinite-horizon cost functional**:
   - `IsPositiveContinuousGain` (`εᵢ` continuous and positive on `domainSigma`),
   - `optimalSurgeLaw`, `optimalPitchRateLaw`, `optimalRegYawRateLaw`, `optimalYawRateLaw`
     (Eq. (24)),
   - `dampingSurgeLaw`, `dampingPitchRateLaw`, `dampingRegYawRateLaw`, `dampingYawRateLaw`
     (Eq. (25)),
   - `runningCost` `l(Θ)` (Eq. (23)), `stageCost` (integrand of Eq. (22)), `IsAdmissibleInput`,
     and `HasTotalCost` `J(u)` on `[t₀, ∞)`.
2. **Closed-loop continuity and exact Lyapunov dissipation identities**:
   - Continuity on `domainD` of both `(v*, q*, r̃*, r*)` and `(v, q, r̃, r)`,
   - `hasDerivWithinAt_sphericalCLF_of_driftless`, `vdot_dampingFeedback`, `vdot_optimalFeedback`,
     `stageCost_ge_neg_vdot`, `stageCost_nonneg`, `abs_vdot_le_stageCost`.
3. **Global Cauchy–Peano `domainD`-invariance and `IsGASOnD` bridge**:
   - `rho_lower_bound_of_bounded_surge`: exponential radial lower bound `ρ(t) ≥ ρ(t₀) e^{-4C(t-t₀)}`
     preventing finite-time contact with the polar singularity `{ρ = 0}`,
   - `exists_closedLoopTrajectoryFrom_of_lyapunov` and `isGASOnD_of_lyapunov_dissipation`:
     global forward existence in `domainD` and uniform `ODE.IsClassKL` GAS on `domainD` for
     continuous Lyapunov-dissipative feedback laws.

## Source correspondence

- `3D_IOC_ACC_V2.tex`, Section III,
  Theorem 1 (`\label{thm:IOC_3d}`, Eqs. (21)–(38)).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Real intervalIntegral
open scoped NNReal

namespace Papers.arxiv_2609_36212

/-! ## 1. Feedback Laws, Running Cost, and Infinite-Horizon Cost Functional -/

section FeedbackAndCost

/-- Continuous positive scalar scaling functions `ε : EuclideanSpace ℝ (Fin 5) → ℝ` on
`domainSigma` (so `ε` stays bounded and bounded away from `0` on compact `V`-sublevels). -/
def IsPositiveContinuousGain (ε : EuclideanSpace ℝ (Fin 5) → ℝ) : Prop :=
  ContinuousOn ε domainSigma ∧ ∀ Θ ∈ domainSigma, 0 < ε Θ

theorem isPositiveContinuousGain_def (ε : EuclideanSpace ℝ (Fin 5) → ℝ) :
    IsPositiveContinuousGain ε = (ContinuousOn ε domainSigma ∧ ∀ Θ ∈ domainSigma, 0 < ε Θ) := rfl

@[simp, grind =] theorem isPositiveContinuousGain_iff {ε : EuclideanSpace ℝ (Fin 5) → ℝ} :
    IsPositiveContinuousGain ε ↔ ContinuousOn ε domainSigma ∧ ∀ Θ ∈ domainSigma, 0 < ε Θ :=
  Iff.rfl

theorem IsPositiveContinuousGain.continuousOn_domainD {ε : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε : IsPositiveContinuousGain ε) : ContinuousOn ε domainD :=
  hε.1.mono domainD_subset_domainSigma

theorem IsPositiveContinuousGain.pos_domainD {ε : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε : IsPositiveContinuousGain ε) {Θ : EuclideanSpace ℝ (Fin 5)} (hΘ : Θ ∈ domainD) :
    0 < ε Θ :=
  hε.2 Θ (domainD_subset_domainSigma hΘ)

/-- Inverse-optimal surge feedback `v*(Θ) = -ρ ε₁(Θ) (μ₁')⁻¹(ε₁(Θ) |ν₁(Θ)|) sgn(ν₁(Θ))`. -/
noncomputable def optimalSurgeLaw (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ : EReal) (μ₁ : ℝ → ℝ)
    (ε₁ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -Θ 0 * ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)

/-- Inverse-optimal pitch-rate feedback `q*(Θ) = -ε₂(Θ) (μ₂')⁻¹(ε₂(Θ) |ν₂(Θ)|) sgn(ν₂(Θ))`. -/
noncomputable def optimalPitchRateLaw (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₂ : EReal) (μ₂ : ℝ → ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -ε₂ Θ * optimalGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ)

/-- Regularized inverse-optimal yaw-rate feedback
`r̃*(Θ) = -ε₃(Θ) (μ₃')⁻¹(ε₃(Θ) |ν₃(Θ)|) sgn(ν₃(Θ))`. -/
noncomputable def optimalRegYawRateLaw (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₃ : EReal) (μ₃ : ℝ → ℝ)
    (ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -ε₃ Θ * optimalGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ)

/-- Physical inverse-optimal yaw-rate feedback `r*(Θ) = r̃*(Θ) cos θ`. -/
noncomputable def optimalYawRateLaw (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₃ : EReal) (μ₃ : ℝ → ℝ)
    (ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  inducedYawRateLaw (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) Θ

/-- Damping surge feedback `v(Θ) = -ρ ε₁(Θ) (ℓμ₁(ε₁(Θ)|ν₁(Θ)|) / (ε₁(Θ)|ν₁(Θ)|)) sgn(ν₁(Θ))`. -/
noncomputable def dampingSurgeLaw (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ : EReal) (μ₁ : ℝ → ℝ)
    (ε₁ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -Θ 0 * ε₁ Θ * dampingGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)

/-- Damping pitch-rate feedback `q(Θ)`. -/
noncomputable def dampingPitchRateLaw (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₂ : EReal) (μ₂ : ℝ → ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -ε₂ Θ * dampingGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ)

/-- Regularized damping yaw-rate feedback `r̃(Θ)`. -/
noncomputable def dampingRegYawRateLaw (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₃ : EReal) (μ₃ : ℝ → ℝ)
    (ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -ε₃ Θ * dampingGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ)

/-- Physical damping yaw-rate feedback `r(Θ) = r̃(Θ) cos θ`. -/
noncomputable def dampingYawRateLaw (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₃ : EReal) (μ₃ : ℝ → ℝ)
    (ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  inducedYawRateLaw (dampingRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) Θ

theorem optimalSurgeLaw_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ : EReal) (μ₁ : ℝ → ℝ)
    (ε₁ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ =
      -Θ 0 * ε₁ Θ * optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ) := rfl

theorem optimalPitchRateLaw_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₂ : EReal) (μ₂ : ℝ → ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ =
      -ε₂ Θ * optimalGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ) := rfl

theorem optimalRegYawRateLaw_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₃ : EReal) (μ₃ : ℝ → ℝ)
    (ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      -ε₃ Θ * optimalGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ) := rfl

theorem optimalYawRateLaw_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₃ : EReal) (μ₃ : ℝ → ℝ)
    (ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    optimalYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ * Real.cos (Θ 4) := rfl

theorem dampingSurgeLaw_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ : EReal) (μ₁ : ℝ → ℝ)
    (ε₁ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    dampingSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ =
      -Θ 0 * ε₁ Θ * dampingGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ) := rfl

theorem dampingPitchRateLaw_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₂ : EReal) (μ₂ : ℝ → ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    dampingPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ =
      -ε₂ Θ * dampingGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ) := rfl

theorem dampingRegYawRateLaw_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₃ : EReal) (μ₃ : ℝ → ℝ)
    (ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    dampingRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      -ε₃ Θ * dampingGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ) := rfl

theorem dampingYawRateLaw_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₃ : EReal) (μ₃ : ℝ → ℝ)
    (ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    dampingYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      dampingRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ * Real.cos (Θ 4) := rfl

/-- Running state cost `l(Θ) = ℓμ₁(ε₁ |ν₁|) + ℓμ₂(ε₂ |ν₂|) + ℓμ₃(ε₃ |ν₃|)` from Eq. (23). -/
noncomputable def runningCost (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ w₂ w₃ : EReal) (μ₁ μ₂ μ₃ : ℝ → ℝ)
    (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  legendreFenchel w₁ μ₁ (ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ|) +
    legendreFenchel w₂ μ₂ (ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ|) +
    legendreFenchel w₃ μ₃ (ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ|)

theorem runningCost_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ w₂ w₃ : EReal) (μ₁ μ₂ μ₃ : ℝ → ℝ)
    (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    runningCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ =
      legendreFenchel w₁ μ₁ (ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ|) +
        legendreFenchel w₂ μ₂ (ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ|) +
        legendreFenchel w₃ μ₃ (ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ|) := rfl

/-- Instantaneous integrand of Eq. (22) evaluated with regularized controls `(v, q, r̃)`:
`l(Θ) + μ₁(|v| / (ε₁ ρ)) + μ₂(|q| / ε₂) + μ₃(|r̃| / ε₃)`. -/
noncomputable def stageCost (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ w₂ w₃ : EReal) (μ₁ μ₂ μ₃ : ℝ → ℝ)
    (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin 5)) (v q rTilde : ℝ) : ℝ :=
  runningCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ +
    μ₁ (|v| / (ε₁ Θ * Θ 0)) + μ₂ (|q| / ε₂ Θ) + μ₃ (|rTilde| / ε₃ Θ)

theorem stageCost_def (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ w₂ w₃ : EReal) (μ₁ μ₂ μ₃ : ℝ → ℝ)
    (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin 5)) (v q rTilde : ℝ) :
    stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rTilde =
      runningCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ +
        μ₁ (|v| / (ε₁ Θ * Θ 0)) + μ₂ (|q| / ε₂ Θ) + μ₃ (|rTilde| / ε₃ Θ) := rfl

/-- Physical-yaw-rate form of `stageCost`, agreeing with `stageCost Θ v q (r / cos θ)` wherever
`cos θ ≠ 0`. -/
theorem stageCost_inducedYawRate {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ} {Θ : EuclideanSpace ℝ (Fin 5)}
    (hcos : Real.cos (Θ 4) ≠ 0) (v q rTilde : ℝ) :
    stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rTilde =
      runningCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ +
        μ₁ (|v| / (ε₁ Θ * Θ 0)) + μ₂ (|q| / ε₂ Θ) +
        μ₃ (|rTilde * Real.cos (Θ 4)| / (ε₃ Θ * |Real.cos (Θ 4)|)) := by
  have habs : |Real.cos (Θ 4)| ≠ 0 := abs_ne_zero.mpr hcos
  have hdiv : |rTilde * Real.cos (Θ 4)| / (ε₃ Θ * |Real.cos (Θ 4)|) = |rTilde| / ε₃ Θ := by
    rw [abs_mul]; field_simp [habs]
  rw [stageCost_def, hdiv]

/-- Admissible normalized control inputs along a trajectory on `[t₀, ∞)` inside `domainD`: each
scaled actuator norm `|v| / (ε₁ ρ)`, `|q| / ε₂`, `|r̃| / ε₃` lies in `[0, wᵢ)`. -/
def IsAdmissibleInput (w₁ w₂ w₃ : EReal) (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ)
    (t₀ : ℝ) (Θ : ℝ → EuclideanSpace ℝ (Fin 5)) (v q rTilde : ℝ → ℝ) : Prop :=
  (∀ t ≥ t₀, Θ t ∈ domainD) ∧
    (∀ t ≥ t₀, HasDerivWithinAt Θ
      (sphericalDriftlessField (Θ t) (v t / (Θ t 0)) (q t) (rTilde t)) (Ici t₀) t) ∧
    (∀ t ≥ t₀, ((|v t| / (ε₁ (Θ t) * (Θ t 0)) : ℝ) : EReal) < w₁) ∧
    (∀ t ≥ t₀, ((|q t| / ε₂ (Θ t) : ℝ) : EReal) < w₂) ∧
    (∀ t ≥ t₀, ((|rTilde t| / ε₃ (Θ t) : ℝ) : EReal) < w₃)

/-- Improper-integral value `J` on `[t₀, ∞)` of a running stage-cost curve. -/
def HasTotalCost (k₁ k₂ k₃ k₄ k₅ : ℝ) (w₁ w₂ w₃ : EReal) (μ₁ μ₂ μ₃ : ℝ → ℝ)
    (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (t₀ : ℝ)
    (Θ : ℝ → EuclideanSpace ℝ (Fin 5)) (v q rTilde : ℝ → ℝ) (J : ℝ) : Prop :=
  (∀ T ≥ t₀, IntervalIntegrable
    (fun t ↦ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t))
    volume t₀ T) ∧
    Tendsto (fun T : ℝ ↦ ∫ t in t₀..T,
      stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ (Θ t) (v t) (q t) (rTilde t))
      atTop (𝓝 J)

/-- Continuity of the optimal feedback laws `(v*, q*, r̃*, r*)` on `domainD`. -/
theorem continuousOn_optimalFeedback {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal}
    {μ₁ μ₂ μ₃ : ℝ → ℝ} (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : ContinuousOn ε₁ domainD) (hε₂ : ContinuousOn ε₂ domainD)
    (hε₃ : ContinuousOn ε₃ domainD) :
    ContinuousOn (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁) domainD ∧
      ContinuousOn (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂) domainD ∧
      ContinuousOn (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) domainD ∧
      ContinuousOn (optimalYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) domainD := by
  have hsub : domainD ⊆ openCylinderOmega :=
    domainD_subset_domainSigma.trans domainSigma_subset_openCylinderOmega
  have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hp0 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 0) domainD :=
    (PiLp.continuous_apply 2 _ (0 : Fin 5)).continuousOn
  have hp4 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 4) domainD :=
    (PiLp.continuous_apply 2 _ (4 : Fin 5)).continuousOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold optimalSurgeLaw
    exact (hp0.neg.mul hε₁).mul
      ((continuous_optimalGain hμ₁).comp_continuousOn (hε₁.mul hnu1))
  · unfold optimalPitchRateLaw
    exact hε₂.neg.mul ((continuous_optimalGain hμ₂).comp_continuousOn (hε₂.mul hnu2))
  · unfold optimalRegYawRateLaw
    exact hε₃.neg.mul ((continuous_optimalGain hμ₃).comp_continuousOn (hε₃.mul hnu3))
  · have heq : optimalYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ =
        fun Θ ↦ (-ε₃ Θ * optimalGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ)) * Real.cos (Θ 4) := by
      ext Θ; rw [optimalYawRateLaw_def, optimalRegYawRateLaw_def]
    rw [heq]
    exact (hε₃.neg.mul ((continuous_optimalGain hμ₃).comp_continuousOn (hε₃.mul hnu3))).mul
      (Real.continuous_cos.comp_continuousOn hp4)

/-- Continuity of the damping feedback laws `(v, q, r̃, r)` on `domainD`. -/
theorem continuousOn_dampingFeedback {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal}
    {μ₁ μ₂ μ₃ : ℝ → ℝ} (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hε₁ : ContinuousOn ε₁ domainD) (hε₂ : ContinuousOn ε₂ domainD)
    (hε₃ : ContinuousOn ε₃ domainD) :
    ContinuousOn (dampingSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁) domainD ∧
      ContinuousOn (dampingPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂) domainD ∧
      ContinuousOn (dampingRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) domainD ∧
      ContinuousOn (dampingYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃) domainD := by
  have hsub : domainD ⊆ openCylinderOmega :=
    domainD_subset_domainSigma.trans domainSigma_subset_openCylinderOmega
  have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hp0 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 0) domainD :=
    (PiLp.continuous_apply 2 _ (0 : Fin 5)).continuousOn
  have hp4 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 4) domainD :=
    (PiLp.continuous_apply 2 _ (4 : Fin 5)).continuousOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dampingSurgeLaw
    exact (hp0.neg.mul hε₁).mul
      ((continuous_dampingGain hμ₁).comp_continuousOn (hε₁.mul hnu1))
  · unfold dampingPitchRateLaw
    exact hε₂.neg.mul ((continuous_dampingGain hμ₂).comp_continuousOn (hε₂.mul hnu2))
  · unfold dampingRegYawRateLaw
    exact hε₃.neg.mul ((continuous_dampingGain hμ₃).comp_continuousOn (hε₃.mul hnu3))
  · have heq : dampingYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ =
        fun Θ ↦ (-ε₃ Θ * dampingGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ)) * Real.cos (Θ 4) := by
      ext Θ; rw [dampingYawRateLaw_def, dampingRegYawRateLaw_def]
    rw [heq]
    exact (hε₃.neg.mul ((continuous_dampingGain hμ₃).comp_continuousOn (hε₃.mul hnu3))).mul
      (Real.continuous_cos.comp_continuousOn hp4)

/-- Normalized feedback vector field on `domainD` for `(vLaw, qLaw, rTildeLaw)`. -/
noncomputable def closedLoopField (vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  sphericalDriftlessField Θ (vLaw Θ / Θ 0) (qLaw Θ) (rTildeLaw Θ)

theorem closedLoopField_def (vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin 5)) :
    closedLoopField vLaw qLaw rTildeLaw Θ =
      sphericalDriftlessField Θ (vLaw Θ / Θ 0) (qLaw Θ) (rTildeLaw Θ) := rfl

theorem continuousOn_closedLoopField {vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hv : ContinuousOn vLaw domainD) (hq : ContinuousOn qLaw domainD)
    (hr : ContinuousOn rTildeLaw domainD) :
    ContinuousOn (closedLoopField vLaw qLaw rTildeLaw) domainD := by
  have hg1 : ContinuousOn gBar1 domainD :=
    contDiffOn_gBar1.continuousOn.mono
      (domainD_subset_domainSigma.trans domainSigma_subset_openCylinderOmega)
  have hp0 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 0) domainD :=
    (PiLp.continuous_apply 2 _ (0 : Fin 5)).continuousOn
  have hu1 : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ vLaw Θ / Θ 0) domainD :=
    hv.div hp0 fun Θ hΘ ↦ hΘ.1.ne'
  have heq : closedLoopField vLaw qLaw rTildeLaw =
      fun Θ ↦ (vLaw Θ / Θ 0) • gBar1 Θ + qLaw Θ • g2Vec + rTildeLaw Θ • gBar3 := by
    ext Θ; rw [closedLoopField_def, sphericalDriftlessField_def]
  rw [heq]
  exact ((hu1.smul hg1).add (hq.smul continuousOn_const)).add (hr.smul continuousOn_const)

end FeedbackAndCost

/-! ## 2. Exact Lyapunov Derivative Identities Along Arbitrary and Closed-Loop Controls -/

section LyapunovDerivatives

/-- Exact derivative of `V ∘ Θ` along any differentiable curve in `openCylinderOmega` solving
`Θ̇ = ḡ₁(Θ) (v/ρ) + g₂ q + ḡ₃ r̃`. -/
theorem hasDerivWithinAt_sphericalCLF_of_driftless (k₁ k₂ k₃ k₄ k₅ : ℝ)
    {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} {I : Set ℝ} {t v q rTilde : ℝ}
    (hΩ : Θ t ∈ openCylinderOmega)
    (hΘ : HasDerivWithinAt Θ (sphericalDriftlessField (Θ t) (v / Θ t 0) q rTilde) I t) :
    HasDerivWithinAt (fun s ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ s))
      (nu1 k₁ k₂ k₃ k₄ k₅ (Θ t) * (v / Θ t 0) + nu2 k₁ k₂ k₃ k₄ k₅ (Θ t) * q +
        nu3 k₁ k₂ k₃ k₄ k₅ (Θ t) * rTilde) I t := by
  have hcomp := (hasFDerivAt_sphericalCLF k₁ k₂ k₃ k₄ k₅ hΩ).differentiableAt.hasFDerivAt
  have hchain := hcomp.comp_hasDerivWithinAt t hΘ
  refine hchain.congr_deriv ?_
  rw [sphericalDriftlessField_def, map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  change (v / Θ t 0) * lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) gBar1 (Θ t) +
      q * lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) (fun _ ↦ g2Vec) (Θ t) +
      rTilde * lieDerivV (sphericalCLF k₁ k₂ k₃ k₄ k₅) (fun _ ↦ gBar3) (Θ t) = _
  rw [← nu1_def, ← nu2_def, ← nu3_def]
  ring

/-- Closed-loop `V̇` identity along `dampingFeedback` (Eq. (28)):
`V̇ = -(ℓμ₁(ε₁|ν₁|) + ℓμ₂(ε₂|ν₂|) + ℓμ₃(ε₃|ν₃|))`. -/
theorem vdot_dampingFeedback {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ} {Θ : EuclideanSpace ℝ (Fin 5)}
    (hρ : Θ 0 ≠ 0) :
    nu1 k₁ k₂ k₃ k₄ k₅ Θ * (dampingSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0) +
      nu2 k₁ k₂ k₃ k₄ k₅ Θ * dampingPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ +
      nu3 k₁ k₂ k₃ k₄ k₅ Θ * dampingRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      -(legendreFenchel w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| +
        legendreFenchel w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| +
        legendreFenchel w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ|) := by
  have h1 : nu1 k₁ k₂ k₃ k₄ k₅ Θ *
      (dampingSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0) =
      -((ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ) * dampingGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)) := by
    rw [dampingSurgeLaw_def]; field_simp [hρ]
  have h2 : nu2 k₁ k₂ k₃ k₄ k₅ Θ * dampingPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ =
      -((ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ) * dampingGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ)) := by
    rw [dampingPitchRateLaw_def]; ring
  have h3 : nu3 k₁ k₂ k₃ k₄ k₅ Θ * dampingRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      -((ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ) * dampingGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ)) := by
    rw [dampingRegYawRateLaw_def]; ring
  rw [h1, h2, h3, mul_dampingGain, mul_dampingGain, mul_dampingGain]
  ring

/-- Closed-loop `V̇` identity along `optimalFeedback` (Eqs. (29)–(30)):
`V̇ = -Σ εᵢ|νᵢ| (μᵢ')⁻¹(εᵢ|νᵢ|) = -(l(Θ) + Σ μᵢ(|uᵢ| / εᵢ)) ≤ -l(Θ)` on `domainD`. -/
theorem vdot_optimalFeedback {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin 5)} (hρ : 0 < Θ 0)
    (hε₁ : 0 < ε₁ Θ) (hε₂ : 0 < ε₂ Θ) (hε₃ : 0 < ε₃ Θ) :
    let v := optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ
    let q := optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ
    let rT := optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ
    nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * rT =
      -(ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ| * invDerivPenalty w₁ μ₁ (ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ|) +
        ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ| * invDerivPenalty w₂ μ₂ (ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ|) +
        ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ| * invDerivPenalty w₃ μ₃ (ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ|)) ∧
      nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * rT =
      -stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rT ∧
      nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * rT ≤
      -runningCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ := by
  dsimp only
  have h1 : nu1 k₁ k₂ k₃ k₄ k₅ Θ *
      (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0) =
      -(|ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₁ μ₁ |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    have hmul : nu1 k₁ k₂ k₃ k₄ k₅ Θ *
        (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0) =
        -((ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₁ μ₁ (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ)) := by
      rw [optimalSurgeLaw_def]; field_simp [hρ.ne']
    rw [hmul, mul_optimalGain]
  have h2 : nu2 k₁ k₂ k₃ k₄ k₅ Θ * optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ =
      -(|ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₂ μ₂ |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    have hmul : nu2 k₁ k₂ k₃ k₄ k₅ Θ * optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ =
        -((ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₂ μ₂ (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ)) := by
      rw [optimalPitchRateLaw_def]; ring
    rw [hmul, mul_optimalGain]
  have h3 : nu3 k₁ k₂ k₃ k₄ k₅ Θ * optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      -(|ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ| *
        invDerivPenalty w₃ μ₃ |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    have hmul : nu3 k₁ k₂ k₃ k₄ k₅ Θ * optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
        -((ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ) *
          optimalGain w₃ μ₃ (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ)) := by
      rw [optimalRegYawRateLaw_def]; ring
    rw [hmul, mul_optimalGain]
  have ha1 : |ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ| = ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ| := by
    rw [abs_mul, abs_of_pos hε₁]
  have ha2 : |ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ| = ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ| := by
    rw [abs_mul, abs_of_pos hε₂]
  have ha3 : |ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ| = ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ| := by
    rw [abs_mul, abs_of_pos hε₃]
  have hsum :
      nu1 k₁ k₂ k₃ k₄ k₅ Θ * (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0) +
        nu2 k₁ k₂ k₃ k₄ k₅ Θ * optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      -(ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ| * invDerivPenalty w₁ μ₁ (ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ|) +
        ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ| * invDerivPenalty w₂ μ₂ (ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ|) +
        ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ| * invDerivPenalty w₃ μ₃ (ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ|)) := by
    rw [h1, h2, h3, ha1, ha2, ha3]; ring
  have hc1 := mul_invDerivPenalty_eq_legendreFenchel_add hμ₁
    (mul_nonneg hε₁.le (abs_nonneg (nu1 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hc2 := mul_invDerivPenalty_eq_legendreFenchel_add hμ₂
    (mul_nonneg hε₂.le (abs_nonneg (nu2 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hc3 := mul_invDerivPenalty_eq_legendreFenchel_add hμ₃
    (mul_nonneg hε₃.le (abs_nonneg (nu3 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hn1 : |optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ| / (ε₁ Θ * Θ 0) =
      invDerivPenalty w₁ μ₁ (ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    rw [optimalSurgeLaw_def, abs_mul, abs_mul, abs_neg, abs_of_pos hρ, abs_of_pos hε₁,
      abs_optimalGain hμ₁, ha1]
    field_simp [hε₁.ne', hρ.ne']
  have hn2 : |optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ| / ε₂ Θ =
      invDerivPenalty w₂ μ₂ (ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    rw [optimalPitchRateLaw_def, abs_mul, abs_neg, abs_of_pos hε₂, abs_optimalGain hμ₂, ha2]
    field_simp [hε₂.ne']
  have hn3 : |optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ| / ε₃ Θ =
      invDerivPenalty w₃ μ₃ (ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    rw [optimalRegYawRateLaw_def, abs_mul, abs_neg, abs_of_pos hε₃, abs_optimalGain hμ₃, ha3]
    field_simp [hε₃.ne']
  have hstage :
      nu1 k₁ k₂ k₃ k₄ k₅ Θ * (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ / Θ 0) +
        nu2 k₁ k₂ k₃ k₄ k₅ Θ * optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ =
      -stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ
        (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ)
        (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ)
        (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ) := by
    rw [hsum, stageCost_def, runningCost_def, hn1, hn2, hn3, hc1, hc2, hc3]; ring
  have hμ1_nn : 0 ≤ μ₁ (|optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ| / (ε₁ Θ * Θ 0)) := by
    rw [hn1]; exact hμ₁.isClassKInfOn.nonneg (hμ₁.invDerivPenalty_mem_penaltyDom _)
  have hμ2_nn : 0 ≤ μ₂ (|optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ| / ε₂ Θ) := by
    rw [hn2]; exact hμ₂.isClassKInfOn.nonneg (hμ₂.invDerivPenalty_mem_penaltyDom _)
  have hμ3_nn : 0 ≤ μ₃ (|optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ| / ε₃ Θ) := by
    rw [hn3]; exact hμ₃.isClassKInfOn.nonneg (hμ₃.invDerivPenalty_mem_penaltyDom _)
  refine ⟨hsum, hstage, ?_⟩
  rw [hstage, stageCost_def]
  linarith

/-- Instantaneous completion-of-squares lower bound for Eqs. (32)–(38):
`l(Θ) + μ₁(|v|/(ε₁ ρ)) + μ₂(|q|/ε₂) + μ₃(|r̃|/ε₃) ≥ -(ν₁(v/ρ) + ν₂ q + ν₃ r̃)`, with
equality iff `(v, q, r̃) = (v*, q*, r̃*)`. -/
theorem stageCost_ge_neg_vdot {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin 5)} (hρ : 0 < Θ 0)
    (hε₁ : 0 < ε₁ Θ) (hε₂ : 0 < ε₂ Θ) (hε₃ : 0 < ε₃ Θ) {v q rTilde : ℝ}
    (hv : ((|v| / (ε₁ Θ * Θ 0) : ℝ) : EReal) < w₁)
    (hq : ((|q| / ε₂ Θ : ℝ) : EReal) < w₂)
    (hr : ((|rTilde| / ε₃ Θ : ℝ) : EReal) < w₃) :
    -(nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde) ≤
      stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rTilde ∧
      (stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rTilde =
        -(nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
          nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde) ↔
        v = optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ ∧
        q = optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ ∧
        rTilde = optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ) := by
  let a₁ : ℝ := v / (ε₁ Θ * Θ 0)
  let a₂ : ℝ := q / ε₂ Θ
  let a₃ : ℝ := rTilde / ε₃ Θ
  let b₁ : ℝ := ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ
  let b₂ : ℝ := ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ
  let b₃ : ℝ := ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ
  have ha₁ : ((|a₁| : ℝ) : EReal) < w₁ := by
    rwa [show |a₁| = |v| / (ε₁ Θ * Θ 0) by rw [abs_div, abs_of_pos (mul_pos hε₁ hρ)]]
  have ha₂ : ((|a₂| : ℝ) : EReal) < w₂ := by
    rwa [show |a₂| = |q| / ε₂ Θ by rw [abs_div, abs_of_pos hε₂]]
  have ha₃ : ((|a₃| : ℝ) : EReal) < w₃ := by
    rwa [show |a₃| = |rTilde| / ε₃ Θ by rw [abs_div, abs_of_pos hε₃]]
  have hy₁ := legendreFenchel_add_penalty_add_mul_nonneg hμ₁ (b := b₁) ha₁
  have hy₂ := legendreFenchel_add_penalty_add_mul_nonneg hμ₂ (b := b₂) ha₂
  have hy₃ := legendreFenchel_add_penalty_add_mul_nonneg hμ₃ (b := b₃) ha₃
  have hsplit :
      stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rTilde +
        (nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
          nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde) =
      (legendreFenchel w₁ μ₁ |b₁| + μ₁ |a₁| + a₁ * b₁) +
        (legendreFenchel w₂ μ₂ |b₂| + μ₂ |a₂| + a₂ * b₂) +
        (legendreFenchel w₃ μ₃ |b₃| + μ₃ |a₃| + a₃ * b₃) := by
    have hab1 : |b₁| = ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ| := by rw [abs_mul, abs_of_pos hε₁]
    have hab2 : |b₂| = ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ| := by rw [abs_mul, abs_of_pos hε₂]
    have hab3 : |b₃| = ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ| := by rw [abs_mul, abs_of_pos hε₃]
    have haa1 : |a₁| = |v| / (ε₁ Θ * Θ 0) := by rw [abs_div, abs_of_pos (mul_pos hε₁ hρ)]
    have haa2 : |a₂| = |q| / ε₂ Θ := by rw [abs_div, abs_of_pos hε₂]
    have haa3 : |a₃| = |rTilde| / ε₃ Θ := by rw [abs_div, abs_of_pos hε₃]
    have hp1 : a₁ * b₁ = nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) := by
      dsimp [a₁, b₁]; field_simp [hε₁.ne', hρ.ne']
    have hp2 : a₂ * b₂ = nu2 k₁ k₂ k₃ k₄ k₅ Θ * q := by
      dsimp [a₂, b₂]; field_simp [hε₂.ne']
    have hp3 : a₃ * b₃ = nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde := by
      dsimp [a₃, b₃]; field_simp [hε₃.ne']
    rw [stageCost_def, runningCost_def, hab1, hab2, hab3, haa1, haa2, haa3, hp1, hp2, hp3]
    ring
  refine ⟨by linarith, ?_⟩
  have hsum_zero :
      stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rTilde =
        -(nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
          nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde) ↔
      (legendreFenchel w₁ μ₁ |b₁| + μ₁ |a₁| + a₁ * b₁ = 0 ∧
        legendreFenchel w₂ μ₂ |b₂| + μ₂ |a₂| + a₂ * b₂ = 0 ∧
        legendreFenchel w₃ μ₃ |b₃| + μ₃ |a₃| + a₃ * b₃ = 0) := by
    constructor
    · intro h
      have h0 : (legendreFenchel w₁ μ₁ |b₁| + μ₁ |a₁| + a₁ * b₁) +
          (legendreFenchel w₂ μ₂ |b₂| + μ₂ |a₂| + a₂ * b₂) +
          (legendreFenchel w₃ μ₃ |b₃| + μ₃ |a₃| + a₃ * b₃) = 0 := by linarith
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; linarith
  rw [hsum_zero,
    legendreFenchel_add_penalty_add_mul_eq_zero_iff hμ₁ (b := b₁) ha₁,
    legendreFenchel_add_penalty_add_mul_eq_zero_iff hμ₂ (b := b₂) ha₂,
    legendreFenchel_add_penalty_add_mul_eq_zero_iff hμ₃ (b := b₃) ha₃]
  have hv_iff : a₁ = -optimalGain w₁ μ₁ b₁ ↔
      v = optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w₁ μ₁ ε₁ Θ := by
    rw [optimalSurgeLaw_def]
    have hne : ε₁ Θ * Θ 0 ≠ 0 := (mul_pos hε₁ hρ).ne'
    dsimp [a₁, b₁]
    rw [div_eq_iff hne]
    constructor <;> intro h <;> linarith
  have hq_iff : a₂ = -optimalGain w₂ μ₂ b₂ ↔
      q = optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w₂ μ₂ ε₂ Θ := by
    rw [optimalPitchRateLaw_def]
    dsimp [a₂, b₂]
    rw [div_eq_iff hε₂.ne']
    constructor <;> intro h <;> linarith
  have hr_iff : a₃ = -optimalGain w₃ μ₃ b₃ ↔
      rTilde = optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w₃ μ₃ ε₃ Θ := by
    rw [optimalRegYawRateLaw_def]
    dsimp [a₃, b₃]
    rw [div_eq_iff hε₃.ne']
    constructor <;> intro h <;> linarith
  rw [hv_iff, hq_iff, hr_iff]

/-- Nonnegativity of `stageCost` on admissible triples in `domainD`. -/
theorem stageCost_nonneg {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin 5)} (hρ : 0 < Θ 0)
    (hε₁ : 0 < ε₁ Θ) (hε₂ : 0 < ε₂ Θ) (hε₃ : 0 < ε₃ Θ) {v q rTilde : ℝ}
    (hv : ((|v| / (ε₁ Θ * Θ 0) : ℝ) : EReal) < w₁)
    (hq : ((|q| / ε₂ Θ : ℝ) : EReal) < w₂)
    (hr : ((|rTilde| / ε₃ Θ : ℝ) : EReal) < w₃) :
    0 ≤ stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rTilde := by
  rw [stageCost_def, runningCost_def]
  have hl1 := legendreFenchel_nonneg hμ₁ (mul_nonneg hε₁.le (abs_nonneg (nu1 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hl2 := legendreFenchel_nonneg hμ₂ (mul_nonneg hε₂.le (abs_nonneg (nu2 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hl3 := legendreFenchel_nonneg hμ₃ (mul_nonneg hε₃.le (abs_nonneg (nu3 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hm1 := hμ₁.isClassKInfOn.nonneg ⟨div_nonneg (abs_nonneg v) (mul_pos hε₁ hρ).le, hv⟩
  have hm2 := hμ₂.isClassKInfOn.nonneg ⟨div_nonneg (abs_nonneg q) hε₂.le, hq⟩
  have hm3 := hμ₃.isClassKInfOn.nonneg ⟨div_nonneg (abs_nonneg rTilde) hε₃.le, hr⟩
  linarith

/-- Pointwise bound `|V̇(Θ)| ≤ stageCost(Θ, v, q, r̃)` for every admissible input triple in
`domainD` (by the nonnegative generalized Young inequality). -/
theorem abs_vdot_le_stageCost {k₁ k₂ k₃ k₄ k₅ : ℝ} {w₁ w₂ w₃ : EReal} {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (hμ₁ : IsAdmissiblePenalty w₁ μ₁) (hμ₂ : IsAdmissiblePenalty w₂ μ₂)
    (hμ₃ : IsAdmissiblePenalty w₃ μ₃) {ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ}
    {Θ : EuclideanSpace ℝ (Fin 5)} (hρ : 0 < Θ 0)
    (hε₁ : 0 < ε₁ Θ) (hε₂ : 0 < ε₂ Θ) (hε₃ : 0 < ε₃ Θ) {v q rTilde : ℝ}
    (hv : ((|v| / (ε₁ Θ * Θ 0) : ℝ) : EReal) < w₁)
    (hq : ((|q| / ε₂ Θ : ℝ) : EReal) < w₂)
    (hr : ((|rTilde| / ε₃ Θ : ℝ) : EReal) < w₃) :
    |nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde| ≤
      stageCost k₁ k₂ k₃ k₄ k₅ w₁ w₂ w₃ μ₁ μ₂ μ₃ ε₁ ε₂ ε₃ Θ v q rTilde := by
  have hy1 := legendreFenchel_young_nonneg hμ₁ ⟨div_nonneg (abs_nonneg v) (mul_pos hε₁ hρ).le, hv⟩
    (mul_nonneg hε₁.le (abs_nonneg (nu1 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hy2 := legendreFenchel_young_nonneg hμ₂ ⟨div_nonneg (abs_nonneg q) hε₂.le, hq⟩
    (mul_nonneg hε₂.le (abs_nonneg (nu2 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hy3 := legendreFenchel_young_nonneg hμ₃ ⟨div_nonneg (abs_nonneg rTilde) hε₃.le, hr⟩
    (mul_nonneg hε₃.le (abs_nonneg (nu3 k₁ k₂ k₃ k₄ k₅ Θ)))
  have hp1 : |nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0)| =
      (|v| / (ε₁ Θ * Θ 0)) * (ε₁ Θ * |nu1 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    rw [abs_mul, abs_div, abs_of_pos hρ]
    field_simp [hε₁.ne', hρ.ne']
  have hp2 : |nu2 k₁ k₂ k₃ k₄ k₅ Θ * q| =
      (|q| / ε₂ Θ) * (ε₂ Θ * |nu2 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    rw [abs_mul]
    field_simp [hε₂.ne']
  have hp3 : |nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde| =
      (|rTilde| / ε₃ Θ) * (ε₃ Θ * |nu3 k₁ k₂ k₃ k₄ k₅ Θ|) := by
    rw [abs_mul]
    field_simp [hε₃.ne']
  have h1 : |nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q +
      nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde| ≤
      |nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q| +
        |nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTilde| := abs_add_le _ _
  have h2 : |nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * q| ≤
      |nu1 k₁ k₂ k₃ k₄ k₅ Θ * (v / Θ 0)| + |nu2 k₁ k₂ k₃ k₄ k₅ Θ * q| := abs_add_le _ _
  rw [stageCost_def, runningCost_def]
  linarith [hp1, hp2, hp3, h1, h2]

end LyapunovDerivatives

/-! ## 3. Global Forward Existence, `domainD`-Invariance, and `IsGASOnD` (Cauchy–Peano) -/

section GlobalExistenceAndGAS

private lemma exp_sub_mul_antitone_lower {ρ v_rate : ℝ → ℝ} {t₀ T C : ℝ} (_ht₀T : t₀ ≤ T)
    (hρ_pos : ∀ t ∈ Icc t₀ T, 0 < ρ t)
    (hρ_cont : ContinuousOn ρ (Icc t₀ T))
    (hρ_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt ρ (ρ t * -v_rate t) (Ici t) t)
    (hv_le : ∀ t ∈ Ico t₀ T, v_rate t ≤ C) :
    ∀ t ∈ Icc t₀ T, ρ t₀ * Real.exp (-C * (t - t₀)) ≤ ρ t := by
  intro t ht
  let ψ : ℝ → ℝ := fun s ↦ -ρ s * Real.exp (C * (s - t₀))
  have hψ_cont : ContinuousOn ψ (Icc t₀ T) :=
    (hρ_cont.neg).mul
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
  have hψ_deriv : ∀ s ∈ Ico t₀ T,
      HasDerivWithinAt ψ
        (-((ρ s * -v_rate s) * Real.exp (C * (s - t₀)) +
            ρ s * (C * Real.exp (C * (s - t₀))))) (Ici s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (C * (u - t₀))) (C * Real.exp (C * (s - t₀)))
        (Ici s) s := by
      have hlin : HasDerivAt (fun u ↦ C * (u - t₀)) C s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul C
      convert hlin.exp.hasDerivWithinAt using 1
      ring
    have hprod := ((hρ_deriv s hs).mul hexp).neg
    refine hprod.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) (by simp [ψ])
    simp only [Pi.neg_apply, Pi.mul_apply, ψ]
    ring
  have hψ_anti : AntitoneOn ψ (Icc t₀ t) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc t₀ t)
      (hψ_cont.mono (Icc_subset_Icc_right ht.2)) (countable_singleton t) fun s hs ↦ by
      have hne : s ≠ t := fun hst ↦ hs.2 (by simp [hst])
      have hslt : s < t := lt_of_le_of_ne hs.1.2 hne
      have hsT : s ∈ Ico t₀ T := ⟨hs.1.1, hslt.trans_le ht.2⟩
      have hd := (hψ_deriv s hsT).mono Set.Ioi_subset_Ici_self
      rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp hd).2]
      apply EReal.coe_le_coe_iff.mpr
      have hexp_pos : 0 < Real.exp (C * (s - t₀)) := Real.exp_pos _
      have hρs_pos : 0 < ρ s := hρ_pos s (Ico_subset_Icc_self hsT)
      have hle : v_rate s ≤ C := hv_le s hsT
      have hmul : 0 ≤ ρ s * Real.exp (C * (s - t₀)) * (C - v_rate s) :=
        mul_nonneg (mul_nonneg hρs_pos.le hexp_pos.le) (sub_nonneg.mpr hle)
      linarith
  have hψ_le : ψ t ≤ ψ t₀ := hψ_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  dsimp only [ψ] at hψ_le
  have hsub : t₀ - t₀ = 0 := sub_self t₀
  rw [hsub, mul_zero, Real.exp_zero, mul_one] at hψ_le
  have hexp_pos : 0 < Real.exp (C * (t - t₀)) := Real.exp_pos _
  have h1 : ρ t₀ ≤ ρ t * Real.exp (C * (t - t₀)) := by linarith
  have heq : Real.exp (-C * (t - t₀)) = (Real.exp (C * (t - t₀)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [heq, mul_inv_le_iff₀ hexp_pos]
  exact h1

/-- **Radial positivity bound on `domainD`**: along any solution on `[t₀, T]` inside `domainD`
whose normalized surge rate satisfies `|v(Θ t) / ρ(t)| ≤ 2 * C`, one has
`ρ(t) ≥ ρ(t₀) exp (-4 C (t - t₀))`. Thus `ρ(t)` cannot approach `0` in finite time. -/
theorem rho_lower_bound_of_bounded_surge {vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ}
    {t₀ T C : ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} (ht₀T : t₀ ≤ T) (_hC : 0 ≤ C)
    (hdom : ∀ t ∈ Icc t₀ T, Θ t ∈ domainD)
    (hderiv : ∀ t ∈ Icc t₀ T, HasDerivWithinAt Θ (closedLoopField vLaw qLaw rTildeLaw (Θ t))
      (Icc t₀ T) t)
    (hbound : ∀ t ∈ Icc t₀ T, |vLaw (Θ t) / Θ t 0| ≤ 2 * C) :
    ∀ t ∈ Icc t₀ T, Θ t₀ 0 * Real.exp (-(4 * C) * (t - t₀)) ≤ Θ t 0 := by
  let ρ : ℝ → ℝ := fun t ↦ Θ t 0
  let v_rate : ℝ → ℝ := fun t ↦
    (vLaw (Θ t) / Θ t 0) * (Real.sin (Θ t 4) * Real.sin (Θ t 3) -
      Real.cos (Θ t 4) * Real.cos (Θ t 3) * Real.cos (Θ t 2))
  have hρ_cont : ContinuousOn ρ (Icc t₀ T) := fun t ht ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).continuous.continuousAt.comp_continuousWithinAt
      (hderiv t ht).continuousWithinAt)
  have hρ_deriv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt ρ (ρ t * -(-v_rate t)) (Ici t) t := by
    intro t ht
    have htIcc := Ico_subset_Icc_self ht
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hderiv t htIcc).mono (Icc_subset_Icc_left ht.1))
    have hm : Icc t T ∈ 𝓝[Ici t] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    have h0' := h0.mono_of_mem_nhdsWithin hm
    refine h0'.congr_deriv ?_
    change (closedLoopField vLaw qLaw rTildeLaw (Θ t)) 0 = ρ t * -(-v_rate t)
    rw [closedLoopField_def, sphericalDriftlessField_apply_0, gBar1_apply_0]
    dsimp only [ρ, v_rate]
    ring
  have hv_le : ∀ t ∈ Ico t₀ T, -v_rate t ≤ 4 * C := by
    intro t ht
    have htIcc := Ico_subset_Icc_self ht
    have htrig : |Real.sin (Θ t 4) * Real.sin (Θ t 3) -
        Real.cos (Θ t 4) * Real.cos (Θ t 3) * Real.cos (Θ t 2)| ≤ 2 := by
      have h1 : |Real.sin (Θ t 4) * Real.sin (Θ t 3)| ≤ 1 := by
        rw [abs_mul]
        calc |Real.sin (Θ t 4)| * |Real.sin (Θ t 3)| ≤ 1 * 1 :=
              mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
                (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have h2 : |Real.cos (Θ t 4) * Real.cos (Θ t 3) * Real.cos (Θ t 2)| ≤ 1 := by
        rw [abs_mul, abs_mul]
        have h12 : |Real.cos (Θ t 4)| * |Real.cos (Θ t 3)| ≤ 1 := by
          calc |Real.cos (Θ t 4)| * |Real.cos (Θ t 3)| ≤ 1 * 1 :=
                mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                  (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc |Real.cos (Θ t 4)| * |Real.cos (Θ t 3)| * |Real.cos (Θ t 2)| ≤ 1 * 1 :=
              mul_le_mul h12 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact (abs_sub _ _).trans (by linarith)
    have habs : |-v_rate t| ≤ 4 * C := by
      rw [abs_neg]
      dsimp [v_rate]
      rw [abs_mul]
      calc |vLaw (Θ t) / Θ t 0| * |Real.sin (Θ t 4) * Real.sin (Θ t 3) -
            Real.cos (Θ t 4) * Real.cos (Θ t 3) * Real.cos (Θ t 2)|
          ≤ (2 * C) * 2 := mul_le_mul (hbound t htIcc) htrig (abs_nonneg _) (by positivity)
        _ = 4 * C := by ring
    exact (le_abs_self _).trans habs
  have hres := exp_sub_mul_antitone_lower ht₀T (fun t ht ↦ (hdom t ht).1) hρ_cont
    (fun t ht ↦ by simpa only [neg_neg] using hρ_deriv t ht) hv_le
  intro t ht
  simpa only [neg_mul] using hres t ht

/-- On `[t₀, ∞)`, a continuous vector field on `domainD` whose trajectories keep `V` nonincreasing
and whose normalized surge `|vLaw Θ / Θ 0|` is bounded on each compact `V`-sublevel inside
`domainSigma` admits a global forward closed-loop trajectory inside `domainD` from every
initial state `Θ₀ ∈ domainD`. -/
theorem exists_closedLoopTrajectoryFrom_of_lyapunov
    {k₁ k₂ k₃ k₄ k₅ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hk₅ : 0 < k₅) {vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hv_cont : ContinuousOn vLaw domainD) (hq_cont : ContinuousOn qLaw domainD)
    (hr_cont : ContinuousOn rTildeLaw domainD)
    (hsurge_bdd : ∀ c ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ Θ ∈ domainD,
      sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c → |vLaw Θ / Θ 0| ≤ B)
    (hvdot_nonpos : ∀ Θ ∈ domainD,
      nu1 k₁ k₂ k₃ k₄ k₅ Θ * (vLaw Θ / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * qLaw Θ +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTildeLaw Θ ≤ 0) :
    ∀ t₀ : ℝ, ∀ Θ₀ ∈ domainD, ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 5),
      Θ t₀ = Θ₀ ∧ IsClosedLoopTrajectoryFrom vLaw qLaw rTildeLaw t₀ Θ := by
  classical
  let F := closedLoopField vLaw qLaw rTildeLaw
  have hF_cont : ContinuousOn F domainD := continuousOn_closedLoopField hv_cont hq_cont hr_cont
  have hV_nonneg : ∀ Θ : EuclideanSpace ℝ (Fin 5), 0 ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ := fun Θ ↦ by
    rw [sphericalCLF_def]; positivity
  have hstep_from : ∀ (c ρ_min : ℝ), 0 ≤ c → 0 < ρ_min →
      ∃ δ > (0 : ℝ), ∀ Θ₁ ∈ domainD, sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ₁ ≤ c → ρ_min ≤ Θ₁ 0 →
        ∀ a : ℝ, ∃ x : ℝ → EuclideanSpace ℝ (Fin 5),
          x a = Θ₁ ∧ (∀ t ∈ Icc a (a + δ), x t ∈ domainD) ∧
          (∀ t ∈ Icc a (a + δ), HasDerivWithinAt x (F (x t)) (Icc a (a + δ)) t) ∧
          (∀ t ∈ Icc a (a + δ),
            sphericalCLF k₁ k₂ k₃ k₄ k₅ (x t) ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ₁) := by
    intro c ρ_min hc hρ_min
    let rρ : ℝ := ρ_min / 2
    have hrρ_pos : 0 < rρ := half_pos hρ_min
    let K_tight : Set (EuclideanSpace ℝ (Fin 5)) :=
      {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c + 1 ∧ rρ ≤ Θ 0}
    have hV_sub : IsCompact {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c + 1} :=
      isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ (c + 1)
    have hK_comp : IsCompact K_tight := by
      refine hV_sub.of_isClosed_subset ?_ fun _ h ↦ ⟨h.1, h.2.1⟩
      have heq : K_tight = {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c + 1} ∩
          (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 0) ⁻¹' Ici rρ := by
        ext Θ; exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2⟩⟩
      rw [heq]
      exact hV_sub.isClosed.inter (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ (0 : Fin 5)))
    have hK_sub_D : K_tight ⊆ domainD := fun Θ h ↦ ⟨hrρ_pos.trans_le h.2.2, h.1.2⟩
    rcases K_tight.eq_empty_or_nonempty with hemp | hK_ne
    · refine ⟨1, zero_lt_one, fun Θ₁ hΘ₁ hV hρ a ↦ ?_⟩
      exfalso
      have hmem : Θ₁ ∈ K_tight :=
        ⟨domainD_subset_domainSigma hΘ₁, by linarith, by dsimp [rρ]; linarith⟩
      rw [hemp] at hmem
      exact hmem
    · obtain ⟨M, hM_mem, hM_max⟩ :=
        hK_comp.exists_isMaxOn hK_ne (continuous_norm.comp_continuousOn (hF_cont.mono hK_sub_D))
      let L : ℝ := ‖F M‖ + 1
      have hL_pos : 0 < L := by positivity
      let K₀ : Set (EuclideanSpace ℝ (Fin 5)) :=
        {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c ∧ ρ_min ≤ Θ 0}
      have hK₀_comp : IsCompact K₀ := by
        have hVc := isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ c
        refine hVc.of_isClosed_subset ?_ fun _ h ↦ ⟨h.1, h.2.1⟩
        have heq : K₀ = {Θ ∈ domainSigma | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c} ∩
            (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 0) ⁻¹' Ici ρ_min := by
          ext Θ; exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2⟩⟩
        rw [heq]
        exact hVc.isClosed.inter (isClosed_Ici.preimage (PiLp.continuous_apply 2 _ (0 : Fin 5)))
      have hK₀_sub_int : K₀ ⊆ interior K_tight := by
        let U_open : Set (EuclideanSpace ℝ (Fin 5)) :=
          {Θ ∈ openCylinderOmega | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ < c + 1} ∩
            (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ 0) ⁻¹' Ioi rρ
        have hopen : IsOpen U_open := by
          have hVcont : ContinuousOn (sphericalCLF k₁ k₂ k₃ k₄ k₅) openCylinderOmega :=
            (contDiffOn_sphericalCLF k₁ k₂ k₃ k₄ k₅).continuousOn
          have h1 : IsOpen {Θ ∈ openCylinderOmega | sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ < c + 1} :=
            hVcont.isOpen_inter_preimage isOpen_openCylinderOmega isOpen_Iio
          exact h1.inter (isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ (0 : Fin 5)))
        have hsub : U_open ⊆ K_tight := fun Θ h ↦
          ⟨⟨by linarith [show rρ < Θ 0 from h.2], h.1.1⟩,
            (show sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ < c + 1 from h.1.2).le,
            (show rρ < Θ 0 from h.2).le⟩
        intro Θ hΘ
        exact interior_mono hsub (hopen.interior_eq.symm ▸
          ⟨⟨domainSigma_subset_openCylinderOmega hΘ.1, by linarith [hΘ.2.1]⟩,
            by dsimp [rρ]; exact lt_of_lt_of_le (half_lt_self hρ_min) hΘ.2.2⟩)
      have hcov : ∀ Θ ∈ K₀, ∃ r > (0 : ℝ), closedBall Θ r ⊆ K_tight := fun Θ hΘ ↦ by
        have hnhds : K_tight ∈ 𝓝 Θ := mem_interior_iff_mem_nhds.mp (hK₀_sub_int hΘ)
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
        exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hball⟩
      rcases K₀.eq_empty_or_nonempty with hK₀_emp | _
      · refine ⟨1, zero_lt_one, fun Θ₁ hΘ₁ hV hρ a ↦ ?_⟩
        exfalso
        have hmem : Θ₁ ∈ K₀ := ⟨domainD_subset_domainSigma hΘ₁, hV, hρ⟩
        rw [hK₀_emp] at hmem; exact hmem
      · choose rad hrad_pos hrad_sub using hcov
        have hK₀_cov : K₀ ⊆ ⋃ Θ : K₀, ball Θ.1 (rad Θ.1 Θ.2 / 2) := fun Θ hΘ ↦
          mem_iUnion.mpr ⟨⟨Θ, hΘ⟩, mem_ball_self (half_pos (hrad_pos Θ hΘ))⟩
        obtain ⟨s, hs_cov⟩ := hK₀_comp.elim_finite_subcover
          (fun Θ : K₀ ↦ ball Θ.1 (rad Θ.1 Θ.2 / 2))
          (fun _ ↦ isOpen_ball) hK₀_cov
        let r₀ : ℝ := if hne : s.Nonempty then
          s.inf' hne (fun Θ ↦ rad Θ.1 Θ.2 / 2) else 1
        have hr₀_pos : 0 < r₀ := by
          dsimp only [r₀]
          split_ifs with hne
          · rw [Finset.lt_inf'_iff]
            exact fun Θ _ ↦ half_pos (hrad_pos Θ.1 Θ.2)
          · exact zero_lt_one
        let δ : ℝ := r₀ / L
        have hδ_pos : 0 < δ := div_pos hr₀_pos hL_pos
        refine ⟨δ, hδ_pos, fun Θ₁ hΘ₁ hV₁ hρ₁ a ↦ ?_⟩
        have hΘ₁_K₀ : Θ₁ ∈ K₀ := ⟨domainD_subset_domainSigma hΘ₁, hV₁, hρ₁⟩
        obtain ⟨Θs, hΘs_s, hΘ₁_ball⟩ := mem_iUnion₂.mp (hs_cov hΘ₁_K₀)
        have hne : s.Nonempty := ⟨Θs, hΘs_s⟩
        have hr₀_le : r₀ ≤ rad Θs.1 Θs.2 / 2 := by
          dsimp only [r₀]
          split_ifs
          exact Finset.inf'_le _ hΘs_s
        have hball_sub : closedBall Θ₁ r₀ ⊆ K_tight := by
          refine (closedBall_subset_closedBall' ?_).trans (hrad_sub Θs.1 Θs.2)
          have hdist : dist Θ₁ Θs.1 < rad Θs.1 Θs.2 / 2 := mem_ball.mp hΘ₁_ball
          linarith
        have hf_cont :
            ContinuousOn (Function.uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin 5)) ↦ F x)
              (Icc a (a + δ) ×ˢ closedBall Θ₁ r₀) :=
          (hF_cont.mono (hball_sub.trans hK_sub_D)).comp continuousOn_snd fun _ hp ↦ hp.2
        have hf_bound : ∀ t ∈ Icc a (a + δ), ∀ x ∈ closedBall Θ₁ r₀, ‖F x‖ ≤ L := fun _ _ x hx ↦ by
          have hx_K : x ∈ K_tight := hball_sub hx
          have hle : ‖F x‖ ≤ ‖F M‖ := hM_max hx_K
          dsimp [L]; linarith [hle]
        have ha_mem : a ∈ Icc a (a + δ) := ⟨le_rfl, by linarith⟩
        have hmul : L * max ((a + δ) - a) (a - a) ≤ r₀ := by
          have hmax : max ((a + δ) - a) (a - a) = δ := by
            rw [show a + δ - a = δ by ring, sub_self, max_eq_left hδ_pos.le]
          rw [hmax]
          dsimp [δ]
          rw [mul_div_cancel₀ r₀ hL_pos.ne']
        obtain ⟨α, _, hα_a, hα_ball, hα_deriv⟩ :=
          ODE.exists_isIntegralCurveOn_Icc_of_continuousOn ha_mem hr₀_pos.le hL_pos.le hmul
            hf_cont hf_bound
        have hα_dom : ∀ t ∈ Icc a (a + δ), α t ∈ domainD := fun t ht ↦
          hK_sub_D (hball_sub (hα_ball t ht))
        have hV_anti : AntitoneOn (fun t ↦ sphericalCLF k₁ k₂ k₃ k₄ k₅ (α t)) (Icc a (a + δ)) := by
          refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc a (a + δ))
            ((contDiffOn_sphericalCLF k₁ k₂ k₃ k₄ k₅).continuousOn.comp
              (fun t ht ↦ (hα_deriv t ht).continuousWithinAt)
              fun t ht ↦ domainSigma_subset_openCylinderOmega
                (domainD_subset_domainSigma (hα_dom t ht)))
            (countable_singleton (a + δ)) fun t ht ↦ ?_
          have hne : t ≠ a + δ := fun hta ↦ ht.2 (by simp [hta])
          have ht_lt : t < a + δ := lt_of_le_of_ne ht.1.2 hne
          have hm : Icc a (a + δ) ∈ 𝓝[Ici t] t :=
            mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht_lt))
              fun _ hs ↦ ⟨ht.1.1.trans hs.1, hs.2.le⟩
          have hd_V := hasDerivWithinAt_sphericalCLF_of_driftless k₁ k₂ k₃ k₄ k₅
            (domainSigma_subset_openCylinderOmega (domainD_subset_domainSigma (hα_dom t ht.1)))
            ((hα_deriv t ht.1).mono_of_mem_nhdsWithin hm)
          rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd_V.mono Set.Ioi_subset_Ici_self)).2]
          exact EReal.coe_le_coe_iff.mpr (hvdot_nonpos (α t) (hα_dom t ht.1))
        refine ⟨α, hα_a, hα_dom, hα_deriv, fun t ht ↦ ?_⟩
        rw [← hα_a]
        exact hV_anti ⟨le_rfl, by linarith⟩ ht ht.1
  have hglobal_step : ∀ (t₀ : ℝ) (Θ₀ : EuclideanSpace ℝ (Fin 5)), Θ₀ ∈ domainD →
      ∀ N : ℕ, ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 5),
        Θ t₀ = Θ₀ ∧ (∀ t ∈ Icc t₀ (t₀ + (N : ℝ)), Θ t ∈ domainD) ∧
        (∀ t ∈ Icc t₀ (t₀ + (N : ℝ)),
          HasDerivWithinAt Θ (F (Θ t)) (Icc t₀ (t₀ + (N : ℝ))) t) ∧
        (∀ t ∈ Icc t₀ (t₀ + (N : ℝ)),
          sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t) ≤ sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ₀) := by
    intro t₀ Θ₀ hΘ₀ N
    let c₀ : ℝ := sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ₀
    have hc₀ : 0 ≤ c₀ := hV_nonneg Θ₀
    obtain ⟨B, hB, hB_le⟩ := hsurge_bdd c₀ hc₀
    let C : ℝ := B / 2
    have hC : 0 ≤ C := div_nonneg hB (by norm_num)
    let ρ_floor : ℝ := Θ₀ 0 * Real.exp (-(4 * C) * (N : ℝ))
    have hρ_floor : 0 < ρ_floor := mul_pos hΘ₀.1 (Real.exp_pos _)
    obtain ⟨δ, hδ, hstep⟩ := hstep_from c₀ ρ_floor hc₀ hρ_floor
    have hind : ∀ m : ℕ, ∀ T : ℝ, 0 ≤ T → T ≤ (N : ℝ) → T ≤ (m : ℝ) * δ →
        ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 5),
          Θ t₀ = Θ₀ ∧ (∀ t ∈ Icc t₀ (t₀ + T), Θ t ∈ domainD) ∧
          (∀ t ∈ Icc t₀ (t₀ + T), HasDerivWithinAt Θ (F (Θ t)) (Icc t₀ (t₀ + T)) t) ∧
          (∀ t ∈ Icc t₀ (t₀ + T), sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t) ≤ c₀) := by
      intro m
      induction m with
      | zero =>
        intro T hT0 _ hTm
        have hTeq : T = 0 := by
          have hz : ((0 : ℕ) : ℝ) * δ = 0 := by simp
          linarith
        subst hTeq
        refine ⟨fun _ ↦ Θ₀, rfl, fun t ht ↦ ?_, fun t ht ↦ ?_, fun _ _ ↦ le_rfl⟩
        · have heq : t = t₀ := by linarith [ht.1, ht.2]
          subst heq; exact hΘ₀
        · have heq : t = t₀ := by linarith [ht.1, ht.2]
          subst heq
          rw [add_zero, Icc_self, ← hasDerivWithinAt_sdiff_singleton, Set.sdiff_self]
          exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)
      | succ m ih =>
        intro T hT0 hTN hTm
        by_cases hT_le : T ≤ (m : ℝ) * δ
        · exact ih T hT0 hTN hT_le
        · push Not at hT_le
          let T₁ : ℝ := (m : ℝ) * δ
          have hT₁0 : 0 ≤ T₁ := mul_nonneg (Nat.cast_nonneg m) hδ.le
          have hT₁N : T₁ ≤ (N : ℝ) := hT_le.le.trans hTN
          obtain ⟨Θ₁, hΘ₁_t₀, hΘ₁_dom, hΘ₁_deriv, hΘ₁_V⟩ := ih T₁ hT₁0 hT₁N le_rfl
          have hΘ₁_end_dom : Θ₁ (t₀ + T₁) ∈ domainD := hΘ₁_dom _ ⟨by linarith, le_rfl⟩
          have hΘ₁_end_V : sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ₁ (t₀ + T₁)) ≤ c₀ :=
            hΘ₁_V _ ⟨by linarith, le_rfl⟩
          have hρ_end : ρ_floor ≤ Θ₁ (t₀ + T₁) 0 := by
            have hrb := rho_lower_bound_of_bounded_surge (vLaw := vLaw) (qLaw := qLaw)
              (rTildeLaw := rTildeLaw) (t₀ := t₀) (T := t₀ + T₁) (C := C)
              (by linarith) hC hΘ₁_dom hΘ₁_deriv
              (fun t ht ↦ by
                have h2C : 2 * C = B := by dsimp [C]; ring
                rw [h2C]
                exact hB_le (Θ₁ t) (hΘ₁_dom t ht) (hΘ₁_V t ht))
              (t₀ + T₁) ⟨by linarith, le_rfl⟩
            rw [hΘ₁_t₀, add_sub_cancel_left] at hrb
            have hexp_le : Real.exp (-(4 * C) * (N : ℝ)) ≤ Real.exp (-(4 * C) * T₁) := by
              apply Real.exp_le_exp.mpr
              nlinarith [hC, hT₁N]
            calc ρ_floor = Θ₀ 0 * Real.exp (-(4 * C) * (N : ℝ)) := rfl
              _ ≤ Θ₀ 0 * Real.exp (-(4 * C) * T₁) :=
                  mul_le_mul_of_nonneg_left hexp_le hΘ₀.1.le
              _ ≤ Θ₁ (t₀ + T₁) 0 := hrb
          obtain ⟨Θ₂, hΘ₂_a, hΘ₂_dom, hΘ₂_deriv, hΘ₂_V⟩ :=
            hstep (Θ₁ (t₀ + T₁)) hΘ₁_end_dom hΘ₁_end_V hρ_end (t₀ + T₁)
          let Θ : ℝ → EuclideanSpace ℝ (Fin 5) :=
            fun t ↦ if t ≤ t₀ + T₁ then Θ₁ t else Θ₂ t
          have hT_le_succ : T ≤ T₁ + δ := by
            have hcast : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
            linarith [hTm, hcast]
          have hI₂ : Icc (t₀ + T₁) (t₀ + T) ⊆ Icc (t₀ + T₁) (t₀ + T₁ + δ) :=
            Icc_subset_Icc_right (by linarith)
          have hΘ_eq₁ : EqOn Θ Θ₁ (Icc t₀ (t₀ + T₁)) := fun t ht ↦ by simp [Θ, ht.2]
          have hΘ_eq₂ : EqOn Θ Θ₂ (Icc (t₀ + T₁) (t₀ + T)) := fun t ht ↦ by
            by_cases hle : t ≤ t₀ + T₁
            · have heq : t = t₀ + T₁ := le_antisymm hle ht.1
              subst heq; simp [Θ, hΘ₂_a]
            · simp [Θ, hle]
          refine ⟨Θ, by simp [Θ, hT₁0, hΘ₁_t₀], fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · by_cases hle : t ≤ t₀ + T₁
            · rw [hΘ_eq₁ ⟨ht.1, hle⟩]; exact hΘ₁_dom t ⟨ht.1, hle⟩
            · have ht₂ : t ∈ Icc (t₀ + T₁) (t₀ + T) := ⟨(not_le.mp hle).le, ht.2⟩
              rw [hΘ_eq₂ ht₂]; exact hΘ₂_dom t (hI₂ ht₂)
          · have hd₁ : ∀ s ∈ Icc t₀ (t₀ + T₁),
                HasDerivWithinAt Θ (F (Θ s)) (Icc t₀ (t₀ + T₁)) s := fun s hs ↦ by
              rw [hΘ_eq₁ hs]; exact (hΘ₁_deriv s hs).congr hΘ_eq₁ (hΘ_eq₁ hs)
            have hd₂ : ∀ s ∈ Icc (t₀ + T₁) (t₀ + T),
                HasDerivWithinAt Θ (F (Θ s)) (Icc (t₀ + T₁) (t₀ + T)) s := fun s hs ↦ by
              rw [hΘ_eq₂ hs]
              exact ((hΘ₂_deriv s (hI₂ hs)).mono hI₂).congr hΘ_eq₂ (hΘ_eq₂ hs)
            rcases lt_trichotomy t (t₀ + T₁) with hlt | heq | hgt
            · refine (hd₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_
              exact mem_of_superset (inter_mem_nhdsWithin (Icc t₀ (t₀ + T)) (Iio_mem_nhds hlt))
                fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩
            · subst heq
              have hu : Icc t₀ (t₀ + T₁) ∪ Icc (t₀ + T₁) (t₀ + T) = Icc t₀ (t₀ + T) :=
                Icc_union_Icc_eq_Icc (by linarith) (by linarith [hT_le])
              rw [← hu]
              exact (hd₁ _ ⟨by linarith, le_rfl⟩).union (hd₂ _ ⟨le_rfl, by linarith [hT_le]⟩)
            · refine (hd₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
              exact mem_of_superset (inter_mem_nhdsWithin (Icc t₀ (t₀ + T)) (Ioi_mem_nhds hgt))
                fun _ hs ↦ ⟨hs.2.le, hs.1.2⟩
          · by_cases hle : t ≤ t₀ + T₁
            · rw [hΘ_eq₁ ⟨ht.1, hle⟩]; exact hΘ₁_V t ⟨ht.1, hle⟩
            · have ht₂ : t ∈ Icc (t₀ + T₁) (t₀ + T) := ⟨(not_le.mp hle).le, ht.2⟩
              rw [hΘ_eq₂ ht₂]
              exact (hΘ₂_V t (hI₂ ht₂)).trans hΘ₁_end_V
    obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) / δ)
    have hNm : (N : ℝ) ≤ (m : ℝ) * δ := by
      have hdiv : (N : ℝ) / δ < m := hm
      exact (div_lt_iff₀ hδ).mp hdiv |>.le
    exact hind m (N : ℝ) (Nat.cast_nonneg N) le_rfl hNm
  intro t₀ Θ₀ hΘ₀
  let nextSol : ∀ (n : ℕ) (x : ℝ → EuclideanSpace ℝ (Fin 5)),
      x (t₀ + (n : ℝ)) ∈ domainD →
      (∀ t ∈ Icc t₀ (t₀ + (n : ℝ)), x t ∈ domainD) →
      (∀ t ∈ Icc t₀ (t₀ + (n : ℝ)), HasDerivWithinAt x (F (x t)) (Icc t₀ (t₀ + (n : ℝ))) t) →
      {y : ℝ → EuclideanSpace ℝ (Fin 5) //
        EqOn y x (Icc t₀ (t₀ + (n : ℝ))) ∧
        y (t₀ + ((n + 1 : ℕ) : ℝ)) ∈ domainD ∧
        (∀ t ∈ Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ)), y t ∈ domainD) ∧
        (∀ t ∈ Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ)),
          HasDerivWithinAt y (F (y t)) (Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ))) t)} :=
    fun n x hx_end hx_dom hx_deriv ↦ by
      let h1 := hglobal_step (t₀ + (n : ℝ)) (x (t₀ + (n : ℝ))) hx_end 1
      let x₂ := Classical.choose h1
      have hx₂ := Classical.choose_spec h1
      have hx₂_start : x₂ (t₀ + (n : ℝ)) = x (t₀ + (n : ℝ)) := hx₂.1
      have hx₂_dom : ∀ t ∈ Icc (t₀ + (n : ℝ)) (t₀ + (n : ℝ) + (1 : ℕ)), x₂ t ∈ domainD := hx₂.2.1
      have hx₂_deriv : ∀ t ∈ Icc (t₀ + (n : ℝ)) (t₀ + (n : ℝ) + (1 : ℕ)),
          HasDerivWithinAt x₂ (F (x₂ t)) (Icc (t₀ + (n : ℝ)) (t₀ + (n : ℝ) + (1 : ℕ))) t :=
        hx₂.2.2.1
      let y : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ if t ≤ t₀ + (n : ℝ) then x t else x₂ t
      have heqn : t₀ + ((n + 1 : ℕ) : ℝ) = t₀ + (n : ℝ) + (1 : ℕ) := by push_cast; ring
      have hy_left : EqOn y x (Icc t₀ (t₀ + (n : ℝ))) := fun t ht ↦ by simp [y, ht.2]
      have hy_right : EqOn y x₂ (Icc (t₀ + (n : ℝ)) (t₀ + ((n + 1 : ℕ) : ℝ))) := fun t ht ↦ by
        by_cases hle : t ≤ t₀ + (n : ℝ)
        · have heq : t = t₀ + (n : ℝ) := le_antisymm hle ht.1
          subst heq; simp [y, hx₂_start]
        · simp [y, hle]
      refine ⟨y, hy_left, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · rw [hy_right ⟨by linarith, le_rfl⟩, heqn]
        exact hx₂_dom _ ⟨by linarith, le_rfl⟩
      · by_cases hle : t ≤ t₀ + (n : ℝ)
        · rw [hy_left ⟨ht.1, hle⟩]; exact hx_dom t ⟨ht.1, hle⟩
        · have ht₂ : t ∈ Icc (t₀ + (n : ℝ)) (t₀ + ((n + 1 : ℕ) : ℝ)) :=
            ⟨(not_le.mp hle).le, ht.2⟩
          rw [hy_right ht₂, heqn] at *
          rw [heqn] at ht₂
          exact hx₂_dom t ht₂
      · have hd₁ : ∀ s ∈ Icc t₀ (t₀ + (n : ℝ)),
            HasDerivWithinAt y (F (y s)) (Icc t₀ (t₀ + (n : ℝ))) s := fun s hs ↦ by
          rw [hy_left hs]; exact (hx_deriv s hs).congr hy_left (hy_left hs)
        have hd₂ : ∀ s ∈ Icc (t₀ + (n : ℝ)) (t₀ + ((n + 1 : ℕ) : ℝ)),
            HasDerivWithinAt y (F (y s)) (Icc (t₀ + (n : ℝ)) (t₀ + ((n + 1 : ℕ) : ℝ))) s :=
          fun s hs ↦ by
            rw [hy_right hs]
            have hs' : s ∈ Icc (t₀ + (n : ℝ)) (t₀ + (n : ℝ) + (1 : ℕ)) := by rwa [← heqn]
            have hI : Icc (t₀ + (n : ℝ)) (t₀ + ((n + 1 : ℕ) : ℝ)) =
                Icc (t₀ + (n : ℝ)) (t₀ + (n : ℝ) + (1 : ℕ)) := by rw [heqn]
            rw [hI]
            exact (hx₂_deriv s hs').congr (fun u hu ↦ hy_right (hI.symm ▸ hu))
              (by rw [← heqn] at hs'; exact hy_right hs')
        rcases lt_trichotomy t (t₀ + (n : ℝ)) with hlt | heq | hgt
        · refine (hd₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_
          exact mem_of_superset (inter_mem_nhdsWithin (Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ)))
            (Iio_mem_nhds hlt)) fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩
        · subst heq
          have hu : Icc t₀ (t₀ + (n : ℝ)) ∪ Icc (t₀ + (n : ℝ)) (t₀ + ((n + 1 : ℕ) : ℝ)) =
              Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ)) :=
            Icc_union_Icc_eq_Icc (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
          rw [← hu]
          exact (hd₁ _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩).union
            (hd₂ _ ⟨le_rfl, by linarith⟩)
        · refine (hd₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
          exact mem_of_superset (inter_mem_nhdsWithin (Icc t₀ (t₀ + ((n + 1 : ℕ) : ℝ)))
            (Ioi_mem_nhds hgt)) fun _ hs ↦ ⟨hs.2.le, hs.1.2⟩
  let Inv (n : ℕ) := {x : ℝ → EuclideanSpace ℝ (Fin 5) //
    x t₀ = Θ₀ ∧
    (∀ t ∈ Icc t₀ (t₀ + (n : ℝ)), x t ∈ domainD) ∧
    (∀ t ∈ Icc t₀ (t₀ + (n : ℝ)), HasDerivWithinAt x (F (x t)) (Icc t₀ (t₀ + (n : ℝ))) t)}
  let seq : ∀ n : ℕ, Inv n := fun n ↦ Nat.rec
    (⟨fun _ ↦ Θ₀, rfl, fun t ht ↦ by
        simp only [Nat.cast_zero, add_zero, mem_Icc] at ht
        have heq : t = t₀ := le_antisymm ht.2 ht.1
        subst heq; exact hΘ₀,
      fun t ht ↦ by
        simp only [Nat.cast_zero, add_zero] at ht ⊢
        have heq : t = t₀ := le_antisymm ht.2 ht.1
        subst heq
        rw [Icc_self, ← hasDerivWithinAt_sdiff_singleton, Set.sdiff_self]
        exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)⟩)
    (fun k ih ↦
      let step := nextSol k ih.1 (ih.2.2.1 _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], le_rfl⟩)
        ih.2.2.1 ih.2.2.2
      ⟨step.1, by
        rw [step.2.1 ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩, ih.2.1],
        step.2.2.2.1, step.2.2.2.2⟩) n
  have hagree_succ : ∀ k : ℕ, EqOn (seq (k + 1)).1 (seq k).1 (Icc t₀ (t₀ + (k : ℝ))) := by
    intro k
    exact (nextSol k (seq k).1
      ((seq k).2.2.1 _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], le_rfl⟩)
      (seq k).2.2.1 (seq k).2.2.2).2.1
  have hagree : ∀ {m n : ℕ}, m ≤ n → EqOn (seq n).1 (seq m).1 (Icc t₀ (t₀ + (m : ℝ))) := by
    intro m n hmn
    induction n with
    | zero =>
      have hm0 : m = 0 := Nat.le_zero.mp hmn
      subst hm0; exact fun _ _ ↦ rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact fun _ _ ↦ rfl
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
        intro t ht
        have ht_n : t ∈ Icc t₀ (t₀ + (n : ℝ)) :=
          ⟨ht.1, ht.2.trans (by gcongr)⟩
        rw [hagree_succ n ht_n, ih hle ht]
  let Θ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ (seq (⌈max (t - t₀) 0⌉₊ + 1)).1 t
  have hΘ_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Icc t₀ (t₀ + (n : ℝ)) → Θ t = (seq n).1 t := fun n t ht ↦ by
    let m : ℕ := ⌈max (t - t₀) 0⌉₊ + 1
    have htm : t ∈ Icc t₀ (t₀ + (m : ℝ)) := by
      refine ⟨ht.1, ?_⟩
      have h1 : t - t₀ ≤ max (t - t₀) 0 := le_max_left _ _
      have h2 : max (t - t₀) 0 ≤ (⌈max (t - t₀) 0⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈max (t - t₀) 0⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    rcases le_total m n with hmn | hnm
    · exact (hagree hmn htm).symm
    · exact hagree hnm ht
  have ht_lt : ∀ t : ℝ, t < t₀ + ((⌈max (t - t₀) 0⌉₊ + 1 : ℕ) : ℝ) := fun t ↦ by
    have h1 : t - t₀ ≤ max (t - t₀) 0 := le_max_left _ _
    have h2 : max (t - t₀) 0 ≤ (⌈max (t - t₀) 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max (t - t₀) 0⌉₊ : ℝ) < ((⌈max (t - t₀) 0⌉₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    linarith
  refine ⟨Θ, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hΘ_eq 0 ⟨le_rfl, by simp⟩, (seq 0).2.1]
  · let m : ℕ := ⌈max (t - t₀) 0⌉₊ + 1
    have htm : t ∈ Icc t₀ (t₀ + (m : ℝ)) := ⟨ht, (ht_lt t).le⟩
    rw [hΘ_eq m htm]
    exact (seq m).2.2.1 t htm
  · let m : ℕ := ⌈max (t - t₀) 0⌉₊ + 1
    have htm : t ∈ Icc t₀ (t₀ + (m : ℝ)) := ⟨ht, (ht_lt t).le⟩
    have hmem : Icc t₀ (t₀ + (m : ℝ)) ∈ 𝓝[Ici t₀] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (ht_lt t)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    have hd := ((seq m).2.2.2 t htm).congr (fun _ hs ↦ hΘ_eq m hs) (hΘ_eq m htm)
    exact hd.mono_of_mem_nhdsWithin hmem

/-- General Lyapunov-to-`IsGASOnD` bridge: any continuous feedback triple `(vLaw, qLaw, rTildeLaw)`
on `domainD` whose normalized surge `|vLaw / ρ|` is bounded on compact `V`-sublevels and whose
closed-loop derivative satisfies `V̇(Θ) ≤ -W(Θ)` for a continuous positive-definite dissipation rate
`W` on `domainSigma` renders `Θ = 0` GAS on `domainD`. -/
theorem isGASOnD_of_lyapunov_dissipation
    {k₁ k₂ k₃ k₄ k₅ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hk₅ : 0 < k₅) {vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hv_cont : ContinuousOn vLaw domainD) (hq_cont : ContinuousOn qLaw domainD)
    (hr_cont : ContinuousOn rTildeLaw domainD)
    (hsurge_bdd : ∀ c ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ Θ ∈ domainD,
      sphericalCLF k₁ k₂ k₃ k₄ k₅ Θ ≤ c → |vLaw Θ / Θ 0| ≤ B)
    {W : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hW_cont : ContinuousOn W domainSigma) (hW_nonneg : ∀ Θ ∈ domainSigma, 0 ≤ W Θ)
    (hW_pos : ∀ Θ ∈ domainSigma, metricGaugeD Θ ≠ 0 → 0 < W Θ)
    (hvdot_le : ∀ Θ ∈ domainD,
      nu1 k₁ k₂ k₃ k₄ k₅ Θ * (vLaw Θ / Θ 0) + nu2 k₁ k₂ k₃ k₄ k₅ Θ * qLaw Θ +
        nu3 k₁ k₂ k₃ k₄ k₅ Θ * rTildeLaw Θ ≤ -W Θ) :
    IsGASOnD vLaw qLaw rTildeLaw := by
  have hex := exists_closedLoopTrajectoryFrom_of_lyapunov hk₁ hk₂ hk₃ hk₄ hk₅
    hv_cont hq_cont hr_cont hsurge_bdd fun Θ hΘ ↦
      (hvdot_le Θ hΘ).trans (neg_nonpos.mpr (hW_nonneg Θ (domainD_subset_domainSigma hΘ)))
  obtain ⟨c₁, c₂, hc₁, hc₂, hsand⟩ :=
    sphericalCLF_quadratic_sandwich hk₁ hk₂ hk₃ hk₄ hk₅
  have hα₁ : ODE.IsClassKInf (fun r : ℝ ↦ c₁ * r ^ 2) :=
    (ODE.isClassKInf_pow two_ne_zero).const_mul hc₁
  have hα₂ : ODE.IsClassKInf (fun r : ℝ ↦ c₂ * r ^ 2) :=
    (ODE.isClassKInf_pow two_ne_zero).const_mul hc₂
  have hV_cont : ContinuousOn (sphericalCLF k₁ k₂ k₃ k₄ k₅) domainSigma :=
    (contDiffOn_sphericalCLF k₁ k₂ k₃ k₄ k₅).continuousOn.mono
      domainSigma_subset_openCylinderOmega
  obtain ⟨β, hβ, hβ_bound⟩ := exists_isClassKL_of_compact_sublevel_lyapunov
    hα₁ hα₂ (fun Θ _ ↦ metricGaugeD_nonneg Θ) hV_cont hsand
    (fun c _ ↦ isCompact_sublevel_sphericalCLF hk₁ hk₂ hk₃ hk₄ hk₅ c)
    hW_cont hW_nonneg hW_pos
  refine ⟨hv_cont, hq_cont, hr_cont, hex, β, hβ, fun t₀ Θ hΘ t ht ↦ ?_⟩
  have hdom : ∀ s ≥ t₀, Θ s ∈ domainSigma := fun s hs ↦
    domainD_subset_domainSigma (hΘ.1 s hs)
  have hV_deriv : ∀ s ≥ t₀, ∃ d : ℝ,
      HasDerivWithinAt (sphericalCLF k₁ k₂ k₃ k₄ k₅ ∘ Θ) d (Ici s) s ∧ d ≤ -W (Θ s) := by
    intro s hs
    refine ⟨_, hasDerivWithinAt_sphericalCLF_of_driftless k₁ k₂ k₃ k₄ k₅
      (domainSigma_subset_openCylinderOmega (hdom s hs))
      ((hΘ.2 s hs).mono (Ici_subset_Ici.mpr hs)), hvdot_le (Θ s) (hΘ.1 s hs)⟩
  have hV_cont_curve : ContinuousOn (sphericalCLF k₁ k₂ k₃ k₄ k₅ ∘ Θ) (Ici t₀) :=
    hV_cont.comp (fun s hs ↦ (hΘ.2 s hs).continuousWithinAt) hdom
  exact hβ_bound t₀ Θ hdom hV_cont_curve hV_deriv t ht

end GlobalExistenceAndGAS

end Papers.arxiv_2609_36212
