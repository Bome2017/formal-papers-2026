module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.Model
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Closed-Form Fixed-Point Law in the High-Gain Scaling Limit

This module formalizes Section 4 (`\label{sec:law}`), Appendix A.4–A.6 (`\label{app:proofs}`),
and the scaling-limit equilibrium function and root simplicity needed for Appendix C
(`\label{app:remainders}`) of Idil Gözel, *"Learning Suffers More Than the Policy Class Under
Partial Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`), under standard Lean
axioms.

In the joint high-gain scaling limit `h → 0` with dimensionless loop gain `κ = k h ∈ (0, 2)` held
fixed, the stationary second moment `m₂` and lag-one cross-moment `x` of the observed coordinate
satisfy `m₂ = h² M(κ) (1 + o(1))` and `x = h² X(κ) (1 + o(1))`, where
`M(κ) = Θ K(0) / κ² + s_e / (κ (2 - κ))` and `X(κ) = (1 - κ) M(κ) + Θ K(0) / κ`.
The TD(0) expected-update fixed-point condition reduces to `M(κ)² - X(κ)² = κ X(κ) M(κ)`, which
depends on the environment exclusively through the exploration-to-memory ratio
`σ = s_e / (Θ K(0)) > 0` and has a unique root `χ(σ) ∈ (0, 2)` given by the inverse of the
strictly decreasing bijection `σ(χ) = (2 - χ) (√(4 + χ²) - χ) / (2 χ)`.

## Main declarations

- `Papers.«arxiv-2608.07228».scalingMomentM`, `scalingMomentX`, `normMomentM`, `normMomentX`:
  scaling-limit and normalized second moments `M(κ)` and `X(κ)` (`\eqref{eq:MX}`).
- `closedLoop_leading_secondMoment_eq`, `closedLoop_leading_crossMoment_eq`,
  `scalingMomentM_sub_scalingMomentX`, `normMomentM_sub_normMomentX`,
  `normMomentM_sq_sub_normMomentX_sq_pos`, `scalingMomentM_sq_sub_scalingMomentX_sq_pos`:
  derivation of `M(κ)` and `X(κ)` from leading-order covariance equations and positivity bounds.
- `sigmaOfChi`, `normMoment_fixedPoint_iff_cubicM`, `cubicM_iff_poly_eq`,
  `poly_eq_iff_eq_sigmaOfChi`, `scalingMoment_fixedPoint_iff_eq_sigmaOfChi`,
  `strictAntiOn_sigmaOfChi`, `bijOn_sigmaOfChi`, `existsUnique_chi_of_sigma_pos`,
  `existsUnique_scalingMoment_fixedPoint`, `chiOfSigma`, `leadingFixedPointGain`:
  closed-form map `σ(χ)`, strict monotonicity, bijectivity `(0, 2) → (0, ∞)`, existence and
  uniqueness, inverse `χ(σ)`, and `k_eq = χ(σ) / h` (Theorem 1).
- `tendsto_two_sub_chiOfSigma_div_sigma_zero`, `abs_chiOfSigma_sub_lowExploration_le`,
  `tendsto_sigma_mul_chiOfSigma_atTop`, `abs_chiOfSigma_sub_highExploration_le`:
  low- and high-exploration asymptotics with explicit `O(σ²)` and `O(σ⁻²)` bounds
  (`\eqref{eq:asymptotics}`, Appendix A.6).
- `multimode_scalingMomentM_sum_eq`, `multimode_fixedPoint_invariant_of_sum_eq`:
  multi-mode kernel shape invariance at fixed zero-lag intensity `K(0) = ∑_i c_i` (Corollary 1).
- `exactEquilibriumPhi`, `limitEquilibriumPhi`, `normLimitPhi`, `normLimitPhi_eq_poly_div`,
  `normMomentMDeriv`, `normMomentXDeriv`, `normPhiDerivKappa`, `normPhiPartialM`,
  `normPhiPartialX`, `hasDerivAt_normMomentM`, `hasDerivAt_normMomentX`,
  `hasDerivAt_normLimitPhi`, `normPhiDerivKappa_chiOfSigma_eq`,
  `normPhiDerivKappa_chiOfSigma_pos`:
  equilibrium functions, exact derivatives, rational factorization, and root simplicity
  `Φ₀'(χ(σ)) > 0`.
- `closedLoop_leading_lyapunov_solve`, `lyapunovScalingLimit_singleMode`,
  `lyapunovScalingLimit_multimode`, `tendsto_exactEquilibriumPhi_of_tendsto_moments`,
  `scalingLimit_fixedPoint_eq_of_exactEquilibriumPhi`,
  `nonvacuity_lyapunovScalingLimit_multimode`:
  derivation of `\eqref{eq:MX}`, multi-mode Corollary 1, and `M² - X² = κ X M` from the
  stationary closed-loop Lyapunov covariance equations along `k = κ / h` as `h → 0⁺`
  (Appendix A.4), together with a concrete `defaultModel`-scale 2-mode non-vacuity witness.

## Source correspondence

- `\label{sec:law}`, `\eqref{eq:MX}` → `scalingMomentM`, `scalingMomentX`, `normMomentM`,
  `normMomentX`, `closedLoop_leading_secondMoment_eq`, `closedLoop_leading_crossMoment_eq`,
  `closedLoop_leading_lyapunov_solve`, `lyapunovScalingLimit_singleMode`,
  `lyapunovScalingLimit_multimode`, `tendsto_exactEquilibriumPhi_of_tendsto_moments`,
  `scalingLimit_fixedPoint_eq_of_exactEquilibriumPhi`.
- `\label{thm:chi}`, `\eqref{eq:chiclosed}`, `\eqref{eq:cubicM}` → `sigmaOfChi`,
  `normMoment_fixedPoint_iff_cubicM`, `cubicM_iff_poly_eq`, `poly_eq_iff_eq_sigmaOfChi`,
  `scalingMoment_fixedPoint_iff_eq_sigmaOfChi`, `strictAntiOn_sigmaOfChi`, `bijOn_sigmaOfChi`,
  `existsUnique_chi_of_sigma_pos`, `existsUnique_scalingMoment_fixedPoint`, `chiOfSigma`,
  `leadingFixedPointGain`.
- `\eqref{eq:asymptotics}` → `tendsto_sigmaOfChi_div_two_sub_at_two`,
  `tendsto_two_sub_chiOfSigma_div_sigma_zero`, `abs_chiOfSigma_sub_lowExploration_le`,
  `tendsto_mul_sigmaOfChi_zero`, `tendsto_sigma_mul_chiOfSigma_atTop`,
  `abs_chiOfSigma_sub_highExploration_le`.
- `\label{cor:multimode}` → `multimode_scalingMomentM_sum_eq`,
  `multimode_fixedPoint_invariant_of_sum_eq`, `lyapunovScalingLimit_multimode`,
  `nonvacuity_lyapunovScalingLimit_multimode`.
- `\eqref{eq:Phih}`, `\label{app:remainders}` → `exactEquilibriumPhi`, `limitEquilibriumPhi`,
  `normLimitPhi`, `limitEquilibriumPhi_eq_zero_iff`, `normLimitPhi_eq_poly_div`,
  `hasDerivAt_normMomentM`, `hasDerivAt_normMomentX`, `hasDerivAt_normLimitPhi`,
  `normPhiDerivKappa_chiOfSigma_eq`, `normPhiDerivKappa_chiOfSigma_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter Topology
open scoped BigOperators

/-! ### 1. Scaling-Limit Second Moments (`\eqref{eq:MX}`, Appendix A.4) -/

/-- Scaling-limit stationary second moment `M(κ) = Θ K(0) / κ² + s_e / (κ (2 - κ))`
of the observed state in units of `h²` (`\eqref{eq:MX}`). -/
noncomputable def scalingMomentM (ΘK₀ s_e κ : ℝ) : ℝ :=
  ΘK₀ / κ ^ 2 + s_e / (κ * (2 - κ))

theorem scalingMomentM_def (ΘK₀ s_e κ : ℝ) :
    scalingMomentM ΘK₀ s_e κ = ΘK₀ / κ ^ 2 + s_e / (κ * (2 - κ)) := by rfl

/-- Scaling-limit stationary lag-one cross-moment `X(κ) = (1 - κ) M(κ) + Θ K(0) / κ`
of the observed state in units of `h²` (`\eqref{eq:MX}`). -/
noncomputable def scalingMomentX (ΘK₀ s_e κ : ℝ) : ℝ :=
  (1 - κ) * scalingMomentM ΘK₀ s_e κ + ΘK₀ / κ

theorem scalingMomentX_def (ΘK₀ s_e κ : ℝ) :
    scalingMomentX ΘK₀ s_e κ = (1 - κ) * scalingMomentM ΘK₀ s_e κ + ΘK₀ / κ := by rfl

/-- Normalized scaling-limit second moment `M(κ) = 1 / κ² + σ / (κ (2 - κ))`
measured in units of the zero-lag disturbance intensity `Θ K(0)`. -/
noncomputable def normMomentM (σ κ : ℝ) : ℝ :=
  1 / κ ^ 2 + σ / (κ * (2 - κ))

theorem normMomentM_def (σ κ : ℝ) :
    normMomentM σ κ = 1 / κ ^ 2 + σ / (κ * (2 - κ)) := by rfl

/-- Normalized scaling-limit lag-one cross-moment `X(κ) = (1 - κ) M(κ) + 1 / κ`
measured in units of the zero-lag disturbance intensity `Θ K(0)`. -/
noncomputable def normMomentX (σ κ : ℝ) : ℝ :=
  (1 - κ) * normMomentM σ κ + 1 / κ

theorem normMomentX_def (σ κ : ℝ) :
    normMomentX σ κ = (1 - κ) * normMomentM σ κ + 1 / κ := by rfl

/-- Derivation of the leading-order stationary second moment `m₂ = h² M(κ)` from the
leading-order closed-loop covariance equations `cov_vz κ = h Θ K(0)` and
`m₂ (1 - (1 - κ)²) = h² (Θ K(0) + s_e) + 2 (1 - κ) h cov_vz` (Appendix A.4). -/
theorem closedLoop_leading_secondMoment_eq {ΘK₀ s_e h κ cov_vz m₂ : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hvz : cov_vz * κ = h * ΘK₀)
    (hm₂ : m₂ * (1 - (1 - κ) ^ 2) = h ^ 2 * (ΘK₀ + s_e) + 2 * (1 - κ) * h * cov_vz) :
    m₂ = h ^ 2 * scalingMomentM ΘK₀ s_e κ := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ.1
  have hκ2 : 2 - κ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hκ.2)
  rw [scalingMomentM_def]
  have h_key : m₂ * (κ ^ 2 * (2 - κ)) = (h ^ 2 * ΘK₀ * (2 - κ) + h ^ 2 * s_e * κ) := by
    linear_combination κ * hm₂ + 2 * (1 - κ) * h * hvz
  have h_denom : κ ^ 2 * (2 - κ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hκ0) hκ2
  rw [← mul_left_inj' h_denom]
  calc m₂ * (κ ^ 2 * (2 - κ))
      = h ^ 2 * ΘK₀ * (2 - κ) + h ^ 2 * s_e * κ := h_key
    _ = h ^ 2 * (ΘK₀ / κ ^ 2 + s_e / (κ * (2 - κ))) * (κ ^ 2 * (2 - κ)) := by
        field_simp

/-- Derivation of the leading-order lag-one cross-moment `x = h² X(κ)` from the
leading-order closed-loop covariance equations (Appendix A.4). -/
theorem closedLoop_leading_crossMoment_eq {ΘK₀ s_e h κ cov_vz m₂ x : ℝ}
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 2)
    (hvz : cov_vz * κ = h * ΘK₀)
    (hm₂ : m₂ * (1 - (1 - κ) ^ 2) = h ^ 2 * (ΘK₀ + s_e) + 2 * (1 - κ) * h * cov_vz)
    (hx : x = (1 - κ) * m₂ + h * cov_vz) :
    x = h ^ 2 * scalingMomentX ΘK₀ s_e κ := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ.1
  have hm₂_eq := closedLoop_leading_secondMoment_eq hκ hvz hm₂
  have hvz_eq : cov_vz = h * ΘK₀ / κ := by
    rw [eq_div_iff hκ0]
    exact hvz
  rw [hx, hm₂_eq, hvz_eq, scalingMomentX_def]
  ring

/-- The difference `M(κ) - X(κ)` equals `s_e / (2 - κ)` for all `κ ≠ 0` and `κ ≠ 2`. -/
theorem scalingMomentM_sub_scalingMomentX {ΘK₀ s_e κ : ℝ} (hκ0 : κ ≠ 0) (hκ2 : κ ≠ 2) :
    scalingMomentM ΘK₀ s_e κ - scalingMomentX ΘK₀ s_e κ = s_e / (2 - κ) := by
  have h2 : (2 - κ : ℝ) ≠ 0 := sub_ne_zero.mpr hκ2.symm
  rw [scalingMomentX_def, scalingMomentM_def]
  field_simp
  ring

/-- The normalized moment difference `M(κ) - X(κ)` equals `σ / (2 - κ)` for all
`κ ≠ 0` and `κ ≠ 2`. -/
theorem normMomentM_sub_normMomentX {σ κ : ℝ} (hκ0 : κ ≠ 0) (hκ2 : κ ≠ 2) :
    normMomentM σ κ - normMomentX σ κ = σ / (2 - κ) := by
  have h2 : (2 - κ : ℝ) ≠ 0 := sub_ne_zero.mpr hκ2.symm
  rw [normMomentX_def, normMomentM_def]
  field_simp
  ring

/-- The scaling-limit second moment `M(κ)` is strictly positive for `Θ K(0) > 0`, `s_e ≥ 0`,
and `κ ∈ (0, 2)`. -/
theorem scalingMomentM_pos {ΘK₀ s_e κ : ℝ} (hΘ : 0 < ΘK₀) (hs : 0 ≤ s_e)
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) : 0 < scalingMomentM ΘK₀ s_e κ := by
  rw [scalingMomentM_def]
  have h1 : 0 < ΘK₀ / κ ^ 2 := div_pos hΘ (sq_pos_of_pos hκ.1)
  have h2 : 0 ≤ s_e / (κ * (2 - κ)) :=
    div_nonneg hs (mul_nonneg (le_of_lt hκ.1) (sub_nonneg.mpr (le_of_lt hκ.2)))
  linarith

/-- The normalized scaling-limit second moment `M(κ)` is strictly positive for `σ ≥ 0` and
`κ ∈ (0, 2)`. -/
theorem normMomentM_pos {σ κ : ℝ} (hσ : 0 ≤ σ) (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    0 < normMomentM σ κ := by
  rw [normMomentM_def]
  have h1 : 0 < 1 / κ ^ 2 := div_pos one_pos (sq_pos_of_pos hκ.1)
  have h2 : 0 ≤ σ / (κ * (2 - κ)) :=
    div_nonneg hσ (mul_nonneg (le_of_lt hκ.1) (sub_nonneg.mpr (le_of_lt hκ.2)))
  linarith

/-- Scaling homogeneity of `M(κ)` in units of `Θ K(0)`:
`M(κ) = Θ K(0) · normMomentM (s_e / Θ K(0)) κ`. -/
theorem scalingMomentM_eq_mul_normMomentM {ΘK₀ s_e κ : ℝ} (hΘ : ΘK₀ ≠ 0) :
    scalingMomentM ΘK₀ s_e κ = ΘK₀ * normMomentM (s_e / ΘK₀) κ := by
  rw [scalingMomentM_def, normMomentM_def]
  rw [mul_add, mul_one_div, ← mul_div_assoc, mul_div_cancel₀ _ hΘ]

/-- Scaling homogeneity of `X(κ)` in units of `Θ K(0)`:
`X(κ) = Θ K(0) · normMomentX (s_e / Θ K(0)) κ`. -/
theorem scalingMomentX_eq_mul_normMomentX {ΘK₀ s_e κ : ℝ} (hΘ : ΘK₀ ≠ 0) :
    scalingMomentX ΘK₀ s_e κ = ΘK₀ * normMomentX (s_e / ΘK₀) κ := by
  rw [scalingMomentX_def, normMomentX_def, scalingMomentM_eq_mul_normMomentM hΘ]
  ring

/-- For `σ > 0` and `κ ∈ (0, 2)`, the normalized moment square difference `M(κ)² - X(κ)²` is
strictly positive. -/
theorem normMomentM_sq_sub_normMomentX_sq_pos {σ κ : ℝ} (hσ : 0 < σ)
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    0 < (normMomentM σ κ) ^ 2 - (normMomentX σ κ) ^ 2 := by
  have hdiff : 0 < normMomentM σ κ - normMomentX σ κ := by
    rw [normMomentM_sub_normMomentX (ne_of_gt hκ.1) (ne_of_lt hκ.2)]
    exact div_pos hσ (sub_pos.mpr hκ.2)
  have hM : 0 < normMomentM σ κ := normMomentM_pos (le_of_lt hσ) hκ
  have hsum : 0 < normMomentM σ κ + normMomentX σ κ := by
    rw [normMomentX_def]
    have h1 : 0 < (2 - κ) * normMomentM σ κ := mul_pos (sub_pos.mpr hκ.2) hM
    have h2 : 0 < 1 / κ := div_pos one_pos hκ.1
    linarith
  have hfac : (normMomentM σ κ) ^ 2 - (normMomentX σ κ) ^ 2 =
      (normMomentM σ κ - normMomentX σ κ) * (normMomentM σ κ + normMomentX σ κ) := by
    ring
  rw [hfac]
  exact mul_pos hdiff hsum

/-- For `Θ K(0) > 0`, `s_e > 0`, and `κ ∈ (0, 2)`, the scaling-limit moment square difference
`M(κ)² - X(κ)²` is strictly positive. -/
theorem scalingMomentM_sq_sub_scalingMomentX_sq_pos {ΘK₀ s_e κ : ℝ}
    (hΘ : 0 < ΘK₀) (hs : 0 < s_e) (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    0 < (scalingMomentM ΘK₀ s_e κ) ^ 2 - (scalingMomentX ΘK₀ s_e κ) ^ 2 := by
  rw [scalingMomentM_eq_mul_normMomentM (ne_of_gt hΘ),
    scalingMomentX_eq_mul_normMomentX (ne_of_gt hΘ)]
  have hfac :
      (ΘK₀ * normMomentM (s_e / ΘK₀) κ) ^ 2 - (ΘK₀ * normMomentX (s_e / ΘK₀) κ) ^ 2 =
        ΘK₀ ^ 2 * ((normMomentM (s_e / ΘK₀) κ) ^ 2 - (normMomentX (s_e / ΘK₀) κ) ^ 2) := by
    ring
  rw [hfac]
  exact mul_pos (sq_pos_of_pos hΘ) (normMomentM_sq_sub_normMomentX_sq_pos (div_pos hs hΘ) hκ)

/-! ### 2. Theorem 1: Closed-Form Fixed-Point Law (`\label{thm:chi}`, Appendix A.5) -/

/-- Closed-form exploration-to-memory ratio `σ(χ) = (2 - χ) (√(4 + χ²) - χ) / (2 χ)`
as a function of the dimensionless fixed-point loop gain `χ ∈ (0, 2)` (`\eqref{eq:chiclosed}`). -/
noncomputable def sigmaOfChi (χ : ℝ) : ℝ :=
  (2 - χ) * (Real.sqrt (4 + χ ^ 2) - χ) / (2 * χ)

theorem sigmaOfChi_def (χ : ℝ) :
    sigmaOfChi χ = (2 - χ) * (Real.sqrt (4 + χ ^ 2) - χ) / (2 * χ) := by rfl

/-- Scale invariance of the fixed-point condition `M² - X² = χ X M` under normalization by
`Θ K(0) ≠ 0`. -/
theorem scalingMoment_fixedPoint_iff_normMoment {ΘK₀ s_e χ : ℝ} (hΘ : ΘK₀ ≠ 0) :
    (scalingMomentM ΘK₀ s_e χ) ^ 2 - (scalingMomentX ΘK₀ s_e χ) ^ 2 =
      χ * scalingMomentX ΘK₀ s_e χ * scalingMomentM ΘK₀ s_e χ ↔
    (normMomentM (s_e / ΘK₀) χ) ^ 2 - (normMomentX (s_e / ΘK₀) χ) ^ 2 =
      χ * normMomentX (s_e / ΘK₀) χ * normMomentM (s_e / ΘK₀) χ := by
  rw [scalingMomentM_eq_mul_normMomentM hΘ, scalingMomentX_eq_mul_normMomentX hΘ]
  have hΘ2 : ΘK₀ ^ 2 ≠ 0 := pow_ne_zero 2 hΘ
  calc (ΘK₀ * normMomentM (s_e / ΘK₀) χ) ^ 2 - (ΘK₀ * normMomentX (s_e / ΘK₀) χ) ^ 2 =
        χ * (ΘK₀ * normMomentX (s_e / ΘK₀) χ) * (ΘK₀ * normMomentM (s_e / ΘK₀) χ)
      ↔ ΘK₀ ^ 2 * ((normMomentM (s_e / ΘK₀) χ) ^ 2 - (normMomentX (s_e / ΘK₀) χ) ^ 2) =
        ΘK₀ ^ 2 * (χ * normMomentX (s_e / ΘK₀) χ * normMomentM (s_e / ΘK₀) χ) := by
          constructor <;> intro h <;> linear_combination h
    _ ↔ (normMomentM (s_e / ΘK₀) χ) ^ 2 - (normMomentX (s_e / ΘK₀) χ) ^ 2 =
        χ * normMomentX (s_e / ΘK₀) χ * normMomentM (s_e / ΘK₀) χ :=
          mul_right_inj' hΘ2

/-- Algebraic reduction of the normalized fixed-point equation `M² - X² = χ X M` to the
quadratic-in-`M` equation `χ³ M² - χ (2 - χ) M - 1 = 0` (`\eqref{eq:cubicM}`, Appendix A.5). -/
theorem normMoment_fixedPoint_iff_cubicM {σ χ : ℝ} (hχ0 : χ ≠ 0) :
    (normMomentM σ χ) ^ 2 - (normMomentX σ χ) ^ 2 =
      χ * normMomentX σ χ * normMomentM σ χ ↔
    χ ^ 3 * (normMomentM σ χ) ^ 2 - χ * (2 - χ) * normMomentM σ χ - 1 = 0 := by
  rw [normMomentX_def]
  have hχ2 : χ ^ 2 ≠ 0 := pow_ne_zero 2 hχ0
  rw [← sub_eq_zero, ← mul_right_inj' hχ2, mul_zero]
  have h_id : χ ^ 2 * ((normMomentM σ χ) ^ 2 - ((1 - χ) * normMomentM σ χ + 1 / χ) ^ 2 -
      χ * ((1 - χ) * normMomentM σ χ + 1 / χ) * normMomentM σ χ) =
      χ ^ 3 * (normMomentM σ χ) ^ 2 - χ * (2 - χ) * normMomentM σ χ - 1 := by field_simp; ring
  rw [h_id]

/-- Algebraic reduction of `\eqref{eq:cubicM}` to the polynomial fixed-point relation
`σ χ² (σ + 2 - χ) = (2 - χ)²` (`\eqref{eq:chiclosed}`, Appendix A.5). -/
theorem cubicM_iff_poly_eq {σ χ : ℝ} (hχ : χ ∈ Set.Ioo (0 : ℝ) 2) :
    χ ^ 3 * (normMomentM σ χ) ^ 2 - χ * (2 - χ) * normMomentM σ χ - 1 = 0 ↔
    σ * χ ^ 2 * (σ + 2 - χ) = (2 - χ) ^ 2 := by
  have hχ0 : χ ≠ 0 := ne_of_gt hχ.1
  have hκ2 : 2 - χ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hχ.2)
  have h_denom : χ * (2 - χ) ^ 2 ≠ 0 := mul_ne_zero hχ0 (pow_ne_zero 2 hκ2)
  rw [normMomentM_def]
  rw [← mul_right_inj' h_denom, mul_zero]
  have h_id : χ * (2 - χ) ^ 2 *
      (χ ^ 3 * (1 / χ ^ 2 + σ / (χ * (2 - χ))) ^ 2 -
        χ * (2 - χ) * (1 / χ ^ 2 + σ / (χ * (2 - χ))) - 1) =
      σ * χ ^ 2 * (σ + 2 - χ) - (2 - χ) ^ 2 := by field_simp; ring
  rw [h_id, sub_eq_zero]

/-- For every `χ : ℝ`, `√(4 + χ²) - χ` is strictly positive. -/
theorem sqrt_four_add_sq_sub_pos (χ : ℝ) : 0 < Real.sqrt (4 + χ ^ 2) - χ := by
  have hlt : χ ^ 2 < 4 + χ ^ 2 := by linarith
  have hsqrt : Real.sqrt (χ ^ 2) < Real.sqrt (4 + χ ^ 2) :=
    Real.sqrt_lt_sqrt (sq_nonneg χ) hlt
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  linarith [le_abs_self χ]

/-- For `χ ∈ (0, 2)`, `σ(χ) = (2 - χ) (√(4 + χ²) - χ) / (2 χ)` is strictly positive. -/
theorem sigmaOfChi_pos {χ : ℝ} (hχ : χ ∈ Set.Ioo (0 : ℝ) 2) : 0 < sigmaOfChi χ := by
  rw [sigmaOfChi_def]
  apply div_pos
  · exact mul_pos (sub_pos.mpr hχ.2) (sqrt_four_add_sq_sub_pos χ)
  · linarith [hχ.1]

/-- Equivalence between the polynomial fixed-point relation `σ χ² (σ + 2 - χ) = (2 - χ)²` and
the explicit closed form `σ = σ(χ)` for `σ > 0` and `χ ∈ (0, 2)` (`\eqref{eq:chiclosed}`). -/
theorem poly_eq_iff_eq_sigmaOfChi {σ χ : ℝ} (hσ : 0 < σ) (hχ : χ ∈ Set.Ioo (0 : ℝ) 2) :
    σ * χ ^ 2 * (σ + 2 - χ) = (2 - χ) ^ 2 ↔ σ = sigmaOfChi χ := by
  have hχ1 : 0 < χ := hχ.1
  have hχ2 : χ < 2 := hχ.2
  have hχ0 : χ ≠ 0 := ne_of_gt hχ1
  have hsq : Real.sqrt (4 + χ ^ 2) ^ 2 = 4 + χ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h_sub : 2 * χ * (σ - sigmaOfChi χ) =
      2 * χ * σ - (2 - χ) * (Real.sqrt (4 + χ ^ 2) - χ) := by
    rw [sigmaOfChi_def, mul_sub, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hχ0)]
  have h_factor : 4 * (σ * χ ^ 2 * (σ + 2 - χ) - (2 - χ) ^ 2) =
      2 * χ * (σ - sigmaOfChi χ) *
        (2 * χ * σ + (2 - χ) * (Real.sqrt (4 + χ ^ 2) + χ)) := by
    rw [h_sub]
    linear_combination (2 - χ) ^ 2 * hsq
  have h_pos2 : 0 < 2 * χ * σ + (2 - χ) * (Real.sqrt (4 + χ ^ 2) + χ) := by
    have h1 : 0 < 2 * χ * σ := by positivity
    have h2 : 0 < 2 - χ := sub_pos.mpr hχ2
    have h3 : 0 < Real.sqrt (4 + χ ^ 2) + χ := by
      linarith [sqrt_four_add_sq_sub_pos χ]
    positivity
  rw [← sub_eq_zero]
  constructor
  · intro h
    have h0 : 2 * χ * (σ - sigmaOfChi χ) *
        (2 * χ * σ + (2 - χ) * (Real.sqrt (4 + χ ^ 2) + χ)) = 0 := by
      linarith [h_factor]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h2χ | hsub
      · exfalso; exact (mul_ne_zero two_ne_zero hχ0) h2χ
      · exact sub_eq_zero.mp hsub
    · exfalso; exact (ne_of_gt h_pos2) h2
  · intro h
    have h0 : 4 * (σ * χ ^ 2 * (σ + 2 - χ) - (2 - χ) ^ 2) = 0 := by
      rw [h_factor, h, sub_self, mul_zero, zero_mul]
    linarith

/-- Theorem 1 algebraic equivalence (`\label{thm:chi}`): for `Θ K(0) > 0`, `s_e > 0`, and
`χ ∈ (0, 2)`, the scaling-limit fixed-point equation `M(χ)² - X(χ)² = χ X(χ) M(χ)` holds if
and only if `s_e / Θ K(0) = σ(χ)`. -/
theorem scalingMoment_fixedPoint_iff_eq_sigmaOfChi {ΘK₀ s_e χ : ℝ}
    (hΘ : 0 < ΘK₀) (hs : 0 < s_e) (hχ : χ ∈ Set.Ioo (0 : ℝ) 2) :
    (scalingMomentM ΘK₀ s_e χ) ^ 2 - (scalingMomentX ΘK₀ s_e χ) ^ 2 =
      χ * scalingMomentX ΘK₀ s_e χ * scalingMomentM ΘK₀ s_e χ ↔
    s_e / ΘK₀ = sigmaOfChi χ := by
  rw [scalingMoment_fixedPoint_iff_normMoment (ne_of_gt hΘ),
    normMoment_fixedPoint_iff_cubicM (ne_of_gt hχ.1),
    cubicM_iff_poly_eq hχ,
    poly_eq_iff_eq_sigmaOfChi (div_pos hs hΘ) hχ]

/-- Rationalized form of `√(4 + χ²) - χ = 4 / (√(4 + χ²) + χ)`. -/
theorem sqrt_four_add_sq_sub_eq_div (χ : ℝ) :
    Real.sqrt (4 + χ ^ 2) - χ = 4 / (Real.sqrt (4 + χ ^ 2) + χ) := by
  have hpos : 0 < Real.sqrt (4 + χ ^ 2) + χ := by
    have := sqrt_four_add_sq_sub_pos (-χ)
    simpa using this
  rw [eq_div_iff (ne_of_gt hpos)]
  calc (Real.sqrt (4 + χ ^ 2) - χ) * (Real.sqrt (4 + χ ^ 2) + χ)
      = Real.sqrt (4 + χ ^ 2) ^ 2 - χ ^ 2 := by ring
    _ = 4 + χ ^ 2 - χ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    _ = 4 := by ring

/-- Rationalized form of `σ(χ) = 2 (2 - χ) / (χ (√(4 + χ²) + χ))`. -/
theorem sigmaOfChi_eq_div_add_sqrt (χ : ℝ) :
    sigmaOfChi χ = 2 * (2 - χ) / (χ * (Real.sqrt (4 + χ ^ 2) + χ)) := by
  rw [sigmaOfChi_def, sqrt_four_add_sq_sub_eq_div, mul_div_assoc', div_div]
  have h1 : (2 - χ) * 4 = 2 * (2 * (2 - χ)) := by ring
  have h2 : (Real.sqrt (4 + χ ^ 2) + χ) * (2 * χ) =
      2 * (χ * (Real.sqrt (4 + χ ^ 2) + χ)) := by ring
  rw [h1, h2, mul_div_mul_left _ _ two_ne_zero]

/-- Derivative of the second factor `t ↦ √(4 + t²) - t` in `σ(χ)`. -/
theorem hasDerivAt_sqrt_four_add_sq_sub (χ : ℝ) :
    HasDerivAt (fun t ↦ Real.sqrt (4 + t ^ 2) - t) (χ / Real.sqrt (4 + χ ^ 2) - 1) χ := by
  have h_inner : HasDerivAt (fun t : ℝ ↦ 4 + t ^ 2) (2 * χ) χ := by
    simpa using (hasDerivAt_pow 2 χ).const_add 4
  have h_pos : 4 + χ ^ 2 ≠ 0 := by positivity
  have h_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (4 + t ^ 2))
      (2 * χ / (2 * Real.sqrt (4 + χ ^ 2))) χ := h_inner.sqrt h_pos
  have h_simp : 2 * χ / (2 * Real.sqrt (4 + χ ^ 2)) = χ / Real.sqrt (4 + χ ^ 2) := by
    rw [mul_div_mul_left χ _ two_ne_zero]
  rw [h_simp] at h_sqrt
  exact h_sqrt.sub (hasDerivAt_id χ)

/-- The derivative `χ / √(4 + χ²) - 1` of `√(4 + χ²) - χ` is strictly negative for all `χ : ℝ`. -/
theorem deriv_sqrt_four_add_sq_sub_neg (χ : ℝ) :
    χ / Real.sqrt (4 + χ ^ 2) - 1 < 0 := by
  have hsqrt_pos : 0 < Real.sqrt (4 + χ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [sub_neg, div_lt_one hsqrt_pos]
  linarith [sqrt_four_add_sq_sub_pos χ]

/-- The map `σ(χ)` is strictly decreasing (`StrictAntiOn`) on `(0, 2)` (Theorem 1). -/
theorem strictAntiOn_sigmaOfChi : StrictAntiOn sigmaOfChi (Set.Ioo (0 : ℝ) 2) := by
  intro a ha b hb hab
  rw [sigmaOfChi_eq_div_add_sqrt a, sigmaOfChi_eq_div_add_sqrt b]
  have ha_pos : 0 < a := ha.1
  have hb_pos : 0 < b := hb.1
  have hb2_pos : 0 < 2 - b := sub_pos.mpr hb.2
  have h_sqrt_lt : Real.sqrt (4 + a ^ 2) < Real.sqrt (4 + b ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have h_sa_pos : 0 < Real.sqrt (4 + a ^ 2) + a := by
    linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 4 + a ^ 2)]
  have h_da_pos : 0 < a * (Real.sqrt (4 + a ^ 2) + a) := by positivity
  have h_denom_lt : a * (Real.sqrt (4 + a ^ 2) + a) < b * (Real.sqrt (4 + b ^ 2) + b) := by
    nlinarith
  calc 2 * (2 - b) / (b * (Real.sqrt (4 + b ^ 2) + b))
      < 2 * (2 - b) / (a * (Real.sqrt (4 + a ^ 2) + a)) :=
        div_lt_div_of_pos_left (by linarith) h_da_pos h_denom_lt
    _ < 2 * (2 - a) / (a * (Real.sqrt (4 + a ^ 2) + a)) :=
        div_lt_div_of_pos_right (by linarith) h_da_pos

/-- Continuity of `σ(χ)` on any subset of `(0, ∞)`. -/
theorem continuousOn_sigmaOfChi {s : Set ℝ} (hs : ∀ χ ∈ s, 0 < χ) :
    ContinuousOn sigmaOfChi s := by
  have hfun : sigmaOfChi = fun χ ↦ (2 - χ) * (Real.sqrt (4 + χ ^ 2) - χ) / (2 * χ) := by
    ext χ; exact sigmaOfChi_def χ
  rw [hfun]
  refine ContinuousOn.div ?_ (continuousOn_const.mul continuousOn_id)
    (fun χ hχ ↦ mul_ne_zero two_ne_zero (ne_of_gt (hs χ hχ)))
  exact (continuousOn_const.sub continuousOn_id).mul
    (((continuousOn_const.add (continuousOn_id.pow 2)).sqrt).sub continuousOn_id)

/-- Lower bound `1 / (2 χ) ≤ σ(χ)` for `χ ∈ (0, 1]`. -/
private lemma one_div_two_mul_le_sigmaOfChi {χ : ℝ} (h0 : 0 < χ) (h1 : χ ≤ 1) :
    1 / (2 * χ) ≤ sigmaOfChi χ := by
  rw [sigmaOfChi_eq_div_add_sqrt]
  have hsqrt : Real.sqrt (4 + χ ^ 2) ≤ 3 := by
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    calc Real.sqrt (4 + χ ^ 2) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 := by rw [h9, Real.sqrt_sq (by norm_num)]
  have h_denom_pos : 0 < χ * (Real.sqrt (4 + χ ^ 2) + χ) := by
    have : 0 < Real.sqrt (4 + χ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [div_le_div_iff₀ (by positivity) h_denom_pos]; nlinarith

/-- Upper bound `σ(χ) ≤ 2 - χ` for `χ ∈ [1, 2)`. -/
private lemma sigmaOfChi_le_two_sub {χ : ℝ} (h1 : 1 ≤ χ) (h2 : χ < 2) :
    sigmaOfChi χ ≤ 2 - χ := by
  rw [sigmaOfChi_eq_div_add_sqrt]
  have hsqrt : 2 ≤ Real.sqrt (4 + χ ^ 2) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    calc (2 : ℝ) = Real.sqrt 4 := by rw [h4, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (4 + χ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg χ])
  have h_denom_ge : 2 ≤ χ * (Real.sqrt (4 + χ ^ 2) + χ) := by nlinarith
  rw [div_le_iff₀ (by linarith)]; nlinarith [sub_nonneg.mpr (le_of_lt h2)]

/-- For every `σ > 0`, there exists a unique `χ ∈ (0, 2)` such that `σ(χ) = σ` (Theorem 1). -/
theorem existsUnique_chi_of_sigma_pos {σ : ℝ} (hσ : 0 < σ) :
    ∃! χ, χ ∈ Set.Ioo (0 : ℝ) 2 ∧ sigmaOfChi χ = σ := by
  set a := min 1 (1 / (2 * σ))
  set b := 2 - min 1 σ
  have ha_pos : 0 < a := lt_min one_pos (div_pos one_pos (by linarith))
  have ha_le_one : a ≤ 1 := min_le_left 1 _
  have hb_ge_one : 1 ≤ b := by linarith [min_le_left 1 σ]
  have hb_lt_two : b < 2 := by linarith [lt_min one_pos hσ]
  have hab : a ≤ b := le_trans ha_le_one hb_ge_one
  have h_cont : ContinuousOn sigmaOfChi (Set.Icc a b) :=
    continuousOn_sigmaOfChi (fun χ hχ ↦ lt_of_lt_of_le ha_pos hχ.1)
  have h_sigma_b : sigmaOfChi b ≤ σ := by
    calc sigmaOfChi b ≤ 2 - b := sigmaOfChi_le_two_sub hb_ge_one hb_lt_two
      _ = min 1 σ := by dsimp [b]; ring
      _ ≤ σ := min_le_right 1 σ
  have h_sigma_a : σ ≤ sigmaOfChi a := by
    have ha_le : a ≤ 1 / (2 * σ) := min_le_right 1 (1 / (2 * σ))
    have h_inv : σ ≤ 1 / (2 * a) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [(le_div_iff₀ (by linarith : (0 : ℝ) < 2 * σ)).mp ha_le]
    exact le_trans h_inv (one_div_two_mul_le_sigmaOfChi ha_pos ha_le_one)
  obtain ⟨χ, hχ_ab, hχ_eq⟩ :=
    intermediate_value_Icc' hab h_cont ⟨h_sigma_b, h_sigma_a⟩
  have hχ_Ioo : χ ∈ Set.Ioo (0 : ℝ) 2 :=
    ⟨lt_of_lt_of_le ha_pos hχ_ab.1, lt_of_le_of_lt hχ_ab.2 hb_lt_two⟩
  refine ⟨χ, ⟨hχ_Ioo, hχ_eq⟩, fun χ' ⟨hχ'_Ioo, hχ'_eq⟩ ↦ ?_⟩
  exact strictAntiOn_sigmaOfChi.injOn hχ'_Ioo hχ_Ioo (hχ'_eq.trans hχ_eq.symm)

/-- The map `σ(χ)` is a bijection from `(0, 2)` onto `(0, ∞)` (Theorem 1). -/
theorem bijOn_sigmaOfChi : Set.BijOn sigmaOfChi (Set.Ioo (0 : ℝ) 2) (Set.Ioi (0 : ℝ)) := by
  refine ⟨fun χ hχ ↦ sigmaOfChi_pos hχ, strictAntiOn_sigmaOfChi.injOn, ?_⟩
  intro σ hσ
  obtain ⟨χ, ⟨hχ, h_eq⟩, -⟩ := existsUnique_chi_of_sigma_pos hσ
  exact ⟨χ, hχ, h_eq⟩

/-- Theorem 1 (`\label{thm:chi}`): for every `Θ K(0) > 0` and `s_e > 0`, the scaling-limit
fixed-point equation `M(χ)² - X(χ)² = χ X(χ) M(χ)` has a unique root `χ ∈ (0, 2)`. -/
theorem existsUnique_scalingMoment_fixedPoint {ΘK₀ s_e : ℝ} (hΘ : 0 < ΘK₀) (hs : 0 < s_e) :
    ∃! χ, χ ∈ Set.Ioo (0 : ℝ) 2 ∧
      (scalingMomentM ΘK₀ s_e χ) ^ 2 - (scalingMomentX ΘK₀ s_e χ) ^ 2 =
        χ * scalingMomentX ΘK₀ s_e χ * scalingMomentM ΘK₀ s_e χ := by
  obtain ⟨χ, ⟨hχ, h_eq⟩, h_uniq⟩ := existsUnique_chi_of_sigma_pos (div_pos hs hΘ)
  refine ⟨χ, ⟨hχ, (scalingMoment_fixedPoint_iff_eq_sigmaOfChi hΘ hs hχ).mpr h_eq.symm⟩, ?_⟩
  rintro χ' ⟨hχ', h_fp'⟩
  apply h_uniq
  exact ⟨hχ', ((scalingMoment_fixedPoint_iff_eq_sigmaOfChi hΘ hs hχ').mp h_fp').symm⟩

/-- Inverse fixed-point map `χ(σ) ∈ (0, 2)` giving the unique root of `σ(χ) = σ` for `σ > 0`
(and `0` for `σ ≤ 0`). -/
noncomputable def chiOfSigma (σ : ℝ) : ℝ :=
  if hσ : 0 < σ then (existsUnique_chi_of_sigma_pos hσ).choose else 0

/-- For `σ > 0`, `χ(σ)` lies in `(0, 2)`. -/
theorem chiOfSigma_mem_Ioo {σ : ℝ} (hσ : 0 < σ) : chiOfSigma σ ∈ Set.Ioo (0 : ℝ) 2 := by
  unfold chiOfSigma; split_ifs
  exact (existsUnique_chi_of_sigma_pos hσ).choose_spec.1.1

/-- For `σ > 0`, `0 < χ(σ)`. -/
theorem chiOfSigma_pos {σ : ℝ} (hσ : 0 < σ) : 0 < chiOfSigma σ := (chiOfSigma_mem_Ioo hσ).1

/-- For `σ > 0`, `χ(σ) < 2`. -/
theorem chiOfSigma_lt_two {σ : ℝ} (hσ : 0 < σ) : chiOfSigma σ < 2 := (chiOfSigma_mem_Ioo hσ).2

@[simp]
theorem sigmaOfChi_chiOfSigma {σ : ℝ} (hσ : 0 < σ) : sigmaOfChi (chiOfSigma σ) = σ := by
  unfold chiOfSigma; split_ifs
  exact (existsUnique_chi_of_sigma_pos hσ).choose_spec.1.2

@[simp]
theorem chiOfSigma_sigmaOfChi {χ : ℝ} (hχ : χ ∈ Set.Ioo (0 : ℝ) 2) :
    chiOfSigma (sigmaOfChi χ) = χ := by
  have hσ : 0 < sigmaOfChi χ := sigmaOfChi_pos hχ
  exact strictAntiOn_sigmaOfChi.injOn (chiOfSigma_mem_Ioo hσ) hχ (sigmaOfChi_chiOfSigma hσ)

/-- For `σ > 0`, `χ(σ)` satisfies the polynomial fixed-point identity
`σ χ(σ)² (σ + 2 - χ(σ)) = (2 - χ(σ))²` (`\eqref{eq:chiclosed}`). -/
theorem chiOfSigma_poly_eq {σ : ℝ} (hσ : 0 < σ) :
    σ * (chiOfSigma σ) ^ 2 * (σ + 2 - chiOfSigma σ) = (2 - chiOfSigma σ) ^ 2 := by
  rw [poly_eq_iff_eq_sigmaOfChi hσ (chiOfSigma_mem_Ioo hσ), sigmaOfChi_chiOfSigma hσ]

/-- The inverse map `χ(σ)` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_chiOfSigma : StrictAntiOn chiOfSigma (Set.Ioi (0 : ℝ)) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  by_contra! hle
  have h1 := chiOfSigma_mem_Ioo hσ₁
  have h2 := chiOfSigma_mem_Ioo hσ₂
  rcases eq_or_lt_of_le hle with heq | hgt
  · have : σ₁ = σ₂ := by rw [← sigmaOfChi_chiOfSigma hσ₁, ← sigmaOfChi_chiOfSigma hσ₂, heq]
    linarith
  · have := strictAntiOn_sigmaOfChi h1 h2 hgt
    rw [sigmaOfChi_chiOfSigma hσ₁, sigmaOfChi_chiOfSigma hσ₂] at this
    linarith

/-- Leading-order fixed-point feedback gain `k_eq = χ(σ) / h`. -/
noncomputable def leadingFixedPointGain (σ h : ℝ) : ℝ := chiOfSigma σ / h

theorem leadingFixedPointGain_def (σ h : ℝ) :
    leadingFixedPointGain σ h = chiOfSigma σ / h := by rfl

/-- Halving the sampling period `h` doubles the leading-order fixed-point gain
`k_eq = χ(σ) / h`. -/
theorem leadingFixedPointGain_half (σ h : ℝ) :
    leadingFixedPointGain σ (h / 2) = 2 * leadingFixedPointGain σ h := by
  rw [leadingFixedPointGain_def, leadingFixedPointGain_def]
  ring

/-! ### 3. Asymptotics of `χ(σ)` (`\eqref{eq:asymptotics}`, Appendix A.6) -/

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- As `χ → 2⁻`, `σ(χ) / (2 - χ)` converges to `(√2 - 1) / 2` (Appendix A.6). -/
theorem tendsto_sigmaOfChi_div_two_sub_at_two :
    Tendsto (fun χ ↦ sigmaOfChi χ / (2 - χ)) (nhdsWithin 2 (Set.Iio 2))
      (nhds ((Real.sqrt 2 - 1) / 2)) := by
  have h_eq : ∀ᶠ χ in nhdsWithin 2 (Set.Iio 2),
      sigmaOfChi χ / (2 - χ) = (Real.sqrt (4 + χ ^ 2) - χ) / (2 * χ) := by
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    have h2 : 2 - χ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hχ)
    rw [sigmaOfChi_def]; field_simp
  rw [tendsto_congr' h_eq]
  have h_cont : ContinuousAt (fun χ : ℝ ↦ (Real.sqrt (4 + χ ^ 2) - χ) / (2 * χ)) 2 := by
    apply ContinuousAt.div
    · exact ((continuousAt_const.add (continuousAt_id.pow 2)).sqrt).sub continuousAt_id
    · exact continuousAt_const.mul continuousAt_id
    · norm_num
  have h_val : (Real.sqrt (4 + (2 : ℝ) ^ 2) - 2) / (2 * 2) = (Real.sqrt 2 - 1) / 2 := by
    have h8 : Real.sqrt (4 + (2 : ℝ) ^ 2) = 2 * Real.sqrt 2 := by
      have : (4 + (2 : ℝ) ^ 2) = 2 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h8]; ring
  rw [← h_val]
  exact h_cont.tendsto.mono_left nhdsWithin_le_nhds

/-- For every `σ > 0`, `2 - χ(σ) < (2 √2 + 2) σ` and `χ(σ) > 2 - (2 √2 + 2) σ`. -/
theorem two_sub_chiOfSigma_lt {σ : ℝ} (hσ : 0 < σ) :
    2 - chiOfSigma σ < (2 * Real.sqrt 2 + 2) * σ := by
  have hχ := chiOfSigma_mem_Ioo hσ
  have hχ1 : 0 < chiOfSigma σ := hχ.1
  have hχ2 : chiOfSigma σ < 2 := hχ.2
  have hpoly := chiOfSigma_poly_eq hσ
  have hε_pos : 0 < 2 - chiOfSigma σ := sub_pos.mpr hχ2
  have h4ε : 0 < 4 - (2 - chiOfSigma σ) := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_id : ((2 * Real.sqrt 2 + 2) * σ - (2 - chiOfSigma σ)) *
        ((2 - chiOfSigma σ) + (2 * Real.sqrt 2 - 2) * σ) =
      σ * (2 - chiOfSigma σ) * (4 - (2 - chiOfSigma σ)) * (σ + (2 - chiOfSigma σ)) := by
    linear_combination hpoly + (4 * σ ^ 2) * hsq2
  have h_rhs_pos : 0 < σ * (2 - chiOfSigma σ) *
      (4 - (2 - chiOfSigma σ)) * (σ + (2 - chiOfSigma σ)) := by positivity
  have h_fac2_pos : 0 < (2 - chiOfSigma σ) + (2 * Real.sqrt 2 - 2) * σ := by
    nlinarith [one_lt_sqrt_two]
  nlinarith

/-- Quantitative low-exploration `O(σ²)` remainder bound (`\eqref{eq:asymptotics}` first formula):
for every `σ > 0`, `0 < χ(σ) - (2 - (2 √2 + 2) σ) ≤ 4 (2 √2 + 3) σ²`. -/
theorem abs_chiOfSigma_sub_lowExploration_le {σ : ℝ} (hσ : 0 < σ) :
    |chiOfSigma σ - (2 - (2 * Real.sqrt 2 + 2) * σ)| ≤
      4 * (2 * Real.sqrt 2 + 3) * σ ^ 2 := by
  have hχ := chiOfSigma_mem_Ioo hσ
  have hχ1 : 0 < chiOfSigma σ := hχ.1
  have hχ2 : chiOfSigma σ < 2 := hχ.2
  have hpoly := chiOfSigma_poly_eq hσ
  have hε_pos : 0 < 2 - chiOfSigma σ := sub_pos.mpr hχ2
  have hε_lt : 2 - chiOfSigma σ < (2 * Real.sqrt 2 + 2) * σ := two_sub_chiOfSigma_lt hσ
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h_id : (chiOfSigma σ - (2 - (2 * Real.sqrt 2 + 2) * σ)) *
        ((2 - chiOfSigma σ) + (2 * Real.sqrt 2 - 2) * σ) =
      σ * (2 - chiOfSigma σ) * (4 - (2 - chiOfSigma σ)) * (σ + (2 - chiOfSigma σ)) := by
    linear_combination hpoly + (4 * σ ^ 2) * hsq2
  have h_diff_pos : 0 < chiOfSigma σ - (2 - (2 * Real.sqrt 2 + 2) * σ) := by linarith
  have h_sqrt2_gt : (1 : ℝ) < Real.sqrt 2 := one_lt_sqrt_two
  have h_step1 : (4 - (2 - chiOfSigma σ)) * (σ + (2 - chiOfSigma σ)) ≤
      4 * ((2 * Real.sqrt 2 + 3) * σ) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have h_step2 : σ * (2 - chiOfSigma σ) * (4 - (2 - chiOfSigma σ)) * (σ + (2 - chiOfSigma σ)) ≤
      4 * (2 * Real.sqrt 2 + 3) * σ ^ 2 * (2 - chiOfSigma σ) := by
    calc σ * (2 - chiOfSigma σ) * (4 - (2 - chiOfSigma σ)) * (σ + (2 - chiOfSigma σ))
        = σ * (2 - chiOfSigma σ) * ((4 - (2 - chiOfSigma σ)) * (σ + (2 - chiOfSigma σ))) := by
            ring
      _ ≤ σ * (2 - chiOfSigma σ) * (4 * ((2 * Real.sqrt 2 + 3) * σ)) :=
            mul_le_mul_of_nonneg_left h_step1 (by positivity)
      _ = 4 * (2 * Real.sqrt 2 + 3) * σ ^ 2 * (2 - chiOfSigma σ) := by ring
  have h_denom_le : 2 - chiOfSigma σ ≤ (2 - chiOfSigma σ) + (2 * Real.sqrt 2 - 2) * σ := by
    nlinarith
  have h_step3 : 4 * (2 * Real.sqrt 2 + 3) * σ ^ 2 * (2 - chiOfSigma σ) ≤
      4 * (2 * Real.sqrt 2 + 3) * σ ^ 2 * ((2 - chiOfSigma σ) + (2 * Real.sqrt 2 - 2) * σ) :=
    mul_le_mul_of_nonneg_left h_denom_le (by positivity)
  have h_num_le := le_trans h_step2 h_step3
  rw [← h_id] at h_num_le
  have h_denom_pos : 0 < (2 - chiOfSigma σ) + (2 * Real.sqrt 2 - 2) * σ := by linarith
  rw [abs_of_pos h_diff_pos]
  exact le_of_mul_le_mul_right h_num_le h_denom_pos

/-- As `σ → 0⁺`, `χ(σ) → 2⁻`. -/
theorem tendsto_chiOfSigma_zero :
    Tendsto chiOfSigma (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 2 (Set.Iio 2)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun σ ↦ 2 - (2 * Real.sqrt 2 + 2) * σ) (h := fun _ ↦ (2 : ℝ))
    · have h_cont : Continuous (fun σ : ℝ ↦ 2 - (2 * Real.sqrt 2 + 2) * σ) := by fun_prop
      simpa using (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      linarith [two_sub_chiOfSigma_lt hσ]
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact le_of_lt (chiOfSigma_lt_two hσ)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact chiOfSigma_lt_two hσ

/-- Low-exploration first-order slope (`\eqref{eq:asymptotics}`, Appendix A.6):
as `σ → 0⁺`, `(2 - χ(σ)) / σ → 2 √2 + 2`. -/
theorem tendsto_two_sub_chiOfSigma_div_sigma_zero :
    Tendsto (fun σ ↦ (2 - chiOfSigma σ) / σ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * Real.sqrt 2 + 2)) := by
  have h_comp := tendsto_sigmaOfChi_div_two_sub_at_two.comp tendsto_chiOfSigma_zero
  have h_ne : (Real.sqrt 2 - 1) / 2 ≠ 0 := by linarith [one_lt_sqrt_two]
  have h_inv := h_comp.inv₀ h_ne
  have h_val : (((Real.sqrt 2 - 1) / 2)⁻¹ : ℝ) = 2 * Real.sqrt 2 + 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [inv_div, div_eq_iff (sub_ne_zero.mpr (by linarith [one_lt_sqrt_two]))]
    linear_combination -2 * hsq2
  rw [h_val] at h_inv
  refine h_inv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  dsimp [Function.comp]
  rw [sigmaOfChi_chiOfSigma hσ, inv_div]

/-- As `χ → 0⁺`, `χ σ(χ) → 2` (Appendix A.6). -/
theorem tendsto_mul_sigmaOfChi_zero :
    Tendsto (fun χ ↦ χ * sigmaOfChi χ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
  have h_eq : ∀ᶠ χ in nhdsWithin 0 (Set.Ioi 0),
      χ * sigmaOfChi χ = (2 - χ) * (Real.sqrt (4 + χ ^ 2) - χ) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    have h0 : χ ≠ 0 := ne_of_gt hχ
    rw [sigmaOfChi_def]; field_simp
  rw [tendsto_congr' h_eq]
  have h_cont : ContinuousAt (fun χ : ℝ ↦ (2 - χ) * (Real.sqrt (4 + χ ^ 2) - χ) / 2) 0 := by
    fun_prop
  have h_val : (2 - (0 : ℝ)) * (Real.sqrt (4 + (0 : ℝ) ^ 2) - 0) / 2 = 2 := by
    have h4 : (4 + (0 : ℝ) ^ 2) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]; ring
  have h_lim : Tendsto (fun χ : ℝ ↦ (2 - χ) * (Real.sqrt (4 + χ ^ 2) - χ) / 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((2 - (0 : ℝ)) * (Real.sqrt (4 + (0 : ℝ) ^ 2) - 0) / 2)) :=
    h_cont.tendsto.mono_left nhdsWithin_le_nhds
  rwa [h_val] at h_lim

/-- For every `σ > 0`, `χ(σ) < 2 / σ`. -/
theorem chiOfSigma_lt_two_div {σ : ℝ} (hσ : 0 < σ) : chiOfSigma σ < 2 / σ := by
  have hχ := chiOfSigma_mem_Ioo hσ
  have hχ1 : 0 < chiOfSigma σ := hχ.1
  have hχ2 : chiOfSigma σ < 2 := hχ.2
  have hpoly := chiOfSigma_poly_eq hσ
  have h_id : (2 - σ * chiOfSigma σ) * (2 + σ * chiOfSigma σ) =
      chiOfSigma σ * (4 - chiOfSigma σ + σ * chiOfSigma σ * (2 - chiOfSigma σ)) := by
    linear_combination -hpoly
  have h_rhs_pos : 0 < chiOfSigma σ *
      (4 - chiOfSigma σ + σ * chiOfSigma σ * (2 - chiOfSigma σ)) := by
    have h4 : 0 < 4 - chiOfSigma σ := by linarith
    have h2 : 0 < 2 - chiOfSigma σ := by linarith
    positivity
  have h_sum_pos : 0 < 2 + σ * chiOfSigma σ := by positivity
  rw [lt_div_iff₀ hσ]; nlinarith

/-- Quantitative high-exploration `O(σ⁻²)` remainder bound (`\eqref{eq:asymptotics}` second
formula): for every `σ > 0`, `0 < 2 / σ - χ(σ) ≤ 8 / σ²`. -/
theorem abs_chiOfSigma_sub_highExploration_le {σ : ℝ} (hσ : 0 < σ) :
    |chiOfSigma σ - 2 / σ| ≤ 8 / σ ^ 2 := by
  have hχ := chiOfSigma_mem_Ioo hσ
  have hχ1 : 0 < chiOfSigma σ := hχ.1
  have hχ2 : chiOfSigma σ < 2 := hχ.2
  have hpoly := chiOfSigma_poly_eq hσ
  have h_lt : chiOfSigma σ < 2 / σ := chiOfSigma_lt_two_div hσ
  have h_σχ_lt : σ * chiOfSigma σ < 2 := by linarith [(lt_div_iff₀ hσ).mp h_lt]
  have h_id : (2 - σ * chiOfSigma σ) * (2 + σ * chiOfSigma σ) =
      chiOfSigma σ * (4 - chiOfSigma σ + σ * chiOfSigma σ * (2 - chiOfSigma σ)) := by
    linear_combination -hpoly
  have h_inner_le : 4 - chiOfSigma σ + σ * chiOfSigma σ * (2 - chiOfSigma σ) ≤ 8 := by
    have : 0 < 2 - chiOfSigma σ := sub_pos.mpr hχ2
    nlinarith
  have h_rhs_le : chiOfSigma σ *
      (4 - chiOfSigma σ + σ * chiOfSigma σ * (2 - chiOfSigma σ)) ≤ 8 * chiOfSigma σ := by nlinarith
  have h_2_sub_le : 2 * (2 - σ * chiOfSigma σ) ≤
      (2 - σ * chiOfSigma σ) * (2 + σ * chiOfSigma σ) := by
    have : 0 < 2 - σ * chiOfSigma σ := by linarith
    have : 0 < σ * chiOfSigma σ := by positivity
    nlinarith
  have h_bound : 2 - σ * chiOfSigma σ ≤ 4 * chiOfSigma σ := by linarith
  have h_diff_le : (2 / σ - chiOfSigma σ) * σ ^ 2 ≤ 8 := by
    have h_eq : (2 / σ - chiOfSigma σ) * σ ^ 2 = (2 - σ * chiOfSigma σ) * σ := by field_simp
    rw [h_eq]
    calc (2 - σ * chiOfSigma σ) * σ ≤ (4 * chiOfSigma σ) * σ :=
          mul_le_mul_of_nonneg_right h_bound (le_of_lt hσ)
      _ = 4 * (σ * chiOfSigma σ) := by ring
      _ ≤ 8 := by linarith
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h_lt), le_div_iff₀ (sq_pos_of_pos hσ)]
  exact h_diff_le

/-- High-exploration limit (`\eqref{eq:asymptotics}`, Appendix A.6):
as `σ → +∞`, `σ χ(σ) → 2`. -/
theorem tendsto_sigma_mul_chiOfSigma_atTop :
    Tendsto (fun σ ↦ σ * chiOfSigma σ) atTop (nhds 2) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun σ ↦ 2 - 8 / σ) (h := fun _ ↦ (2 : ℝ))
  · have h_div : Tendsto (fun σ : ℝ ↦ (8 : ℝ) / σ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h_div
  · exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    have h_abs := abs_chiOfSigma_sub_highExploration_le hσ
    have h_lt := chiOfSigma_lt_two_div hσ
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h_lt)] at h_abs
    have h_mul : σ * (2 / σ - chiOfSigma σ) ≤ σ * (8 / σ ^ 2) :=
      mul_le_mul_of_nonneg_left h_abs (le_of_lt hσ)
    have h_lhs : σ * (2 / σ - chiOfSigma σ) = 2 - σ * chiOfSigma σ := by field_simp
    have h_rhs : σ * (8 / σ ^ 2) = 8 / σ := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    linarith [(lt_div_iff₀ hσ).mp (chiOfSigma_lt_two_div hσ)]

/-! ### 4. Corollary 1 (`\label{cor:multimode}`) -/

/-- Multi-mode sum of individual scaling moments reduces to `scalingMomentM` with total
zero-lag kernel intensity `K(0) = ∑ i ∈ s, c_i e^{-γ_i · 0} = ∑ i ∈ s, c_i`
(Appendix A.4, Corollary 1). -/
theorem multimode_scalingMomentM_sum_eq {ι : Type*} (s : Finset ι) (c γ : ι → ℝ)
    (Θ s_e κ : ℝ) :
    (∑ i ∈ s, (Θ * (c i * Real.exp (-γ i * 0))) / κ ^ 2) + s_e / (κ * (2 - κ)) =
      scalingMomentM (Θ * ∑ i ∈ s, c i) s_e κ := by
  rw [scalingMomentM_def]
  simp only [mul_zero, Real.exp_zero, mul_one, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Corollary 1 (`\label{cor:multimode}`): any two multi-mode exponential kernels
`K₁(τ) = ∑ i ∈ s₁, c₁_i e^{-γ₁_i τ}` and `K₂(τ) = ∑ j ∈ s₂, c₂_j e^{-γ₂_j τ}` with equal
zero-lag intensity `∑ i ∈ s₁, c₁_i = ∑ j ∈ s₂, c₂_j` produce identical scaling-limit
second moments `M(κ)`, `X(κ)` and identical fixed-point root `χ(s_e / (Θ K(0)))`,
independently of the number of components and decay rates `γ₁, γ₂`. -/
theorem multimode_fixedPoint_invariant_of_sum_eq {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (c₁ γ₁ : ι₁ → ℝ) (c₂ γ₂ : ι₂ → ℝ)
    (hsum : ∑ i ∈ s₁, c₁ i = ∑ j ∈ s₂, c₂ j) (Θ s_e κ : ℝ) :
    scalingMomentM (Θ * ∑ i ∈ s₁, c₁ i * Real.exp (-γ₁ i * 0)) s_e κ =
      scalingMomentM (Θ * ∑ j ∈ s₂, c₂ j * Real.exp (-γ₂ j * 0)) s_e κ ∧
    scalingMomentX (Θ * ∑ i ∈ s₁, c₁ i * Real.exp (-γ₁ i * 0)) s_e κ =
      scalingMomentX (Θ * ∑ j ∈ s₂, c₂ j * Real.exp (-γ₂ j * 0)) s_e κ ∧
    chiOfSigma (s_e / (Θ * ∑ i ∈ s₁, c₁ i * Real.exp (-γ₁ i * 0))) =
      chiOfSigma (s_e / (Θ * ∑ j ∈ s₂, c₂ j * Real.exp (-γ₂ j * 0))) := by
  simp only [mul_zero, Real.exp_zero, mul_one, hsum, and_self]

/-! ### 5. Equilibrium Function, Exact Derivatives, and Root Simplicity (`\eqref{eq:Phih}`) -/

/-- Exact finite-sampling-period equilibrium function `Φ_h(κ)` (`\eqref{eq:Phih}`, Appendix C)
for the exogenous-disturbance variant, with discount factor `β = exp(-ρ h)`. -/
noncomputable def exactEquilibriumPhi (ρ q r h κ Mhat Xhat : ℝ) : ℝ :=
  κ * (Mhat ^ 2 - Real.exp (-ρ * h) * Xhat ^ 2) -
    Real.exp (-ρ * h) * κ ^ 2 * Mhat * Xhat -
    Real.exp (-ρ * h) * (q * h ^ 2 / r) * Mhat * Xhat

theorem exactEquilibriumPhi_def (ρ q r h κ Mhat Xhat : ℝ) :
    exactEquilibriumPhi ρ q r h κ Mhat Xhat =
      κ * (Mhat ^ 2 - Real.exp (-ρ * h) * Xhat ^ 2) -
        Real.exp (-ρ * h) * κ ^ 2 * Mhat * Xhat -
        Real.exp (-ρ * h) * (q * h ^ 2 / r) * Mhat * Xhat := by rfl

/-- Scaling-limit (`h → 0`) equilibrium function
`Φ₀(κ) = κ (M(κ)² - X(κ)²) - κ² M(κ) X(κ)` (Appendix C). -/
noncomputable def limitEquilibriumPhi (ΘK₀ s_e κ : ℝ) : ℝ :=
  κ * ((scalingMomentM ΘK₀ s_e κ) ^ 2 - (scalingMomentX ΘK₀ s_e κ) ^ 2) -
    κ ^ 2 * scalingMomentM ΘK₀ s_e κ * scalingMomentX ΘK₀ s_e κ

theorem limitEquilibriumPhi_def (ΘK₀ s_e κ : ℝ) :
    limitEquilibriumPhi ΘK₀ s_e κ =
      κ * ((scalingMomentM ΘK₀ s_e κ) ^ 2 - (scalingMomentX ΘK₀ s_e κ) ^ 2) -
        κ ^ 2 * scalingMomentM ΘK₀ s_e κ * scalingMomentX ΘK₀ s_e κ := by rfl

@[simp]
theorem exactEquilibriumPhi_zero (ρ q r ΘK₀ s_e κ : ℝ) :
    exactEquilibriumPhi ρ q r 0 κ
      (scalingMomentM ΘK₀ s_e κ) (scalingMomentX ΘK₀ s_e κ) =
    limitEquilibriumPhi ΘK₀ s_e κ := by
  rw [exactEquilibriumPhi_def, limitEquilibriumPhi_def]
  simp

/-- On `(0, 2)`, the scaling-limit equilibrium function `Φ₀(κ)` vanishes if and only if
`κ = χ(s_e / Θ K(0))` (Appendix C). -/
theorem limitEquilibriumPhi_eq_zero_iff {ΘK₀ s_e κ : ℝ}
    (hΘ : 0 < ΘK₀) (hs : 0 < s_e) (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    limitEquilibriumPhi ΘK₀ s_e κ = 0 ↔ κ = chiOfSigma (s_e / ΘK₀) := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ.1
  have h_fac : limitEquilibriumPhi ΘK₀ s_e κ =
      κ * (((scalingMomentM ΘK₀ s_e κ) ^ 2 - (scalingMomentX ΘK₀ s_e κ) ^ 2) -
        κ * scalingMomentX ΘK₀ s_e κ * scalingMomentM ΘK₀ s_e κ) := by
    rw [limitEquilibriumPhi_def]; ring
  rw [h_fac, mul_eq_zero, or_iff_right hκ0, sub_eq_zero,
    scalingMoment_fixedPoint_iff_eq_sigmaOfChi hΘ hs hκ]
  exact ⟨fun h ↦ by rw [h, chiOfSigma_sigmaOfChi hκ],
    fun h ↦ by rw [h, sigmaOfChi_chiOfSigma (div_pos hs hΘ)]⟩

/-- Normalized scaling-limit equilibrium function
`normLimitPhi σ κ = limitEquilibriumPhi 1 σ κ` in units of `(Θ K(0))²`. -/
noncomputable def normLimitPhi (σ κ : ℝ) : ℝ :=
  limitEquilibriumPhi 1 σ κ

theorem normLimitPhi_def (σ κ : ℝ) :
    normLimitPhi σ κ = limitEquilibriumPhi 1 σ κ := by rfl

/-- Explicit expression for `normLimitPhi σ κ` in terms of `normMomentM` and `normMomentX`. -/
theorem normLimitPhi_eq (σ κ : ℝ) :
    normLimitPhi σ κ =
      κ * ((normMomentM σ κ) ^ 2 - (normMomentX σ κ) ^ 2) -
        κ ^ 2 * normMomentM σ κ * normMomentX σ κ := by
  rw [normLimitPhi_def, limitEquilibriumPhi_def,
    scalingMomentM_eq_mul_normMomentM one_ne_zero,
    scalingMomentX_eq_mul_normMomentX one_ne_zero, div_one, one_mul, one_mul]

/-- Scaling homogeneity of `limitEquilibriumPhi` in units of `(Θ K(0))²`:
`Φ₀(Θ K(0), s_e, κ) = (Θ K(0))² · normLimitPhi (s_e / Θ K(0)) κ`. -/
theorem limitEquilibriumPhi_eq_sq_mul_normLimitPhi {ΘK₀ s_e κ : ℝ} (hΘ : ΘK₀ ≠ 0) :
    limitEquilibriumPhi ΘK₀ s_e κ = ΘK₀ ^ 2 * normLimitPhi (s_e / ΘK₀) κ := by
  rw [limitEquilibriumPhi_def, normLimitPhi_eq,
    scalingMomentM_eq_mul_normMomentM hΘ, scalingMomentX_eq_mul_normMomentX hΘ]
  ring

/-- On `(0, 2)`, the normalized scaling-limit equilibrium function `normLimitPhi σ κ` vanishes
if and only if `κ = χ(σ)`. -/
theorem normLimitPhi_eq_zero_iff {σ κ : ℝ} (hσ : 0 < σ) (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    normLimitPhi σ κ = 0 ↔ κ = chiOfSigma σ := by
  rw [normLimitPhi_def, limitEquilibriumPhi_eq_zero_iff one_pos hσ hκ, div_one]

/-- Rational factorization of `normLimitPhi σ κ` on `(0, 2)`. -/
theorem normLimitPhi_eq_poly_div {σ κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    normLimitPhi σ κ =
      (σ * κ ^ 2 * (σ + 2 - κ) - (2 - κ) ^ 2) / (κ ^ 2 * (2 - κ) ^ 2) := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ.1
  have hκ2 : (2 - κ : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hκ.2)
  rw [normLimitPhi_eq, normMomentX_def, normMomentM_def]
  field_simp
  ring

/-- Derivative of `normMomentM σ κ` with respect to `κ`. -/
noncomputable def normMomentMDeriv (σ κ : ℝ) : ℝ :=
  -2 / κ ^ 3 - σ * (2 - 2 * κ) / (κ * (2 - κ)) ^ 2

theorem normMomentMDeriv_def (σ κ : ℝ) :
    normMomentMDeriv σ κ = -2 / κ ^ 3 - σ * (2 - 2 * κ) / (κ * (2 - κ)) ^ 2 := by rfl

/-- Derivative of `normMomentX σ κ` with respect to `κ`. -/
noncomputable def normMomentXDeriv (σ κ : ℝ) : ℝ :=
  -normMomentM σ κ + (1 - κ) * normMomentMDeriv σ κ - 1 / κ ^ 2

theorem normMomentXDeriv_def (σ κ : ℝ) :
    normMomentXDeriv σ κ =
      -normMomentM σ κ + (1 - κ) * normMomentMDeriv σ κ - 1 / κ ^ 2 := by rfl

/-- Derivative `∂Φ₀/∂κ` of the normalized equilibrium function at `(σ, κ)`. -/
noncomputable def normPhiDerivKappa (σ κ : ℝ) : ℝ :=
  ((normMomentM σ κ) ^ 2 - (normMomentX σ κ) ^ 2) +
    κ * (2 * normMomentM σ κ * normMomentMDeriv σ κ -
      2 * normMomentX σ κ * normMomentXDeriv σ κ) -
    2 * κ * normMomentM σ κ * normMomentX σ κ -
    κ ^ 2 * (normMomentMDeriv σ κ * normMomentX σ κ +
      normMomentM σ κ * normMomentXDeriv σ κ)

theorem normPhiDerivKappa_def (σ κ : ℝ) :
    normPhiDerivKappa σ κ =
      ((normMomentM σ κ) ^ 2 - (normMomentX σ κ) ^ 2) +
        κ * (2 * normMomentM σ κ * normMomentMDeriv σ κ -
          2 * normMomentX σ κ * normMomentXDeriv σ κ) -
        2 * κ * normMomentM σ κ * normMomentX σ κ -
        κ ^ 2 * (normMomentMDeriv σ κ * normMomentX σ κ +
          normMomentM σ κ * normMomentXDeriv σ κ) := by rfl

/-- Partial derivative `∂Φ₀/∂M` of the normalized equilibrium function at `(σ, κ)`. -/
noncomputable def normPhiPartialM (σ κ : ℝ) : ℝ :=
  2 * κ * normMomentM σ κ - κ ^ 2 * normMomentX σ κ

theorem normPhiPartialM_def (σ κ : ℝ) :
    normPhiPartialM σ κ = 2 * κ * normMomentM σ κ - κ ^ 2 * normMomentX σ κ := by rfl

/-- Partial derivative `∂Φ₀/∂X` of the normalized equilibrium function at `(σ, κ)`. -/
noncomputable def normPhiPartialX (σ κ : ℝ) : ℝ :=
  -2 * κ * normMomentX σ κ - κ ^ 2 * normMomentM σ κ

theorem normPhiPartialX_def (σ κ : ℝ) :
    normPhiPartialX σ κ = -2 * κ * normMomentX σ κ - κ ^ 2 * normMomentM σ κ := by rfl

/-- Derivative of `normMomentM σ` with respect to `κ` on `(0, 2)`. -/
theorem hasDerivAt_normMomentM {σ κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt (normMomentM σ) (normMomentMDeriv σ κ) κ := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ.1
  have hκ2 : (2 - κ : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hκ.2)
  have hprod_ne : κ * (2 - κ) ≠ 0 := mul_ne_zero hκ0 hκ2
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 2) (-2 / κ ^ 3) κ := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * κ ^ (2 - 1)) κ := hasDerivAt_pow 2 κ
    have hdiv := (hasDerivAt_const κ (1 : ℝ)).div hpow (pow_ne_zero 2 hκ0)
    convert hdiv using 1
    field_simp
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ σ / (t * (2 - t)))
      (-(σ * (2 - 2 * κ) / (κ * (2 - κ)) ^ 2)) κ := by
    have hden : HasDerivAt (fun t : ℝ ↦ t * (2 - t)) (1 * (2 - κ) + κ * (0 - 1)) κ :=
      (hasDerivAt_id κ).mul ((hasDerivAt_const κ (2 : ℝ)).sub (hasDerivAt_id κ))
    have hdiv := (hasDerivAt_const κ σ).div hden hprod_ne
    convert hdiv using 1
    field_simp
    ring
  have hfun : normMomentM σ = fun t ↦ 1 / t ^ 2 + σ / (t * (2 - t)) := by
    ext t; exact normMomentM_def σ t
  rw [hfun, normMomentMDeriv_def]
  exact h1.add h2

/-- Derivative of `normMomentX σ` with respect to `κ` on `(0, 2)`. -/
theorem hasDerivAt_normMomentX {σ κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt (normMomentX σ) (normMomentXDeriv σ κ) κ := by
  have hκ0 : κ ≠ 0 := ne_of_gt hκ.1
  have hM := hasDerivAt_normMomentM (σ := σ) hκ
  have h1sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) κ :=
    (hasDerivAt_const κ (1 : ℝ)).sub (hasDerivAt_id κ)
  have hmul := h1sub.mul hM
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / κ ^ 2) κ := by
    simpa [one_div, neg_div] using hasDerivAt_inv hκ0
  have hfun : normMomentX σ = fun t ↦ (1 - t) * normMomentM σ t + 1 / t := by
    ext t; exact normMomentX_def σ t
  rw [hfun, normMomentXDeriv_def]
  convert hmul.add hinv using 1
  ring

/-- Derivative of `normLimitPhi σ` with respect to `κ` on `(0, 2)`. -/
theorem hasDerivAt_normLimitPhi {σ κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt (normLimitPhi σ) (normPhiDerivKappa σ κ) κ := by
  have hM := hasDerivAt_normMomentM (σ := σ) hκ
  have hX := hasDerivAt_normMomentX (σ := σ) hκ
  have hM2 : HasDerivAt (fun t ↦ (normMomentM σ t) ^ 2)
      (2 * normMomentM σ κ ^ (2 - 1) * normMomentMDeriv σ κ) κ := hM.pow 2
  have hX2 : HasDerivAt (fun t ↦ (normMomentX σ t) ^ 2)
      (2 * normMomentX σ κ ^ (2 - 1) * normMomentXDeriv σ κ) κ := hX.pow 2
  have hterm1 := (hasDerivAt_id κ).mul (hM2.sub hX2)
  have hκ2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * κ ^ (2 - 1)) κ := hasDerivAt_pow 2 κ
  have hterm2 := (hκ2.mul hM).mul hX
  have hfun : normLimitPhi σ =
      fun t ↦ t * ((normMomentM σ t) ^ 2 - (normMomentX σ t) ^ 2) -
        t ^ 2 * normMomentM σ t * normMomentX σ t := by
    ext t; exact normLimitPhi_eq σ t
  rw [hfun, normPhiDerivKappa_def]
  have hsub := hterm1.sub hterm2
  convert hsub using 1
  · ext t
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
  · simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
    ring

/-- Closed-form derivative `∂Φ₀/∂κ` evaluated at the unique fixed point `χ = χ(σ)`. -/
theorem normPhiDerivKappa_chiOfSigma_eq {σ : ℝ} (hσ : 0 < σ) :
    normPhiDerivKappa σ (chiOfSigma σ) =
      (4 * (2 - chiOfSigma σ) - σ * (chiOfSigma σ) ^ 3) /
        ((chiOfSigma σ) ^ 3 * (2 - chiOfSigma σ) ^ 2) := by
  set χ := chiOfSigma σ
  have hχ : χ ∈ Set.Ioo (0 : ℝ) 2 := chiOfSigma_mem_Ioo hσ
  have hχ0 : χ ≠ 0 := ne_of_gt hχ.1
  have hχ2 : (2 - χ : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hχ.2)
  have hpoly : σ * χ ^ 2 * (σ + 2 - χ) = (2 - χ) ^ 2 := chiOfSigma_poly_eq hσ
  let P : ℝ → ℝ := fun t ↦ σ * t ^ 2 * (σ + 2 - t) - (2 - t) ^ 2
  let Q : ℝ → ℝ := fun t ↦ t ^ 2 * (2 - t) ^ 2
  have hP0 : P χ = 0 := by
    dsimp only [P]
    linarith
  have hQ0 : Q χ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hχ0) (pow_ne_zero 2 hχ2)
  have hP' : HasDerivAt P
      ((σ * (2 * χ ^ (2 - 1))) * (σ + 2 - χ) + σ * χ ^ 2 * (0 - 1) -
        2 * (2 - χ) ^ (2 - 1) * (0 - 1)) χ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ σ * t ^ 2) (σ * (2 * χ ^ (2 - 1))) χ :=
      (hasDerivAt_pow 2 χ).const_mul σ
    have h2 : HasDerivAt (fun t : ℝ ↦ σ + 2 - t) (0 - 1) χ :=
      (hasDerivAt_const χ (σ + 2)).sub (hasDerivAt_id χ)
    have h3 : HasDerivAt (fun t : ℝ ↦ (2 - t) ^ 2) (2 * (2 - χ) ^ (2 - 1) * (0 - 1)) χ :=
      ((hasDerivAt_const χ (2 : ℝ)).sub (hasDerivAt_id χ)).pow 2
    exact (h1.mul h2).sub h3
  have hQ' : HasDerivAt Q
      ((2 * χ ^ (2 - 1)) * (2 - χ) ^ 2 + χ ^ 2 * (2 * (2 - χ) ^ (2 - 1) * (0 - 1))) χ :=
    (hasDerivAt_pow 2 χ).mul (((hasDerivAt_const χ (2 : ℝ)).sub (hasDerivAt_id χ)).pow 2)
  have hdiv := hP'.div hQ' hQ0
  have hev : normLimitPhi σ =ᶠ[nhds χ] fun t ↦ P t / Q t := by
    filter_upwards [isOpen_Ioo.mem_nhds hχ] with t ht
    exact normLimitPhi_eq_poly_div ht
  have hphi := (hasDerivAt_normLimitPhi (σ := σ) hχ).congr_of_eventuallyEq hev.symm
  have heq := hphi.unique hdiv
  rw [heq, hP0, zero_mul, sub_zero, pow_two (Q χ), mul_div_mul_right _ _ hQ0]
  dsimp only [Q]
  have hnum : χ * ((σ * (2 * χ ^ (2 - 1))) * (σ + 2 - χ) + σ * χ ^ 2 * (0 - 1) -
      2 * (2 - χ) ^ (2 - 1) * (0 - 1)) = 4 * (2 - χ) - σ * χ ^ 3 := by
    linear_combination 2 * hpoly
  field_simp
  linear_combination hnum

/-- Root simplicity (`Φ₀'(χ(σ)) > 0`): for every `σ > 0`, the unique fixed point `χ(σ)` is
a strictly simple root of the normalized scaling-limit equilibrium function `normLimitPhi`. -/
theorem normPhiDerivKappa_chiOfSigma_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < normPhiDerivKappa σ (chiOfSigma σ) := by
  rw [normPhiDerivKappa_chiOfSigma_eq hσ]
  set χ := chiOfSigma σ
  have hχ : χ ∈ Set.Ioo (0 : ℝ) 2 := chiOfSigma_mem_Ioo hσ
  have hχ1 : 0 < χ := hχ.1
  have hχ2 : 0 < 2 - χ := sub_pos.mpr hχ.2
  have hpoly : σ * χ ^ 2 * (σ + 2 - χ) = (2 - χ) ^ 2 := chiOfSigma_poly_eq hσ
  have h_lt1 : σ * χ ^ 2 * (2 - χ) < (2 - χ) ^ 2 := by
    have h_strict : σ * χ ^ 2 * (2 - χ) < σ * χ ^ 2 * (σ + 2 - χ) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  have h_lt2 : σ * χ ^ 2 < 2 - χ := by nlinarith
  have h_num : 0 < 4 * (2 - χ) - σ * χ ^ 3 := by
    have h1 : σ * χ ^ 3 < χ * (2 - χ) := by
      calc σ * χ ^ 3 = χ * (σ * χ ^ 2) := by ring
        _ < χ * (2 - χ) := mul_lt_mul_of_pos_left h_lt2 hχ1
    have h2 : χ * (2 - χ) < 4 * (2 - χ) := by nlinarith
    linarith
  have h_den : 0 < χ ^ 3 * (2 - χ) ^ 2 := by positivity
  exact div_pos h_num h_den

/-! ### 6. Stationary Lyapunov Scaling Limit (Appendix A.4, `\eqref{eq:MX}`) -/

/-- Exact leading-order `2 × 2` stationary Lyapunov solve: from the linear system
`cov_vz * κ = h * Θ * c`,
`m2 * (1 - (1 - κ) ^ 2) = h ^ 2 * (Θ * c + s_e) + 2 * (1 - κ) * h * cov_vz`, and
`x = (1 - κ) * m2 + h * cov_vz`, both `m2 = h ^ 2 * M(κ)` and `x = h ^ 2 * X(κ)` hold
identically for `κ ∈ (0, 2)`. -/
theorem closedLoop_leading_lyapunov_solve {Θ c s_e h κ cov_vz m2 x : ℝ}
    (hκ0 : 0 < κ) (hκ2 : κ < 2)
    (hvz : cov_vz * κ = h * Θ * c)
    (hm2 : m2 * (1 - (1 - κ) ^ 2) = h ^ 2 * (Θ * c + s_e) + 2 * (1 - κ) * h * cov_vz)
    (hx : x = (1 - κ) * m2 + h * cov_vz) :
    m2 = h ^ 2 * scalingMomentM (Θ * c) s_e κ ∧
      x = h ^ 2 * scalingMomentX (Θ * c) s_e κ := by
  have hvz' : cov_vz * κ = h * (Θ * c) := by rw [hvz, mul_assoc]
  exact ⟨closedLoop_leading_secondMoment_eq ⟨hκ0, hκ2⟩ hvz' hm2,
    closedLoop_leading_crossMoment_eq ⟨hκ0, hκ2⟩ hvz' hm2 hx⟩

/-- Core stationary Lyapunov scaling limit for aggregate disturbance intensity `ΘK₀`:
from `cov_zz h → ΘK₀`, `(cov_vz h * κ - h * ΘK₀) / h → 0`, and the `(v, v)` Lyapunov and
lag-one cross-moment equations up to `o(h²)` along `k = κ / h` as `h → 0⁺`, the rescaled
stationary moments converge to `scalingMomentM ΘK₀ s_e κ` and `scalingMomentX ΘK₀ s_e κ`. -/
private theorem lyapunovScalingLimit_aux {ΘK₀ s_e κ : ℝ}
    (hκ0 : 0 < κ) (hκ2 : κ < 2)
    {m2 cov_vz cov_zz x : ℝ → ℝ}
    (hzz : Tendsto cov_zz (𝓝[>] 0) (𝓝 ΘK₀))
    (hvz : Tendsto (fun h ↦ (cov_vz h * κ - h * ΘK₀) / h) (𝓝[>] 0) (𝓝 0))
    (hm2 : Tendsto (fun h ↦
      (m2 h * (1 - (1 - κ) ^ 2) -
        (h ^ 2 * (cov_zz h + s_e) + 2 * (1 - κ) * h * cov_vz h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hx : Tendsto (fun h ↦ (x h - ((1 - κ) * m2 h + h * cov_vz h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h ↦ m2 h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentM ΘK₀ s_e κ)) ∧
      Tendsto (fun h ↦ x h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentX ΘK₀ s_e κ)) := by
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ0
  have h2κ_ne : 2 - κ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hκ2)
  have h_vz_lim : Tendsto (fun h ↦ cov_vz h / h) (𝓝[>] 0) (𝓝 (ΘK₀ / κ)) := by
    have h_add : Tendsto (fun h ↦ ((cov_vz h * κ - h * ΘK₀) / h + ΘK₀) / κ)
        (𝓝[>] 0) (𝓝 ((0 + ΘK₀) / κ)) :=
      (hvz.add tendsto_const_nhds).div_const κ
    rw [zero_add] at h_add
    refine h_add.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := ne_of_gt hh
    field_simp
    ring
  have h_m2_lim : Tendsto (fun h ↦ m2 h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentM ΘK₀ s_e κ)) := by
    have h_num : Tendsto (fun h ↦
        (m2 h * (1 - (1 - κ) ^ 2) -
          (h ^ 2 * (cov_zz h + s_e) + 2 * (1 - κ) * h * cov_vz h)) / h ^ 2 +
          (cov_zz h + s_e) + 2 * (1 - κ) * (cov_vz h / h))
        (𝓝[>] 0) (𝓝 (0 + (ΘK₀ + s_e) + 2 * (1 - κ) * (ΘK₀ / κ))) :=
      (hm2.add (hzz.add tendsto_const_nhds)).add (h_vz_lim.const_mul (2 * (1 - κ)))
    have h_div := h_num.div_const (κ * (2 - κ))
    have h_eq : (0 + (ΘK₀ + s_e) + 2 * (1 - κ) * (ΘK₀ / κ)) / (κ * (2 - κ)) =
        scalingMomentM ΘK₀ s_e κ := by
      rw [scalingMomentM_def]
      field_simp
      ring
    rw [h_eq] at h_div
    refine h_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := ne_of_gt hh
    field_simp
    ring
  have h_x_lim : Tendsto (fun h ↦ x h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentX ΘK₀ s_e κ)) := by
    have h_sum : Tendsto (fun h ↦
        (x h - ((1 - κ) * m2 h + h * cov_vz h)) / h ^ 2 +
          (1 - κ) * (m2 h / h ^ 2) + cov_vz h / h)
        (𝓝[>] 0) (𝓝 (0 + (1 - κ) * scalingMomentM ΘK₀ s_e κ + ΘK₀ / κ)) :=
      (hx.add (h_m2_lim.const_mul (1 - κ))).add h_vz_lim
    have h_eq : 0 + (1 - κ) * scalingMomentM ΘK₀ s_e κ + ΘK₀ / κ =
        scalingMomentX ΘK₀ s_e κ := by
      rw [scalingMomentX_def, zero_add]
    rw [h_eq] at h_sum
    refine h_sum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := ne_of_gt hh
    field_simp
    ring
  exact ⟨h_m2_lim, h_x_lim⟩

/-- Single-mode stationary Lyapunov scaling limit along `k = κ / h` as `h → 0⁺`:
from `cov_zz h → Θ * c`, `(cov_vz h * κ - h * Θ * c) / h → 0`, the `(v, v)` Lyapunov equation up
to `o(h²)`, and the lag-one cross-moment equation up to `o(h²)`, the rescaled moments satisfy
`m2 h / h² → scalingMomentM (Θ * c) s_e κ` and `x h / h² → scalingMomentX (Θ * c) s_e κ`. -/
theorem lyapunovScalingLimit_singleMode {Θ c s_e κ : ℝ}
    (hκ0 : 0 < κ) (hκ2 : κ < 2)
    {m2 cov_vz cov_zz x : ℝ → ℝ}
    (hzz : Tendsto cov_zz (𝓝[>] 0) (𝓝 (Θ * c)))
    (hvz : Tendsto (fun h ↦ (cov_vz h * κ - h * Θ * c) / h) (𝓝[>] 0) (𝓝 0))
    (hm2 : Tendsto (fun h ↦
      (m2 h * (1 - (1 - κ) ^ 2) -
        (h ^ 2 * (cov_zz h + s_e) + 2 * (1 - κ) * h * cov_vz h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hx : Tendsto (fun h ↦ (x h - ((1 - κ) * m2 h + h * cov_vz h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h ↦ m2 h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentM (Θ * c) s_e κ)) ∧
      Tendsto (fun h ↦ x h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentX (Θ * c) s_e κ)) := by
  have hvz' : Tendsto (fun h ↦ (cov_vz h * κ - h * (Θ * c)) / h) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_assoc] using hvz
  exact lyapunovScalingLimit_aux hκ0 hκ2 hzz hvz' hm2 hx

/-- Finite sums preserve `Tendsto` to finite limits in `ℝ`. -/
private theorem tendsto_sum_finset {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    have hi_lim : Tendsto (f i) l (𝓝 (a i)) := hf i (Finset.mem_insert_self i s)
    have hs_lim : Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (𝓝 (∑ j ∈ s, a j)) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using hi_lim.add hs_lim

/-- Multi-mode stationary Lyapunov scaling limit along `k = κ / h` as `h → 0⁺`:
for any finite mode index set `s : Finset ι` whose diagonal variances converge to `Θ * c i`,
off-diagonal cross-covariances vanish (`cov_zz i j h → 0` for `i ≠ j`), and component
cross-covariances satisfy `cov_vz i h * κ = h * Θ * c i + o(h)`, the rescaled stationary moments
converge to `scalingMomentM (Θ * zeroLagIntensity s c) s_e κ` and
`scalingMomentX (Θ * zeroLagIntensity s c) s_e κ`. -/
theorem lyapunovScalingLimit_multimode {ι : Type*} (s : Finset ι) {c : ι → ℝ} {Θ s_e κ : ℝ}
    (hκ0 : 0 < κ) (hκ2 : κ < 2)
    {m2 x : ℝ → ℝ} {cov_vz : ι → ℝ → ℝ} {cov_zz : ι → ι → ℝ → ℝ}
    (hzz_diag : ∀ i ∈ s, Tendsto (fun h ↦ cov_zz i i h) (𝓝[>] 0) (𝓝 (Θ * c i)))
    (hzz_off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Tendsto (fun h ↦ cov_zz i j h) (𝓝[>] 0) (𝓝 0))
    (hvz : ∀ i ∈ s, Tendsto (fun h ↦ (cov_vz i h * κ - h * Θ * c i) / h) (𝓝[>] 0) (𝓝 0))
    (hm2 : Tendsto (fun h ↦
      (m2 h * (1 - (1 - κ) ^ 2) -
        (h ^ 2 * ((∑ i ∈ s, ∑ j ∈ s, cov_zz i j h) + s_e) +
          2 * (1 - κ) * h * ∑ i ∈ s, cov_vz i h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hx : Tendsto (fun h ↦
      (x h - ((1 - κ) * m2 h + h * ∑ i ∈ s, cov_vz i h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h ↦ m2 h / h ^ 2) (𝓝[>] 0)
        (𝓝 (scalingMomentM (Θ * zeroLagIntensity s c) s_e κ)) ∧
      Tendsto (fun h ↦ x h / h ^ 2) (𝓝[>] 0)
        (𝓝 (scalingMomentX (Θ * zeroLagIntensity s c) s_e κ)) := by
  classical
  have hzz_tot : Tendsto (fun h ↦ ∑ i ∈ s, ∑ j ∈ s, cov_zz i j h)
      (𝓝[>] 0) (𝓝 (Θ * zeroLagIntensity s c)) := by
    have h_inner : ∀ i ∈ s,
        Tendsto (fun h ↦ ∑ j ∈ s, cov_zz i j h) (𝓝[>] 0) (𝓝 (Θ * c i)) := by
      intro i hi
      have h_each : ∀ j ∈ s,
          Tendsto (fun h ↦ cov_zz i j h) (𝓝[>] 0) (𝓝 (if j = i then Θ * c i else 0)) := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          exact hzz_diag j hi
        · simp only [hji, ↓reduceIte]
          exact hzz_off i hi j hj (Ne.symm hji)
      have h_sum := tendsto_sum_finset s h_each
      simpa [Finset.sum_ite_eq', hi] using h_sum
    have h_outer := tendsto_sum_finset s h_inner
    simpa [zeroLagIntensity_def, Finset.mul_sum] using h_outer
  have hvz_tot : Tendsto (fun h ↦
      ((∑ i ∈ s, cov_vz i h) * κ - h * (Θ * zeroLagIntensity s c)) / h)
      (𝓝[>] 0) (𝓝 0) := by
    have h_sum := tendsto_sum_finset s hvz
    simp only [Finset.sum_const_zero] at h_sum
    refine h_sum.congr fun h ↦ ?_
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
      zeroLagIntensity_def, Finset.mul_sum, Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  exact lyapunovScalingLimit_aux hκ0 hκ2 hzz_tot hvz_tot hm2 hx

/-- Convergence of the finite-sampling equilibrium function `exactEquilibriumPhi` to
`limitEquilibriumPhi` as `h → 0⁺` whenever `m2 h / h² → M(κ)` and `x h / h² → X(κ)`. -/
theorem tendsto_exactEquilibriumPhi_of_tendsto_moments {ρ q r ΘK₀ s_e κ : ℝ}
    {m2 x : ℝ → ℝ}
    (hm2 : Tendsto (fun h ↦ m2 h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentM ΘK₀ s_e κ)))
    (hx : Tendsto (fun h ↦ x h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentX ΘK₀ s_e κ))) :
    Tendsto (fun h ↦ exactEquilibriumPhi ρ q r h κ (m2 h / h ^ 2) (x h / h ^ 2))
      (𝓝[>] 0) (𝓝 (limitEquilibriumPhi ΘK₀ s_e κ)) := by
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hexp : Tendsto (fun h : ℝ ↦ Real.exp (-ρ * h)) (𝓝[>] 0) (𝓝 1) := by
    have hlin : Tendsto (fun h : ℝ ↦ -ρ * h) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.const_mul (-ρ)
    simpa [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlin
  have hq : Tendsto (fun h : ℝ ↦ q * h ^ 2 / r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hid.pow 2).const_mul q).div_const r)
  have h1 : Tendsto (fun h ↦
      κ * ((m2 h / h ^ 2) ^ 2 - Real.exp (-ρ * h) * (x h / h ^ 2) ^ 2)) (𝓝[>] 0)
      (𝓝 (κ * ((scalingMomentM ΘK₀ s_e κ) ^ 2 - 1 * (scalingMomentX ΘK₀ s_e κ) ^ 2))) :=
    ((hm2.pow 2).sub (hexp.mul (hx.pow 2))).const_mul κ
  have h2 : Tendsto (fun h ↦
      Real.exp (-ρ * h) * κ ^ 2 * (m2 h / h ^ 2) * (x h / h ^ 2)) (𝓝[>] 0)
      (𝓝 (1 * κ ^ 2 * scalingMomentM ΘK₀ s_e κ * scalingMomentX ΘK₀ s_e κ)) :=
    ((hexp.mul tendsto_const_nhds).mul hm2).mul hx
  have h3 : Tendsto (fun h ↦
      Real.exp (-ρ * h) * (q * h ^ 2 / r) * (m2 h / h ^ 2) * (x h / h ^ 2)) (𝓝[>] 0)
      (𝓝 (1 * 0 * scalingMomentM ΘK₀ s_e κ * scalingMomentX ΘK₀ s_e κ)) :=
    ((hexp.mul hq).mul hm2).mul hx
  have htot := (h1.sub h2).sub h3
  have hlim :
      κ * ((scalingMomentM ΘK₀ s_e κ) ^ 2 - 1 * (scalingMomentX ΘK₀ s_e κ) ^ 2) -
        1 * κ ^ 2 * scalingMomentM ΘK₀ s_e κ * scalingMomentX ΘK₀ s_e κ -
        1 * 0 * scalingMomentM ΘK₀ s_e κ * scalingMomentX ΘK₀ s_e κ =
      limitEquilibriumPhi ΘK₀ s_e κ := by
    rw [limitEquilibriumPhi_def]
    ring
  rw [hlim] at htot
  refine htot.congr fun h ↦ ?_
  rw [exactEquilibriumPhi_def]

/-- Scaling-limit fixed-point reduction: if `m2 h / h² → M(κ)`, `x h / h² → X(κ)`, and the
finite-sampling equilibrium function `exactEquilibriumPhi` tends to `0` as `h → 0⁺` for
`κ ≠ 0`, then the scaling-limit moments satisfy `M(κ)² - X(κ)² = κ X(κ) M(κ)`. -/
theorem scalingLimit_fixedPoint_eq_of_exactEquilibriumPhi {ρ q r ΘK₀ s_e κ : ℝ}
    (hκ0 : κ ≠ 0) {m2 x : ℝ → ℝ}
    (hm2 : Tendsto (fun h ↦ m2 h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentM ΘK₀ s_e κ)))
    (hx : Tendsto (fun h ↦ x h / h ^ 2) (𝓝[>] 0) (𝓝 (scalingMomentX ΘK₀ s_e κ)))
    (hphi : Tendsto (fun h ↦ exactEquilibriumPhi ρ q r h κ (m2 h / h ^ 2) (x h / h ^ 2))
      (𝓝[>] 0) (𝓝 0)) :
    (scalingMomentM ΘK₀ s_e κ) ^ 2 - (scalingMomentX ΘK₀ s_e κ) ^ 2 =
      κ * scalingMomentX ΘK₀ s_e κ * scalingMomentM ΘK₀ s_e κ := by
  have hlim : limitEquilibriumPhi ΘK₀ s_e κ = 0 :=
    tendsto_nhds_unique (tendsto_exactEquilibriumPhi_of_tendsto_moments hm2 hx) hphi
  have hfac : limitEquilibriumPhi ΘK₀ s_e κ =
      κ * (((scalingMomentM ΘK₀ s_e κ) ^ 2 - (scalingMomentX ΘK₀ s_e κ) ^ 2) -
        κ * scalingMomentX ΘK₀ s_e κ * scalingMomentM ΘK₀ s_e κ) := by
    rw [limitEquilibriumPhi_def]
    ring
  rw [hfac, mul_eq_zero, or_iff_right hκ0, sub_eq_zero] at hlim
  exact hlim

/-- Unconditional non-vacuity witness for `lyapunovScalingLimit_multimode` on concrete
`defaultModel`-scale 2-mode data (`Fin 2`, `c₀ = c₁ = 3 / 20`, `Θ = 1`, `s_e = 9 / 100`,
`κ = 1`) with non-vanishing finite-`h` perturbations. -/
theorem nonvacuity_lyapunovScalingLimit_multimode :
    let c : Fin 2 → ℝ := fun i ↦ if i = 0 then (3 / 20 : ℝ) else 3 / 20
    let Θ : ℝ := 1
    let s_e : ℝ := 9 / 100
    let κ : ℝ := 1
    ∃ (m2 x : ℝ → ℝ) (cov_vz : Fin 2 → ℝ → ℝ) (cov_zz : Fin 2 → Fin 2 → ℝ → ℝ),
      0 < Θ ∧ 0 ≤ s_e ∧ 0 < κ ∧ κ < 2 ∧
      (∀ i : Fin 2, 0 < c i) ∧
      zeroLagIntensity Finset.univ c = defaultModel.c ∧
      (∀ i : Fin 2, Tendsto (fun h ↦ cov_zz i i h) (𝓝[>] 0) (𝓝 (Θ * c i))) ∧
      (∀ i j : Fin 2, i ≠ j → Tendsto (fun h ↦ cov_zz i j h) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ i : Fin 2,
        Tendsto (fun h ↦ (cov_vz i h * κ - h * Θ * c i) / h) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (fun h ↦
        (m2 h * (1 - (1 - κ) ^ 2) -
          (h ^ 2 * ((∑ i : Fin 2, ∑ j : Fin 2, cov_zz i j h) + s_e) +
            2 * (1 - κ) * h * ∑ i : Fin 2, cov_vz i h)) / h ^ 2)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h ↦
        (x h - ((1 - κ) * m2 h + h * ∑ i : Fin 2, cov_vz i h)) / h ^ 2)
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h ↦ m2 h / h ^ 2) (𝓝[>] 0)
        (𝓝 (scalingMomentM (Θ * zeroLagIntensity Finset.univ c) s_e κ)) ∧
      Tendsto (fun h ↦ x h / h ^ 2) (𝓝[>] 0)
        (𝓝 (scalingMomentX (Θ * zeroLagIntensity Finset.univ c) s_e κ)) := by
  intro c Θ s_e κ
  let cov_zz : Fin 2 → Fin 2 → ℝ → ℝ := fun i j h ↦ if i = j then Θ * c i + h else h ^ 2
  let cov_vz : Fin 2 → ℝ → ℝ := fun i h ↦ h * Θ * c i + h ^ 2
  let m2 : ℝ → ℝ := fun h ↦ h ^ 2 * ((∑ i : Fin 2, ∑ j : Fin 2, cov_zz i j h) + s_e) + h ^ 3
  let x : ℝ → ℝ := fun h ↦ h * (∑ i : Fin 2, cov_vz i h) + h ^ 3
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hzz_diag : ∀ i : Fin 2, Tendsto (fun h ↦ cov_zz i i h) (𝓝[>] 0) (𝓝 (Θ * c i)) := by
    intro i
    simpa [cov_zz] using tendsto_const_nhds.add hid
  have hzz_off : ∀ i j : Fin 2, i ≠ j → Tendsto (fun h ↦ cov_zz i j h) (𝓝[>] 0) (𝓝 0) := by
    intro i j hij
    simpa [cov_zz, hij] using hid.pow 2
  have hvz : ∀ i : Fin 2,
      Tendsto (fun h ↦ (cov_vz i h * κ - h * Θ * c i) / h) (𝓝[>] 0) (𝓝 0) := by
    intro i
    refine hid.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := ne_of_gt hh
    dsimp only [cov_vz, κ]
    field_simp
    ring
  have hm2 : Tendsto (fun h ↦
      (m2 h * (1 - (1 - κ) ^ 2) -
        (h ^ 2 * ((∑ i : Fin 2, ∑ j : Fin 2, cov_zz i j h) + s_e) +
          2 * (1 - κ) * h * ∑ i : Fin 2, cov_vz i h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine hid.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := ne_of_gt hh
    dsimp only [m2, κ]
    field_simp
    ring
  have hx : Tendsto (fun h ↦
      (x h - ((1 - κ) * m2 h + h * ∑ i : Fin 2, cov_vz i h)) / h ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine hid.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := ne_of_gt hh
    dsimp only [x, κ]
    field_simp
    ring
  have hlim := lyapunovScalingLimit_multimode Finset.univ (c := c) (Θ := Θ) (s_e := s_e) (κ := κ)
    (by norm_num [κ]) (by norm_num [κ]) (fun i _ ↦ hzz_diag i)
    (fun i _ j _ hij ↦ hzz_off i j hij) (fun i _ ↦ hvz i) hm2 hx
  refine ⟨m2, x, cov_vz, cov_zz, by norm_num [Θ], by norm_num [s_e], by norm_num [κ],
    by norm_num [κ], ?_, ?_, hzz_diag, hzz_off, hvz, hm2, hx, hlim.1, hlim.2⟩
  · intro i
    fin_cases i <;> norm_num [c]
  · rw [zeroLagIntensity_def, Fin.sum_univ_two, defaultModel_c]
    norm_num [c]

end Papers.arxiv_2608_07228

end
