module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Kaptsov, "Inverse construction of
   exact atmospheric models and the 3.7--4.4\,mHz acoustic resonances", arXiv:2610.07073 (v1),
   https://arxiv.org/abs/2610.07073v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_07073/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exactly Solvable Rosen–Morse Barrier and Hypergeometric Resonance Condition

Formalizes Section 5 of O. V. Kaptsov, *"Inverse construction of exact
atmospheric models and the 3.7--4.4\,mHz acoustic resonances"* (`arXiv:2610.07073v1`):

1. **Rosen–Morse cut-off potential**:
   `Q(τ) = q_0 + q_1 tanh(τ / T_w) + q_2 sech^2(τ / T_w)` (`q_2 > 0`, `T_w > 0`), modeling a
   mesospheric cut-off barrier separating the lower atmosphere (`Q → q_0 - q_1` as `τ → -∞`) from
   the thermospheric plateau (`Q → q_0 + q_1` as `τ → +∞`), with barrier top
   `Q_max = q_0 + q_2 + q_1^2 / (4 q_2)` attained where `tanh(τ / T_w) = q_1 / (2 q_2)`.
2. **Coordinate reduction & outgoing hypergeometric solution**:
   with `x = τ / T_w`, `A = T_w^2 (ω^2 - q_0)`, `B = T_w^2 q_1`, `C' = -T_w^2 q_2`, and
   `y(x) = \frac12 (1 + tanh x) ∈ (0, 1)`, the stationary Klein–Gordon equation reduces to
   `U_{xx} + (A - B tanh x + C' sech^2 x) U = 0`, solved exactly on all of `ℝ` by
   `U(x) = y^ϖ (1 - y)^{μ/2} ₂F₁(ϖ + μ/2 - σ, ϖ + μ/2 + σ + 1; μ + 1; 1 - y)` whenever
   `4 ϖ^2 = -A - B`, `μ^2 = -A + B`, `σ (σ + 1) = C'`, and `μ + 1 ∉ ℤ_{≤ 0}`.
3. **Rigid-ground resonance condition and leakage quality factor**:
   because `y_g = \frac12 (1 + tanh(\tau_g / T_w)) ∈ (0, 1)`, the rigid-ground boundary condition
   `U(τ_g / T_w) = 0` holds if and only if
   `F(ω) = ₂F₁(ϖ + μ/2 - σ, ϖ + μ/2 + σ + 1; μ + 1; 1 - y_g) = 0`, and quasi-normal mode
   damping is measured by `Q_leak = Re ω / (2 |Im ω|)`.

## Main declarations

* `Papers.arxiv_2610_07073.rosenMorsePotential`,
  `Papers.arxiv_2610_07073.rosenMorseParamA`,
  `Papers.arxiv_2610_07073.rosenMorseParamB`,
  `Papers.arxiv_2610_07073.rosenMorseParamC'`,
  `Papers.arxiv_2610_07073.rosenMorseCoordY`,
  `Papers.arxiv_2610_07073.rosenMorseOutgoing`,
  `Papers.arxiv_2610_07073.rosenMorseResonanceFn`,
  `Papers.arxiv_2610_07073.leakageQualityFactor`,
  `Papers.arxiv_2610_07073.rosenMorseBarrierTop`.
* `Papers.arxiv_2610_07073.rosenMorse_timeHarmonic_reduction`,
  `Papers.arxiv_2610_07073.rosenMorseOutgoing_solves_ode`,
  `Papers.arxiv_2610_07073.rosenMorseOutgoing_ground_zero_iff`,
  `Papers.arxiv_2610_07073.rosenMorsePotential_le_barrierTop`,
  `Papers.arxiv_2610_07073.rosenMorsePotential_eq_barrierTop_at`,
  `Papers.arxiv_2610_07073.rosenMorsePotential_tendsto_plateaus`.

## Source correspondence

* `resonances.tex`, `\label{sec:resonance}`:
  - `\label{eq:RM}`: `rosenMorsePotential`, `rosenMorseBarrierTop`,
    `rosenMorsePotential_le_barrierTop`, `rosenMorsePotential_eq_barrierTop_at`,
    `rosenMorsePotential_tendsto_plateaus`.
  - Dimensionless parameters `A, B, C'`, coordinate `y = \frac12 (1 + tanh x)`, and ODE
    reduction: `rosenMorseParamA`, `rosenMorseParamB`, `rosenMorseParamC'`,
    `rosenMorseCoordY`, `rosenMorse_timeHarmonic_reduction`.
  - `\label{eq:out}`: `rosenMorseOutgoing`, `rosenMorseOutgoing_solves_ode`.
  - `\label{eq:rescond}` and `Q_leak`: `rosenMorseResonanceFn`,
    `rosenMorseOutgoing_ground_zero_iff`, `leakageQualityFactor`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_07073

/-! ### 1. Rosen–Morse Potential, Dimensionless Parameters, and Outgoing Solution -/

/-- Rosen–Morse cut-off potential:
`Q(τ) = q_0 + q_1 tanh(τ / T_w) + q_2 sech^2(τ / T_w)`. -/
noncomputable def rosenMorsePotential (q₀ q₁ q₂ T_w τ : ℝ) : ℝ :=
  q₀ + q₁ * Real.tanh (τ / T_w) + q₂ * (Real.cosh (τ / T_w))⁻¹ ^ 2

/-- Definitional formula for `rosenMorsePotential`. -/
theorem rosenMorsePotential_def (q₀ q₁ q₂ T_w τ : ℝ) :
    rosenMorsePotential q₀ q₁ q₂ T_w τ =
      q₀ + q₁ * Real.tanh (τ / T_w) + q₂ * (Real.cosh (τ / T_w))⁻¹ ^ 2 := rfl

/-- Dimensionless frequency parameter `A = T_w^2 (ω^2 - q_0)`. -/
noncomputable def rosenMorseParamA (q₀ T_w : ℝ) (ω : ℂ) : ℂ :=
  (T_w : ℂ) ^ 2 * (ω ^ 2 - (q₀ : ℂ))

/-- Definitional formula for `rosenMorseParamA`. -/
theorem rosenMorseParamA_def (q₀ T_w : ℝ) (ω : ℂ) :
    rosenMorseParamA q₀ T_w ω = (T_w : ℂ) ^ 2 * (ω ^ 2 - (q₀ : ℂ)) := rfl

/-- Dimensionless asymmetry parameter `B = T_w^2 q_1`. -/
noncomputable def rosenMorseParamB (q₁ T_w : ℝ) : ℂ :=
  (T_w : ℂ) ^ 2 * (q₁ : ℂ)

/-- Definitional formula for `rosenMorseParamB`. -/
theorem rosenMorseParamB_def (q₁ T_w : ℝ) :
    rosenMorseParamB q₁ T_w = (T_w : ℂ) ^ 2 * (q₁ : ℂ) := rfl

/-- Dimensionless barrier-strength parameter `C' = -T_w^2 q_2`. -/
noncomputable def rosenMorseParamC' (q₂ T_w : ℝ) : ℂ :=
  -((T_w : ℂ) ^ 2 * (q₂ : ℂ))

/-- Definitional formula for `rosenMorseParamC'`. -/
theorem rosenMorseParamC'_def (q₂ T_w : ℝ) :
    rosenMorseParamC' q₂ T_w = -((T_w : ℂ) ^ 2 * (q₂ : ℂ)) := rfl

/-- Hypergeometric coordinate `y(x) = \frac12 (1 + tanh x) ∈ (0, 1)`. -/
noncomputable def rosenMorseCoordY (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.tanh x)

/-- Definitional formula for `rosenMorseCoordY`. -/
theorem rosenMorseCoordY_def (x : ℝ) :
    rosenMorseCoordY x = (1 / 2 : ℝ) * (1 + Real.tanh x) := rfl

/-- Upward-radiating hypergeometric wave function:
`U(x) = y^ϖ (1 - y)^{μ/2} ₂F₁(ϖ + μ/2 - σ, ϖ + μ/2 + σ + 1; μ + 1; 1 - y)` where
`y = rosenMorseCoordY x`. -/
noncomputable def rosenMorseOutgoing (ϖ μ σ : ℂ) (x : ℝ) : ℂ :=
  ((rosenMorseCoordY x : ℂ) ^ ϖ) *
    (((1 - rosenMorseCoordY x : ℝ) : ℂ) ^ (μ / 2)) *
    ordinaryHypergeometric (ϖ + μ / 2 - σ) (ϖ + μ / 2 + σ + 1) (μ + 1)
      ((1 - rosenMorseCoordY x : ℝ) : ℂ)

/-- Definitional formula for `rosenMorseOutgoing`. -/
theorem rosenMorseOutgoing_def (ϖ μ σ : ℂ) (x : ℝ) :
    rosenMorseOutgoing ϖ μ σ x =
      ((rosenMorseCoordY x : ℂ) ^ ϖ) *
        (((1 - rosenMorseCoordY x : ℝ) : ℂ) ^ (μ / 2)) *
        ordinaryHypergeometric (ϖ + μ / 2 - σ) (ϖ + μ / 2 + σ + 1) (μ + 1)
          ((1 - rosenMorseCoordY x : ℝ) : ℂ) := rfl

/-- Rigid-ground hypergeometric resonance function:
`F = ₂F₁(ϖ + μ/2 - σ, ϖ + μ/2 + σ + 1; μ + 1; 1 - y_g)` where
`y_g = rosenMorseCoordY (τ_g / T_w)`. -/
noncomputable def rosenMorseResonanceFn (ϖ μ σ : ℂ) (τ_g T_w : ℝ) : ℂ :=
  ordinaryHypergeometric (ϖ + μ / 2 - σ) (ϖ + μ / 2 + σ + 1) (μ + 1)
    ((1 - rosenMorseCoordY (τ_g / T_w) : ℝ) : ℂ)

/-- Definitional formula for `rosenMorseResonanceFn`. -/
theorem rosenMorseResonanceFn_def (ϖ μ σ : ℂ) (τ_g T_w : ℝ) :
    rosenMorseResonanceFn ϖ μ σ τ_g T_w =
      ordinaryHypergeometric (ϖ + μ / 2 - σ) (ϖ + μ / 2 + σ + 1) (μ + 1)
        ((1 - rosenMorseCoordY (τ_g / T_w) : ℝ) : ℂ) := rfl

/-- Leakage quality factor `Q_leak(ω) = Re ω / (2 |Im ω|)` of a complex resonance pole `ω`. -/
noncomputable def leakageQualityFactor (ω : ℂ) : ℝ :=
  ω.re / (2 * |ω.im|)

/-- Definitional formula for `leakageQualityFactor`. -/
theorem leakageQualityFactor_def (ω : ℂ) :
    leakageQualityFactor ω = ω.re / (2 * |ω.im|) := rfl

/-- Barrier maximum `Q_max = q_0 + q_2 + q_1^2 / (4 q_2)` of the Rosen–Morse barrier. -/
noncomputable def rosenMorseBarrierTop (q₀ q₁ q₂ : ℝ) : ℝ :=
  q₀ + q₂ + q₁ ^ 2 / (4 * q₂)

/-- Definitional formula for `rosenMorseBarrierTop`. -/
theorem rosenMorseBarrierTop_def (q₀ q₁ q₂ : ℝ) :
    rosenMorseBarrierTop q₀ q₁ q₂ = q₀ + q₂ + q₁ ^ 2 / (4 * q₂) := rfl

/-! ### 2. Hyperbolic Coordinate Identities and Calculus Helpers -/

private lemma tanh_lt_one_rm (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  exact Real.sinh_lt_cosh x

private lemma neg_one_lt_tanh_rm (x : ℝ) : -1 < Real.tanh x := by
  have h := tanh_lt_one_rm (-x)
  rw [Real.tanh_neg] at h
  linarith

private lemma rosenMorseCoordY_pos (x : ℝ) : 0 < rosenMorseCoordY x := by
  rw [rosenMorseCoordY_def]
  have := neg_one_lt_tanh_rm x
  linarith

private lemma rosenMorseCoordY_lt_one (x : ℝ) : rosenMorseCoordY x < 1 := by
  rw [rosenMorseCoordY_def]
  have := tanh_lt_one_rm x
  linarith

private lemma one_sub_rosenMorseCoordY_pos (x : ℝ) : 0 < 1 - rosenMorseCoordY x := by
  linarith [rosenMorseCoordY_lt_one x]

private lemma one_sub_rosenMorseCoordY_lt_one (x : ℝ) : 1 - rosenMorseCoordY x < 1 := by
  linarith [rosenMorseCoordY_pos x]

private lemma tanh_eq_two_y_sub_one (x : ℝ) :
    Real.tanh x = 2 * rosenMorseCoordY x - 1 := by
  rw [rosenMorseCoordY_def]; ring

private lemma sech_sq_eq_four_y_one_sub_y (x : ℝ) :
    (Real.cosh x)⁻¹ ^ 2 = 4 * rosenMorseCoordY x * (1 - rosenMorseCoordY x) := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hid := Real.cosh_sq_sub_sinh_sq x
  have hsech : (Real.cosh x)⁻¹ ^ 2 = 1 - (Real.tanh x) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]; linarith
  rw [hsech, tanh_eq_two_y_sub_one x]; ring

private lemma hasDerivAt_tanh_rm (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hfun : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hc).congr_deriv ?_
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc]; linarith

private lemma hasDerivAt_rosenMorseCoordY (x : ℝ) :
    HasDerivAt rosenMorseCoordY (2 * rosenMorseCoordY x * (1 - rosenMorseCoordY x)) x := by
  have hfun : rosenMorseCoordY = fun s ↦ (1 / 2 : ℝ) * (1 + Real.tanh s) :=
    funext rosenMorseCoordY_def
  rw [hfun]
  refine (((hasDerivAt_tanh_rm x).const_add 1).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  calc
    (1 / 2 : ℝ) * (Real.cosh x)⁻¹ ^ 2
      = (1 / 2 : ℝ) * (4 * rosenMorseCoordY x * (1 - rosenMorseCoordY x)) := by
          rw [sech_sq_eq_four_y_one_sub_y x]
    _ = 2 * rosenMorseCoordY x * (1 - rosenMorseCoordY x) := by ring

private lemma hasDerivAt_one_sub_rosenMorseCoordY (x : ℝ) :
    HasDerivAt (fun s ↦ 1 - rosenMorseCoordY s)
      (-2 * (1 - rosenMorseCoordY x) * rosenMorseCoordY x) x := by
  refine ((hasDerivAt_rosenMorseCoordY x).const_sub 1).congr_deriv ?_
  ring

private lemma hasDerivAt_ofReal_cpow_const_pos {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hf_pos : 0 < f x) (w : ℂ) :
    HasDerivAt (fun s : ℝ ↦ ((f s : ℂ) ^ w))
      (w * (f x : ℂ) ^ (w - 1) * (f' : ℂ)) x := by
  have hslit : (f x : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hf_pos])
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * (f x : ℂ) ^ (w - 1)) (f x : ℂ) := by
    simpa using (hasDerivAt_id (f x : ℂ)).cpow_const hslit
  have h2 := h1.comp_ofReal.scomp x hf
  simpa [Function.comp_def, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using h2

private lemma cpow_sub_one_mul_self_of_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (r : ℂ) ^ (w - 1) * (r : ℂ) = (r : ℂ) ^ w := by
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hne, Complex.cpow_neg, Complex.cpow_one, mul_assoc,
    inv_mul_cancel₀ hne, mul_one]

private lemma hasDerivAt_ordinaryHypergeometric_ofReal (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℝ → ℝ} {z' x : ℝ}
    (hz_deriv : HasDerivAt z z' x) (hz_lt : |z x| < 1) :
    HasDerivAt (fun s : ℝ ↦ ordinaryHypergeometric a b c (z s : ℂ))
      (deriv (ordinaryHypergeometric a b c) (z x : ℂ) * (z' : ℂ)) x := by
  have hnorm : ‖(z x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hz_lt
  have hd : HasDerivAt (ordinaryHypergeometric a b c)
      (deriv (ordinaryHypergeometric a b c) (z x : ℂ)) (z x : ℂ) := by
    rw [deriv_ordinaryHypergeometric a b hc hnorm]
    exact hasDerivAt_ordinaryHypergeometric a b hc hnorm
  have hcomp := hd.comp_ofReal.scomp x hz_deriv
  simpa [Function.comp_def, Complex.real_smul, mul_comm] using hcomp

private lemma hasDerivAt_deriv_ordinaryHypergeometric (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (deriv (ordinaryHypergeometric a b c))
      (deriv (deriv (ordinaryHypergeometric a b c)) w) w := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  have hev : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 w]
      fun ζ ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) ζ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show w ∈ Metric.ball (0 : ℂ) 1 by
      simpa [Metric.mem_ball, dist_zero_right] using hw)] with ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    exact deriv_ordinaryHypergeometric a b hc hζ
  have hd := (hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hw).const_mul (a * b / c)
  have hd' := hd.congr_of_eventuallyEq hev
  have hd_eq : deriv (deriv (ordinaryHypergeometric a b c)) w =
      a * b / c * ((a + 1) * (b + 1) / (c + 1) *
        ordinaryHypergeometric (a + 1 + 1) (b + 1 + 1) (c + 1 + 1) w) := hd'.deriv
  rwa [hd_eq]

private lemma hasDerivAt_deriv_ordinaryHypergeometric_ofReal (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℝ → ℝ} {z' x : ℝ}
    (hz_deriv : HasDerivAt z z' x) (hz_lt : |z x| < 1) :
    HasDerivAt (fun s : ℝ ↦ deriv (ordinaryHypergeometric a b c) (z s : ℂ))
      (deriv (deriv (ordinaryHypergeometric a b c)) (z x : ℂ) * (z' : ℂ)) x := by
  have hnorm : ‖(z x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hz_lt
  have hcomp := (hasDerivAt_deriv_ordinaryHypergeometric a b hc hnorm).comp_ofReal.scomp x hz_deriv
  simpa [Function.comp_def, Complex.real_smul, mul_comm] using hcomp

/-! ### 3. Coordinate Reduction and Exact Hypergeometric Solution -/

/-- **Time-harmonic Rosen–Morse ODE reduction**: under `x = τ / T_w` (`T_w ≠ 0`),
`U(x) = u(T_w x)` satisfies the stationary Klein–Gordon equation
`-u_{\tau\tau} + Q(\tau) u = \omega^2 u` for the Rosen–Morse potential if
and only if `U_{xx} + (A - B \tanh x + C' \sech^2 x) U = 0` with
`A = T_w^2 (\omega^2 - q_0)`, `B = T_w^2 q_1`, `C' = -T_w^2 q_2`. -/
theorem rosenMorse_timeHarmonic_reduction {q₀ q₁ q₂ T_w : ℝ} (hTw : T_w ≠ 0)
    (ω : ℂ) {U : ℝ → ℂ} {x : ℝ} (hU : ContDiffAt ℝ 2 U x) :
    let u : ℝ → ℂ := fun τ ↦ U (τ / T_w)
    let τ : ℝ := T_w * x
    (-deriv (deriv u) τ + (rosenMorsePotential q₀ q₁ q₂ T_w τ : ℂ) * u τ = ω ^ 2 * u τ) ↔
      (deriv (deriv U) x +
        (rosenMorseParamA q₀ T_w ω - rosenMorseParamB q₁ T_w * (Real.tanh x : ℂ) +
          rosenMorseParamC' q₂ T_w * (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ)) * U x = 0) := by
  intro u τ
  have hτ_div : τ / T_w = x := mul_div_cancel_left₀ x hTw
  have hcont_div : ContinuousAt (fun r : ℝ ↦ r / T_w) τ :=
    continuousAt_id.div_const T_w
  have hU_nhd : ∀ᶠ r in 𝓝 τ, ContDiffAt ℝ 2 U (r / T_w) := by
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 U y := hU.eventually (by simp)
    rw [← hτ_div] at hev
    exact hcont_div.eventually hev
  have hscale : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ s / T_w) T_w⁻¹ r := fun r ↦ by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' r).mul_const T_w⁻¹
  have hu_d1_ev : deriv u =ᶠ[𝓝 τ] fun r ↦ deriv U (r / T_w) * (T_w⁻¹ : ℂ) := by
    filter_upwards [hU_nhd] with r hr
    have hU_diff : DifferentiableAt ℝ U (r / T_w) := hr.differentiableAt (by simp)
    have hcomp : HasDerivAt (fun s : ℝ ↦ U (s / T_w))
        (deriv U (r / T_w) * (T_w⁻¹ : ℂ)) r := by
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using
        hU_diff.hasFDerivAt.comp_hasDerivAt r (hscale r)
    exact hcomp.deriv
  have hU'_diff : DifferentiableAt ℝ (deriv U) (τ / T_w) := by
    rw [hτ_div]
    exact (hU.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hu_d2 : deriv (deriv u) τ = deriv (deriv U) x * (T_w⁻¹ : ℂ) ^ 2 := by
    rw [hu_d1_ev.deriv_eq]
    have hcomp : HasDerivAt (fun s : ℝ ↦ deriv U (s / T_w) * (T_w⁻¹ : ℂ))
        (deriv (deriv U) x * (T_w⁻¹ : ℂ) ^ 2) τ := by
      have hc := (hU'_diff.hasFDerivAt.comp_hasDerivAt τ (hscale τ)).mul_const (T_w⁻¹ : ℂ)
      rw [hτ_div] at hc
      simpa [Function.comp_def, Complex.real_smul, sq, mul_comm,
        mul_left_comm, mul_assoc] using hc
    exact hcomp.deriv
  have hu_val : u τ = U x := by dsimp only [u]; rw [hτ_div]
  have hTw_c : (T_w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTw
  rw [hu_d2, hu_val, rosenMorsePotential_def, hτ_div,
    rosenMorseParamA_def, rosenMorseParamB_def, rosenMorseParamC'_def]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
  constructor
  · intro h
    have hmul := congrArg (fun z : ℂ ↦ -((T_w : ℂ) ^ 2 * z)) h
    have hcancel : (T_w : ℂ) ^ 2 * (deriv (deriv U) x * (T_w : ℂ)⁻¹ ^ 2) =
        deriv (deriv U) x := by
      field_simp [hTw_c]
    linear_combination hmul - hcancel
  · intro h
    have hmul := congrArg (fun z : ℂ ↦ -((T_w : ℂ)⁻¹ ^ 2 * z)) h
    have hcancel : (T_w : ℂ)⁻¹ ^ 2 * ((T_w : ℂ) ^ 2 *
        (ω ^ 2 * U x - ((q₀ : ℂ) + (q₁ : ℂ) * (Real.tanh x : ℂ) +
          (q₂ : ℂ) * ((Real.cosh x : ℂ)⁻¹) ^ 2) * U x)) =
        ω ^ 2 * U x - ((q₀ : ℂ) + (q₁ : ℂ) * (Real.tanh x : ℂ) +
          (q₂ : ℂ) * ((Real.cosh x : ℂ)⁻¹) ^ 2) * U x := by
      field_simp [hTw_c]
    linear_combination hmul + hcancel

/-- **Exact hypergeometric solution of the Rosen–Morse barrier**:
for every `x ∈ ℝ` and parameters `(ϖ, μ, σ, A, B, C')` satisfying `4 ϖ^2 = -A - B`,
`μ^2 = -A + B`, `σ (σ + 1) = C'`, and `μ + 1 + n ≠ 0` (`∀ n : ℕ`), the outgoing
function `U(x) = rosenMorseOutgoing ϖ μ σ x` solves
`U_{xx} + (A - B \tanh x + C' \sech^2 x) U = 0`. -/
theorem rosenMorseOutgoing_solves_ode (ϖ μ σ A B C' : ℂ)
    (hϖ : 4 * ϖ ^ 2 = -A - B) (hμ : μ ^ 2 = -A + B) (hσ : σ * (σ + 1) = C')
    (hc : ∀ n : ℕ, (μ + 1) + n ≠ 0) (x : ℝ) :
    let U := rosenMorseOutgoing ϖ μ σ
    deriv (deriv U) x +
      (A - B * (Real.tanh x : ℂ) + C' * (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ)) * U x = 0 := by
  intro U
  let a : ℂ := ϖ + μ / 2 - σ
  let b : ℂ := ϖ + μ / 2 + σ + 1
  let c : ℂ := μ + 1
  let F : ℂ → ℂ := ordinaryHypergeometric a b c
  let y : ℝ → ℝ := rosenMorseCoordY
  let z : ℝ → ℝ := fun s ↦ 1 - rosenMorseCoordY s
  let P₁ : ℝ → ℂ := fun s ↦ (y s : ℂ) ^ ϖ
  let P₂ : ℝ → ℂ := fun s ↦ (z s : ℂ) ^ (μ / 2)
  let P₃ : ℝ → ℂ := fun s ↦ F (z s : ℂ)
  have hy_pos : ∀ s : ℝ, 0 < y s := rosenMorseCoordY_pos
  have hz_pos : ∀ s : ℝ, 0 < z s := one_sub_rosenMorseCoordY_pos
  have hz_abs : ∀ s : ℝ, |z s| < 1 := fun s ↦
    abs_lt.mpr ⟨by linarith [hz_pos s], one_sub_rosenMorseCoordY_lt_one s⟩
  have hP₁_d : ∀ s : ℝ, HasDerivAt P₁ (2 * ϖ * (z s : ℂ) * P₁ s) s := by
    intro s
    refine (hasDerivAt_ofReal_cpow_const_pos
      (hasDerivAt_rosenMorseCoordY s) (hy_pos s) ϖ).congr_deriv ?_
    dsimp only [P₁, y, z]
    push_cast
    calc
      ϖ * (rosenMorseCoordY s : ℂ) ^ (ϖ - 1) *
          (2 * (rosenMorseCoordY s : ℂ) * (1 - (rosenMorseCoordY s : ℂ)))
        = 2 * ϖ * (1 - (rosenMorseCoordY s : ℂ)) *
            ((rosenMorseCoordY s : ℂ) ^ (ϖ - 1) * (rosenMorseCoordY s : ℂ)) := by ring
      _ = 2 * ϖ * (1 - (rosenMorseCoordY s : ℂ)) * (rosenMorseCoordY s : ℂ) ^ ϖ := by
            rw [cpow_sub_one_mul_self_of_pos (hy_pos s) ϖ]
  have hP₂_d : ∀ s : ℝ, HasDerivAt P₂ (-μ * (y s : ℂ) * P₂ s) s := by
    intro s
    refine (hasDerivAt_ofReal_cpow_const_pos (hasDerivAt_one_sub_rosenMorseCoordY s)
      (hz_pos s) (μ / 2)).congr_deriv ?_
    have hcp := cpow_sub_one_mul_self_of_pos (hz_pos s) (μ / 2)
    dsimp only [z] at hcp
    push_cast at hcp
    dsimp only [P₂, y, z]
    push_cast
    calc
      μ / 2 * (1 - (rosenMorseCoordY s : ℂ)) ^ (μ / 2 - 1) *
          (-2 * (1 - (rosenMorseCoordY s : ℂ)) * (rosenMorseCoordY s : ℂ))
        = -μ * (rosenMorseCoordY s : ℂ) *
            ((1 - (rosenMorseCoordY s : ℂ)) ^ (μ / 2 - 1) * (1 - (rosenMorseCoordY s : ℂ))) := by
            ring
      _ = -μ * (rosenMorseCoordY s : ℂ) * (1 - (rosenMorseCoordY s : ℂ)) ^ (μ / 2) := by
            rw [hcp]
  have hP₁₂_d : ∀ s : ℝ, HasDerivAt (fun r ↦ P₁ r * P₂ r)
      ((2 * ϖ * (z s : ℂ) - μ * (y s : ℂ)) * (P₁ s * P₂ s)) s := fun s ↦
    ((hP₁_d s).fun_mul (hP₂_d s)).congr_deriv (by ring)
  have hP₃_d : ∀ s : ℝ, HasDerivAt P₃
      (-2 * (z s : ℂ) * (y s : ℂ) * deriv F (z s : ℂ)) s := by
    intro s
    refine (hasDerivAt_ordinaryHypergeometric_ofReal a b hc
      (hasDerivAt_one_sub_rosenMorseCoordY s) (hz_abs s)).congr_deriv ?_
    dsimp only [y, z]
    push_cast; ring
  have hU_d1 : deriv U = fun s ↦
      (P₁ s * P₂ s) *
        ((2 * ϖ * (z s : ℂ) - μ * (y s : ℂ)) * P₃ s -
          2 * (z s : ℂ) * (y s : ℂ) * deriv F (z s : ℂ)) := by
    ext s
    have hfun : U = fun r ↦ P₁ r * P₂ r * P₃ r := funext fun r ↦ by
      simp [U, rosenMorseOutgoing_def, P₁, P₂, P₃, y, z, F, a, b, c]
    rw [hfun]
    exact (((hP₁₂_d s).fun_mul (hP₃_d s)).congr_deriv (by ring)).deriv
  have hy_c : HasDerivAt (fun s : ℝ ↦ (y s : ℂ)) (2 * (y x : ℂ) * (z x : ℂ)) x := by
    simpa [y, z] using (hasDerivAt_rosenMorseCoordY x).ofReal_comp
  have hz_c : HasDerivAt (fun s : ℝ ↦ (z s : ℂ)) (-2 * (z x : ℂ) * (y x : ℂ)) x := by
    simpa [y, z] using (hasDerivAt_one_sub_rosenMorseCoordY x).ofReal_comp
  have hF'_d : HasDerivAt (fun s : ℝ ↦ deriv F (z s : ℂ))
      (-2 * (z x : ℂ) * (y x : ℂ) * deriv (deriv F) (z x : ℂ)) x := by
    refine (hasDerivAt_deriv_ordinaryHypergeometric_ofReal a b hc
      (hasDerivAt_one_sub_rosenMorseCoordY x) (hz_abs x)).congr_deriv ?_
    dsimp only [y, z]
    push_cast; ring
  have hbr_d : HasDerivAt
      (fun s : ℝ ↦ (2 * ϖ * (z s : ℂ) - μ * (y s : ℂ)) * P₃ s -
        2 * (z s : ℂ) * (y s : ℂ) * deriv F (z s : ℂ))
      ((2 * ϖ * (-2 * (z x : ℂ) * (y x : ℂ)) - μ * (2 * (y x : ℂ) * (z x : ℂ))) * P₃ x +
        (2 * ϖ * (z x : ℂ) - μ * (y x : ℂ)) *
          (-2 * (z x : ℂ) * (y x : ℂ) * deriv F (z x : ℂ)) -
        ((2 * (-2 * (z x : ℂ) * (y x : ℂ)) * (y x : ℂ) +
            2 * (z x : ℂ) * (2 * (y x : ℂ) * (z x : ℂ))) * deriv F (z x : ℂ) +
          2 * (z x : ℂ) * (y x : ℂ) *
            (-2 * (z x : ℂ) * (y x : ℂ) * deriv (deriv F) (z x : ℂ)))) x := by
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * ϖ * (z s : ℂ) - μ * (y s : ℂ))
        (2 * ϖ * (-2 * (z x : ℂ) * (y x : ℂ)) - μ * (2 * (y x : ℂ) * (z x : ℂ))) x :=
      (hz_c.const_mul (2 * ϖ)).fun_sub (hy_c.const_mul μ)
    have hd_zy : HasDerivAt (fun s : ℝ ↦ 2 * (z s : ℂ) * (y s : ℂ))
        (2 * (-2 * (z x : ℂ) * (y x : ℂ)) * (y x : ℂ) +
          2 * (z x : ℂ) * (2 * (y x : ℂ) * (z x : ℂ))) x :=
      (hz_c.const_mul 2).fun_mul hy_c
    exact (hd_lin.fun_mul (hP₃_d x)).fun_sub (hd_zy.fun_mul hF'_d)
  have hU_d2 : deriv (deriv U) x =
      (P₁ x * P₂ x) *
        (((2 * ϖ * (z x : ℂ) - μ * (y x : ℂ)) ^ 2 -
            2 * (2 * ϖ + μ) * (z x : ℂ) * (y x : ℂ)) * P₃ x +
          4 * (z x : ℂ) * (y x : ℂ) *
            (((y x : ℂ) - (z x : ℂ)) - (2 * ϖ * (z x : ℂ) - μ * (y x : ℂ))) *
              deriv F (z x : ℂ) +
          4 * (z x : ℂ) ^ 2 * (y x : ℂ) ^ 2 * deriv (deriv F) (z x : ℂ)) := by
    rw [hU_d1]
    refine ((hP₁₂_d x).fun_mul hbr_d).deriv.trans ?_
    ring
  have hhg_ode : (z x : ℂ) * (1 - (z x : ℂ)) * deriv (deriv F) (z x : ℂ) +
      (c - (a + b + 1) * (z x : ℂ)) * deriv F (z x : ℂ) - a * b * F (z x : ℂ) = 0 :=
    ordinaryHypergeometric_ode a b hc (by simpa [Complex.norm_real] using hz_abs x)
  have hy_sub_z : (y x : ℂ) = 1 - (z x : ℂ) := by
    have hz_def : z x = 1 - y x := rfl
    have hz_c : (z x : ℂ) = 1 - (y x : ℂ) := by exact_mod_cast hz_def
    linear_combination hz_c
  have hU_val : U x = P₁ x * P₂ x * P₃ x := by
    simp [U, rosenMorseOutgoing_def, P₁, P₂, P₃, y, z, F, a, b, c]
  have htanh_c : (Real.tanh x : ℂ) = 1 - 2 * (z x : ℂ) := by
    have ht : Real.tanh x = 2 * y x - 1 := tanh_eq_two_y_sub_one x
    have ht_c : (Real.tanh x : ℂ) = 2 * (y x : ℂ) - 1 := by exact_mod_cast ht
    linear_combination ht_c + 2 * hy_sub_z
  have hsech_c : (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) = 4 * (z x : ℂ) * (1 - (z x : ℂ)) := by
    have hs : (Real.cosh x)⁻¹ ^ 2 = 4 * y x * (1 - y x) := sech_sq_eq_four_y_one_sub_y x
    have hs_c : (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) = 4 * (y x : ℂ) * (1 - (y x : ℂ)) := by
      exact_mod_cast hs
    rw [hs_c, hy_sub_z]; ring
  rw [hU_d2, hU_val, htanh_c, hsech_c]
  change P₁ x * P₂ x *
      (((2 * ϖ * (z x : ℂ) - μ * (y x : ℂ)) ^ 2 -
          2 * (2 * ϖ + μ) * (z x : ℂ) * (y x : ℂ)) * F (z x : ℂ) +
        4 * (z x : ℂ) * (y x : ℂ) *
          (((y x : ℂ) - (z x : ℂ)) - (2 * ϖ * (z x : ℂ) - μ * (y x : ℂ))) *
            deriv F (z x : ℂ) +
        4 * (z x : ℂ) ^ 2 * (y x : ℂ) ^ 2 * deriv (deriv F) (z x : ℂ)) +
    (A - B * (1 - 2 * (z x : ℂ)) + C' * (4 * (z x : ℂ) * (1 - (z x : ℂ)))) *
      (P₁ x * P₂ x * F (z x : ℂ)) = 0
  rw [hy_sub_z]
  have hab : a * b = (ϖ + μ / 2) * (ϖ + μ / 2 + 1) - σ * (σ + 1) := by
    dsimp only [a, b]; ring
  have habc : c - (a + b + 1) * (z x : ℂ) =
      ((1 - (z x : ℂ)) - (z x : ℂ)) - (2 * ϖ * (z x : ℂ) - μ * (1 - (z x : ℂ))) := by
    dsimp only [a, b, c]; ring
  have hquad : (2 * ϖ * (z x : ℂ) - μ * (1 - (z x : ℂ))) ^ 2 -
      2 * (2 * ϖ + μ) * (z x : ℂ) * (1 - (z x : ℂ)) +
      (A - B * (1 - 2 * (z x : ℂ)) + C' * (4 * (z x : ℂ) * (1 - (z x : ℂ)))) =
      4 * (z x : ℂ) * (1 - (z x : ℂ)) * (-(a * b)) := by
    rw [hab]
    linear_combination
      (z x : ℂ) * hϖ + (1 - (z x : ℂ)) * hμ -
        4 * (z x : ℂ) * (1 - (z x : ℂ)) * hσ
  calc
    P₁ x * P₂ x *
        (((2 * ϖ * (z x : ℂ) - μ * (1 - (z x : ℂ))) ^ 2 -
            2 * (2 * ϖ + μ) * (z x : ℂ) * (1 - (z x : ℂ))) * F (z x : ℂ) +
          4 * (z x : ℂ) * (1 - (z x : ℂ)) *
            (((1 - (z x : ℂ)) - (z x : ℂ)) - (2 * ϖ * (z x : ℂ) - μ * (1 - (z x : ℂ)))) *
              deriv F (z x : ℂ) +
          4 * (z x : ℂ) ^ 2 * (1 - (z x : ℂ)) ^ 2 * deriv (deriv F) (z x : ℂ)) +
      (A - B * (1 - 2 * (z x : ℂ)) + C' * (4 * (z x : ℂ) * (1 - (z x : ℂ)))) *
        (P₁ x * P₂ x * F (z x : ℂ))
      = P₁ x * P₂ x *
          (((2 * ϖ * (z x : ℂ) - μ * (1 - (z x : ℂ))) ^ 2 -
              2 * (2 * ϖ + μ) * (z x : ℂ) * (1 - (z x : ℂ)) +
              (A - B * (1 - 2 * (z x : ℂ)) + C' * (4 * (z x : ℂ) * (1 - (z x : ℂ))))) *
              F (z x : ℂ) +
            4 * (z x : ℂ) * (1 - (z x : ℂ)) * (c - (a + b + 1) * (z x : ℂ)) *
              deriv F (z x : ℂ) +
            4 * (z x : ℂ) ^ 2 * (1 - (z x : ℂ)) ^ 2 * deriv (deriv F) (z x : ℂ)) := by
          rw [habc]; ring
    _ = 4 * (z x : ℂ) * (1 - (z x : ℂ)) * P₁ x * P₂ x *
          ((z x : ℂ) * (1 - (z x : ℂ)) * deriv (deriv F) (z x : ℂ) +
            (c - (a + b + 1) * (z x : ℂ)) * deriv F (z x : ℂ) - a * b * F (z x : ℂ)) := by
          rw [hquad]; ring
    _ = 0 := by rw [hhg_ode, mul_zero]

/-! ### 4. Rigid-Ground Resonance Condition and Barrier Geometry -/

/-- **Rigid-ground resonance condition**: because
`y_g = \frac12 (1 + \tanh(\tau_g / T_w)) \in (0, 1)` makes the prefactors `y_g^\varpi` and
`(1 - y_g)^{\mu/2}` strictly nonzero for all complex parameters, the rigid-ground boundary
condition `U(\tau_g / T_w) = 0` holds if and only if `F(\omega) = rosenMorseResonanceFn = 0`. -/
theorem rosenMorseOutgoing_ground_zero_iff (ϖ μ σ : ℂ) (τ_g T_w : ℝ) :
    rosenMorseOutgoing ϖ μ σ (τ_g / T_w) = 0 ↔
      rosenMorseResonanceFn ϖ μ σ τ_g T_w = 0 := by
  rw [rosenMorseOutgoing_def, rosenMorseResonanceFn_def]
  have hy_ne : (rosenMorseCoordY (τ_g / T_w) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rosenMorseCoordY_pos _).ne'
  have h1my_ne : ((1 - rosenMorseCoordY (τ_g / T_w) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_sub_rosenMorseCoordY_pos _).ne'
  have hp1 : ((rosenMorseCoordY (τ_g / T_w) : ℂ) ^ ϖ) ≠ 0 := by
    intro h
    exact hy_ne ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hp2 : (((1 - rosenMorseCoordY (τ_g / T_w) : ℝ) : ℂ) ^ (μ / 2)) ≠ 0 := by
    intro h
    exact h1my_ne ((Complex.cpow_eq_zero_iff _ _).mp h).1
  simp only [mul_eq_zero, hp1, hp2, false_or]

/-- **Upper bound of the Rosen–Morse cut-off barrier**: for `q_2 > 0`, the potential
`Q(\tau) = q_0 + q_1 \tanh(\tau / T_w) + q_2 \sech^2(\tau / T_w)` never exceeds the
barrier top `Q_{\max} = q_0 + q_2 + q_1^2 / (4 q_2)`. -/
theorem rosenMorsePotential_le_barrierTop {q₀ q₁ q₂ : ℝ} (hq₂ : 0 < q₂) (T_w τ : ℝ) :
    rosenMorsePotential q₀ q₁ q₂ T_w τ ≤ rosenMorseBarrierTop q₀ q₁ q₂ := by
  rw [rosenMorsePotential_def, rosenMorseBarrierTop_def]
  have hc_ne : Real.cosh (τ / T_w) ≠ 0 := (Real.cosh_pos _).ne'
  have hid := Real.cosh_sq_sub_sinh_sq (τ / T_w)
  have hsech : (Real.cosh (τ / T_w))⁻¹ ^ 2 = 1 - (Real.tanh (τ / T_w)) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc_ne]; linarith
  rw [hsech]
  have hsq : 0 ≤ q₂ * (Real.tanh (τ / T_w) - q₁ / (2 * q₂)) ^ 2 :=
    mul_nonneg hq₂.le (sq_nonneg _)
  have hq₂_ne : q₂ ≠ 0 := hq₂.ne'
  have hid2 : q₀ + q₂ + q₁ ^ 2 / (4 * q₂) -
      (q₀ + q₁ * Real.tanh (τ / T_w) + q₂ * (1 - (Real.tanh (τ / T_w)) ^ 2)) =
      q₂ * (Real.tanh (τ / T_w) - q₁ / (2 * q₂)) ^ 2 := by
    field_simp [hq₂_ne]; ring
  linarith

/-- **Barrier-top attainment**: when `q_2 > 0`, `|q_1| < 2 q_2`, and `T_w ≠ 0`, there exists a
unique barrier peak `\tau_{\max}` with `\tanh(\tau_{\max} / T_w) = q_1 / (2 q_2)` at which
`Q(\tau_{\max}) = Q_{\max}`. -/
theorem rosenMorsePotential_eq_barrierTop_at {q₀ q₁ q₂ T_w : ℝ}
    (hq₂ : 0 < q₂) (hq₁ : |q₁| < 2 * q₂) (hTw : T_w ≠ 0) :
    ∃ τ_max : ℝ,
      Real.tanh (τ_max / T_w) = q₁ / (2 * q₂) ∧
      rosenMorsePotential q₀ q₁ q₂ T_w τ_max = rosenMorseBarrierTop q₀ q₁ q₂ := by
  let r : ℝ := q₁ / (2 * q₂)
  have hr_abs : |r| < 1 := by
    dsimp only [r]
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * q₂), div_lt_one (by linarith)]
    exact hq₁
  have hr_gt : -1 < r := (abs_lt.mp hr_abs).1
  have hr_lt : r < 1 := (abs_lt.mp hr_abs).2
  let τ_max : ℝ := T_w * ((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)))
  have ht_max : Real.tanh (τ_max / T_w) = r := by
    have hdiv : τ_max / T_w = (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) :=
      mul_div_cancel_left₀ _ hTw
    rw [hdiv, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos1 : 0 < 1 + r := by linarith
    have hpos2 : 0 < 1 - r := by linarith
    have hratio_pos : 0 < (1 + r) / (1 - r) := div_pos hpos1 hpos2
    have hexp_pos : Real.exp ((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) =
        Real.sqrt ((1 + r) / (1 - r)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hratio_pos, ← Real.sqrt_eq_rpow]
    have hexp_neg : Real.exp (-((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)))) =
        (Real.sqrt ((1 + r) / (1 - r)))⁻¹ := by
      rw [Real.exp_neg, hexp_pos]
    rw [hexp_pos, hexp_neg]
    have hmul_self : Real.sqrt ((1 + r) / (1 - r)) * Real.sqrt ((1 + r) / (1 - r)) =
        (1 + r) / (1 - r) := Real.mul_self_sqrt hratio_pos.le
    have hsqrt_ne : Real.sqrt ((1 + r) / (1 - r)) ≠ 0 := (Real.sqrt_pos.mpr hratio_pos).ne'
    have h1mr : 1 - r ≠ 0 := hpos2.ne'
    have hden_ne :
        Real.sqrt ((1 + r) / (1 - r)) + (Real.sqrt ((1 + r) / (1 - r)))⁻¹ ≠ 0 := by
      positivity
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_iff hden_ne]
    have hsq_elim : (Real.sqrt ((1 + r) / (1 - r)) - (Real.sqrt ((1 + r) / (1 - r)))⁻¹) *
        Real.sqrt ((1 + r) / (1 - r)) =
        r * ((Real.sqrt ((1 + r) / (1 - r)) + (Real.sqrt ((1 + r) / (1 - r)))⁻¹) *
          Real.sqrt ((1 + r) / (1 - r))) := by
      rw [sub_mul, add_mul, inv_mul_cancel₀ hsqrt_ne, hmul_self]
      field_simp [h1mr]; ring
    exact mul_right_cancel₀ hsqrt_ne (by linarith)
  refine ⟨τ_max, ht_max, ?_⟩
  rw [rosenMorsePotential_def, rosenMorseBarrierTop_def]
  have hc_ne : Real.cosh (τ_max / T_w) ≠ 0 := (Real.cosh_pos _).ne'
  have hid := Real.cosh_sq_sub_sinh_sq (τ_max / T_w)
  have hsech : (Real.cosh (τ_max / T_w))⁻¹ ^ 2 = 1 - (Real.tanh (τ_max / T_w)) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc_ne]; linarith
  rw [hsech, ht_max]
  dsimp only [r]
  have hq₂_ne : q₂ ≠ 0 := hq₂.ne'
  field_simp [hq₂_ne]; ring

/-- **Asymptotic plateaus of the Rosen–Morse potential**: for `T_w > 0`, `Q(\tau)` approaches
the thermospheric plateau `q_0 + q_1` as `\tau \to +\infty` and the lower-atmosphere plateau
`q_0 - q_1` as `\tau \to -\infty`. -/
theorem rosenMorsePotential_tendsto_plateaus (q₀ q₁ q₂ : ℝ) {T_w : ℝ} (hTw : 0 < T_w) :
    Tendsto (rosenMorsePotential q₀ q₁ q₂ T_w) atTop (𝓝 (q₀ + q₁)) ∧
      Tendsto (rosenMorsePotential q₀ q₁ q₂ T_w) atBot (𝓝 (q₀ - q₁)) := by
  have hcosh_top : Tendsto Real.cosh atTop atTop := by
    have hfun : Real.cosh = fun x ↦ (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
    rw [hfun]
    exact Filter.Tendsto.atTop_div_const (by norm_num)
      (tendsto_atTop_mono (fun x ↦ le_add_of_nonneg_right (Real.exp_pos (-x)).le)
        Real.tendsto_exp_atTop)
  have hcosh_bot : Tendsto Real.cosh atBot atTop := by
    have hfun : Real.cosh = fun x ↦ Real.cosh (-x) := funext fun x ↦ (Real.cosh_neg x).symm
    rw [hfun]
    exact hcosh_top.comp tendsto_neg_atBot_atTop
  have htanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
    have hfun : Real.tanh = fun x ↦ 1 - 2 * Real.exp (-2 * x) / (1 + Real.exp (-2 * x)) := by
      ext x
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have hexp_ne : Real.exp x ≠ 0 := hexp_pos.ne'
      have hmul : Real.exp (-2 * x) = (Real.exp (-x)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      have hden1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
      have hden2 : 1 + ((Real.exp x)⁻¹) ^ 2 ≠ 0 := by positivity
      rw [hmul, hneg]
      field
    rw [hfun]
    have hlin : Tendsto (fun x : ℝ ↦ -2 * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hfrac : Tendsto (fun x : ℝ ↦ 2 * Real.exp (-2 * x) / (1 + Real.exp (-2 * x))) atTop
        (𝓝 (2 * 0 / (1 + 0))) :=
      (hexp0.const_mul 2).div (tendsto_const_nhds.add hexp0) (by norm_num)
    simpa using tendsto_const_nhds.sub hfrac
  have htanh_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    have hfun : Real.tanh = fun x ↦ -Real.tanh (-x) := funext fun x ↦ by rw [Real.tanh_neg, neg_neg]
    rw [hfun]
    simpa using (htanh_top.comp tendsto_neg_atBot_atTop).neg
  have hdiv_top : Tendsto (fun τ : ℝ ↦ τ / T_w) atTop atTop :=
    Filter.Tendsto.atTop_div_const hTw tendsto_id
  have hdiv_bot : Tendsto (fun τ : ℝ ↦ τ / T_w) atBot atBot :=
    Filter.Tendsto.atBot_div_const hTw tendsto_id
  have hsech_top : Tendsto (fun τ : ℝ ↦ (Real.cosh (τ / T_w))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (hcosh_top.comp hdiv_top)).pow 2
  have hsech_bot : Tendsto (fun τ : ℝ ↦ (Real.cosh (τ / T_w))⁻¹ ^ 2) atBot (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (hcosh_bot.comp hdiv_bot)).pow 2
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (rosenMorsePotential q₀ q₁ q₂ T_w) atTop
        (𝓝 (q₀ + q₁ * 1 + q₂ * 0)) :=
      (tendsto_const_nhds.add ((htanh_top.comp hdiv_top).const_mul q₁)).add
        (hsech_top.const_mul q₂)
    simpa [rosenMorsePotential] using hlim
  · have hlim : Tendsto (rosenMorsePotential q₀ q₁ q₂ T_w) atBot
        (𝓝 (q₀ + q₁ * (-1) + q₂ * 0)) :=
      (tendsto_const_nhds.add ((htanh_bot.comp hdiv_bot).const_mul q₁)).add
        (hsech_bot.const_mul q₂)
    simpa [rosenMorsePotential, sub_eq_add_neg] using hlim

end Papers.arxiv_2610_07073
