module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Zigelman, Gilad Israel, Yizhar Or,
   Yuli Starosvetsky, "Passive Vibration-Driven Locomotion", arXiv:2602.16277 (v1),
   https://arxiv.org/abs/2602.16277v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Arg
public import Papers.arxiv_2602_16277.AsymmetricDampingFourier
public import Papers.arxiv_2602_16277.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory (2:1) Parametric Resonance: Multi-Scale Complexification and Slow-Flow Derivation

Formalization of Subsection 4.1 ("Multi-scale expansion and derivation of the slow-flow model") of
Anna Zigelman, Gilad Israel, Yizhar Or, and Yuli Starosvetsky,
*Passive Vibration-Driven Locomotion* (`arXiv:2602.16277v1`, `2026-02-18`,
`manuscript.tex`) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_16277`:
* **Complexification & two-scale operator**: `oscDetunedPhase_eq`, `hasDerivAt_twoScale`,
  `complexify_re`, `complexify_im`, `complexify_neg_im`, `complexify_eq17_sign_mismatch`,
  `hasDerivAt_complexify`, `complexify_cubic_sixth`, `complexify_im_mul_re_sq`,
  `complexify_cubic_neg_two_thirds`.
* **Fast-time modes & capsule velocity**: `hasDerivAt_fastTimeMode`,
  `fastTimeMode_eq_of_hasDerivAt`, `complexify_polar_im`, `fastTimeMode_im_eq_norm_sin`,
  `hasDerivAt_capsuleFastVel`, `hasDerivAt_capsuleFastVel_slowTime`.
* **Secular harmonic extraction & autonomous slow-flow**: `oscEq23Forcing`, `oscEq23Forcing_def`,
  `oscSlowFlowNonautRHS`, `oscSlowFlowNonautRHS_def`, `oscSlowFlowRHS`, `oscSlowFlowRHS_def`,
  `oscSlowFlowRHS_zero`, `oscSlowFlowRHS_neg`, `secularHarmonic_oscEq23Forcing`,
  `secularHarmonic_oscEq23Forcing_eq_zero_iff`, `secularHarmonic_eq23_zero_deriv_mismatch`,
  `hasDerivAt_oscSlowFlowNonaut_iff_autonomous`.
* **Capsule slow-drift averaging**: `oscEq28OscillatoryPart`, `oscEq28OscillatoryPart_def`,
  `oscEq18_to_oscEq28_identity`, `phaseAverage_oscEq28OscillatoryPart`,
  `phaseAverage_eq23_periodic_im_zero`, `phaseAverage_eq28_secular_eq_driftFourierD0`,
  `phaseAverage_eq28_secular_eq_driftFourierD0Ext`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2602.16277v1`):
- Subsection 4.1 (`\label{E:11}`, `\label{E:13}`–`\label{E:30}`, lines 291–422):
  - `\label{E:11}`, `\label{E:13}`–`\label{E:18}` (lines 291–351): `oscDetunedPhase_eq`,
    `hasDerivAt_twoScale`, `complexify_re`, `complexify_im`, `complexify_neg_im`,
    `complexify_eq17_sign_mismatch`, `hasDerivAt_complexify`, `complexify_cubic_sixth`,
    `complexify_im_mul_re_sq`, `complexify_cubic_neg_two_thirds`.
  - `\label{E:15}`, `\label{E:19}`–`\label{E:22}` (lines 324–368): `hasDerivAt_fastTimeMode`,
    `fastTimeMode_eq_of_hasDerivAt`, `complexify_polar_im`, `fastTimeMode_im_eq_norm_sin`,
    `hasDerivAt_capsuleFastVel`, `hasDerivAt_capsuleFastVel_slowTime`.
  - `\label{E:23}`–`\label{E:26}` (lines 370–389): `oscEq23Forcing`, `oscSlowFlowNonautRHS`,
    `oscSlowFlowRHS`, `secularHarmonic_oscEq23Forcing`,
    `secularHarmonic_oscEq23Forcing_eq_zero_iff`, `secularHarmonic_eq23_zero_deriv_mismatch`,
    `hasDerivAt_oscSlowFlowNonaut_iff_autonomous`.
  - `\label{E:27}`–`\label{E:30}` (lines 392–421): `oscEq28OscillatoryPart`,
    `oscEq18_to_oscEq28_identity`, `phaseAverage_oscEq28OscillatoryPart`,
    `phaseAverage_eq23_periodic_im_zero`, `phaseAverage_eq28_secular_eq_driftFourierD0`,
    `phaseAverage_eq28_secular_eq_driftFourierD0Ext`.
- Section 3 (`\label{S:3}`, lines 253–270): Case 2 benchmark parameters ($P = 8, \xi = 1,
  \sigma = 0$) used in `secularHarmonic_eq23_zero_deriv_mismatch`.

## Formalization Notes

Two typographical slips in Subsection 4.1 of `manuscript.tex`
(`arXiv:2602.16277v1`):
- **Eq. (17) (`\label{E:17}`, line 337)**: prints $-i((\Psi_0 - \bar\Psi_0)/2)$ (which equals
  $+\Theta_0$) in place of $+i((\Psi_0 - \bar\Psi_0)/2) = -\Theta_0$, and prints a trailing minus
  sign before $-\frac{i}{48}(\cdots)$. Both are corrected in Eqs. (23)–(24) (`\label{E:23}`,
  lines 373, 380); witnessed by `complexify_neg_im` and
  `complexify_eq17_sign_mismatch`.
- **Eq. (23) (`\label{E:23}`, line 372)**: prints $-(\partial_{t_0}\varphi) e^{i t_0}$ in place of
  $-(\partial_{t_1}\varphi) e^{i t_0}$ (since $\varphi = \varphi(t_1)$ depends only on $t_1$, a
  literal fast-time derivative $\partial_{t_0}\varphi$ would vanish identically); witnessed by
  `secularHarmonic_eq23_zero_deriv_mismatch` at $P = 8, \xi = 1, \sigma = 0, t_1 = 0, \varphi = 1$.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2602_16277

open Dynamics

/-! ### Complexification and Two-Scale Expansion -/

section ComplexificationAndMultiScale

/-- Near `(2:1)` parametric resonance ($\omega = 2 + \varepsilon\sigma$, $t_1 = \varepsilon t$),
the forcing phase decomposes as $(2 + \varepsilon\sigma) t = 2 t + \sigma (\varepsilon t)$. -/
theorem oscDetunedPhase_eq (σ ε t : ℝ) : (2 + ε * σ) * t = 2 * t + σ * (ε * t) := by ring

/-- Two-scale total time-derivative chain rule $\frac{d}{dt} F(t, \varepsilon t) =
\partial_{t_0} F(t, \varepsilon t) + \varepsilon\,\partial_{t_1} F(t, \varepsilon t)$ for any
Fréchet-differentiable two-scale field $F : \mathbb{R} \times \mathbb{R} \to E$. -/
theorem hasDerivAt_twoScale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {DF : ℝ × ℝ →L[ℝ] E} {ε t : ℝ} (hF : HasFDerivAt F DF (t, ε * t)) :
    HasDerivAt (fun s : ℝ ↦ F (s, ε * s)) (DF (1, 0) + ε • DF (0, 1)) t := by
  let L : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod (ε • ContinuousLinearMap.id ℝ ℝ)
  have hpair : HasDerivAt L (L 1) t := L.hasDerivAt
  refine (hF.comp_hasDerivAt t hpair).congr_deriv ?_
  have hsplit : L 1 = (1, 0) + ε • (0, 1) := by ext <;> simp [L]
  rw [hsplit, map_add, map_smul]

/-- Real-part complexification identity $\Theta' = \frac{1}{2}(\Psi + \bar\Psi)$. -/
theorem complexify_re (Ψ : ℂ) : (Ψ.re : ℂ) = (1 / 2 : ℂ) * (Ψ + star Ψ) := by
  apply Complex.ext <;> simp; ring

/-- Imaginary-part complexification identity $\Theta = -\frac{i}{2}(\Psi - \bar\Psi)$. -/
theorem complexify_im (Ψ : ℂ) : (Ψ.im : ℂ) = -(Complex.I / 2) * (Ψ - star Ψ) := by
  apply Complex.ext <;> simp; ring

/-- Sign-flipped imaginary-part identity $-\Theta = +\frac{i}{2}(\Psi - \bar\Psi)$. -/
theorem complexify_neg_im (Ψ : ℂ) : -(Ψ.im : ℂ) = (Complex.I / 2) * (Ψ - star Ψ) := by
  rw [complexify_im]; ring

/-- Concrete sign-mismatch witness for the complexified $-\Theta$ term: at $\Psi = i$,
$-\mathrm{Im}\,\Psi = -1$ whereas $-i(\Psi - \bar\Psi)/2 = +1$. -/
theorem complexify_eq17_sign_mismatch :
    -((Complex.I).im : ℂ) ≠ -Complex.I * ((Complex.I - star Complex.I) / 2) := by
  simp [Complex.ext_iff]; norm_num

/-- Complexification derivative identity: for $\Psi = \Theta' + i\Theta$, we have
$\Psi' = (\Theta'' + \Theta) + i\Psi$, equivalently $\Psi' - i\Psi = \Theta'' + \Theta$. -/
theorem hasDerivAt_complexify {Θ Θd : ℝ → ℝ} {Θdd t : ℝ}
    (hΘ : HasDerivAt Θ (Θd t) t) (hΘd : HasDerivAt Θd Θdd t) :
    HasDerivAt (fun s ↦ (Θd s : ℂ) + Complex.I * (Θ s : ℂ))
      (((Θdd + Θ t : ℝ) : ℂ) + Complex.I * ((Θd t : ℂ) + Complex.I * (Θ t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (Θd s : ℂ)) (Θdd : ℂ) t := hΘd.ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (Θ s : ℂ)) (Complex.I * (Θd t : ℂ)) t :=
    hΘ.ofReal_comp.const_mul Complex.I
  refine (h1.add h2).congr_deriv ?_
  apply Complex.ext <;> simp

private lemma complex_mul_star_eq_norm_sq (Ψ : ℂ) : Ψ * star Ψ = (‖Ψ‖ ^ 2 : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast

/-- Cubic complexification identity expressing $\frac{1}{6}(\mathrm{Im}\,\Psi)^3$ in terms of
$\Psi$, $\bar\Psi$, and $\|\Psi\|^2$. -/
theorem complexify_cubic_sixth (Ψ : ℂ) :
    (1 / 6 : ℂ) * (Ψ.im : ℂ) ^ 3 =
      -(Complex.I / 48) *
        ((star Ψ) ^ 3 - 3 * star Ψ * (‖Ψ‖ ^ 2 : ℂ) + 3 * Ψ * (‖Ψ‖ ^ 2 : ℂ) - Ψ ^ 3) := by
  rw [complexify_im, ← complex_mul_star_eq_norm_sq]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  calc (1 / 6 : ℂ) * (-(Complex.I / 2) * (Ψ - star Ψ)) ^ 3
      = -(1 / 48 : ℂ) * Complex.I ^ 3 * (Ψ - star Ψ) ^ 3 := by ring
    _ = -(Complex.I / 48) *
          ((star Ψ) ^ 3 - 3 * star Ψ * (Ψ * star Ψ) + 3 * Ψ * (Ψ * star Ψ) - Ψ ^ 3) := by
        rw [hI3]; ring

/-- Cubic complexification identity expressing $(\mathrm{Im}\,\Psi)(\mathrm{Re}\,\Psi)^2$ in terms
of $\Psi$, $\bar\Psi$, and $\|\Psi\|^2$. -/
theorem complexify_im_mul_re_sq (Ψ : ℂ) :
    (Ψ.im : ℂ) * (Ψ.re : ℂ) ^ 2 =
      (Complex.I / 8) *
        (-(Ψ ^ 3) - Ψ * (‖Ψ‖ ^ 2 : ℂ) + star Ψ * (‖Ψ‖ ^ 2 : ℂ) + (star Ψ) ^ 3) := by
  rw [complexify_im, complexify_re, ← complex_mul_star_eq_norm_sq]; ring

/-- Cubic complexification identity expressing $-\frac{2}{3}(\mathrm{Im}\,\Psi)^3$ in terms of
$\Psi$, $\bar\Psi$, and $\|\Psi\|^2$. -/
theorem complexify_cubic_neg_two_thirds (Ψ : ℂ) :
    -(2 / 3 : ℂ) * (Ψ.im : ℂ) ^ 3 =
      -(Complex.I / 12) *
        (3 * star Ψ * (‖Ψ‖ ^ 2 : ℂ) - 3 * Ψ * (‖Ψ‖ ^ 2 : ℂ) - (star Ψ) ^ 3 + Ψ ^ 3) := by
  have h := complexify_cubic_sixth Ψ
  calc -(2 / 3 : ℂ) * (Ψ.im : ℂ) ^ 3
      = -4 * ((1 / 6 : ℂ) * (Ψ.im : ℂ) ^ 3) := by ring
    _ = -(Complex.I / 12) *
          (3 * star Ψ * (‖Ψ‖ ^ 2 : ℂ) - 3 * Ψ * (‖Ψ‖ ^ 2 : ℂ) - (star Ψ) ^ 3 + Ψ ^ 3) := by
        rw [h]; ring

/-- The fast-time $O(1)$ mode $\Psi_0(t_0) = \varphi e^{i t_0}$ solves the linear ODE
$\partial_{t_0}\Psi_0 = i\Psi_0$. -/
theorem hasDerivAt_fastTimeMode (φ : ℂ) (t₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ * Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * (φ * Complex.exp (Complex.I * (t₀ : ℂ)))) t₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t₀ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t₀)).const_mul Complex.I
  exact ((h1.cexp).const_mul φ).congr_deriv (by ring)

/-- Uniqueness of solutions to the fast-time $O(1)$ ODE $\partial_{t_0}\Psi_0 = i\Psi_0$:
every global solution has the form $\Psi_0(t_0) = \Psi_0(0) e^{i t_0}$. -/
theorem fastTimeMode_eq_of_hasDerivAt {Ψ₀ : ℝ → ℂ}
    (hΨ : ∀ t₀ : ℝ, HasDerivAt Ψ₀ (Complex.I * Ψ₀ t₀) t₀) (t₀ : ℝ) :
    Ψ₀ t₀ = Ψ₀ 0 * Complex.exp (Complex.I * (t₀ : ℂ)) := by
  let g : ℝ → ℂ := fun s ↦ Ψ₀ s * Complex.exp (-Complex.I * (s : ℂ))
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -Complex.I * (u : ℂ)) (-Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I)
    exact ((hΨ s).mul h1.cexp).congr_deriv (by ring)
  have hconst : g t₀ = g 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t₀ 0
  have hexp : Complex.exp (-Complex.I * (t₀ : ℂ)) * Complex.exp (Complex.I * (t₀ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc Ψ₀ t₀ = g t₀ * Complex.exp (Complex.I * (t₀ : ℂ)) := by
        dsimp [g]; rw [mul_assoc, hexp, mul_one]
    _ = g 0 * Complex.exp (Complex.I * (t₀ : ℂ)) := by rw [hconst]
    _ = Ψ₀ 0 * Complex.exp (Complex.I * (t₀ : ℂ)) := by simp [g]

private lemma exp_I_ofReal_im (θ : ℝ) : (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

/-- Polar trigonometric representation of $-\frac{i}{2}(\Psi_0 - \bar\Psi_0)$ for
$\Psi_0 = a e^{i(t_0 + \delta)}$, yielding $a \sin(t_0 + \delta)$. -/
theorem complexify_polar_im (a δ t₀ : ℝ) :
    -(Complex.I / 2) *
        ((a : ℂ) * Complex.exp (Complex.I * ((t₀ + δ : ℝ) : ℂ)) -
          star ((a : ℂ) * Complex.exp (Complex.I * ((t₀ + δ : ℝ) : ℂ)))) =
      ((a * Real.sin (t₀ + δ) : ℝ) : ℂ) := by
  rw [← complexify_im]
  have him : ((a : ℂ) * Complex.exp (Complex.I * ((t₀ + δ : ℝ) : ℂ))).im =
      a * Real.sin (t₀ + δ) := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, exp_I_ofReal_im]
  rw [him]

/-- Imaginary part of the fast-time mode $\varphi e^{i t_0}$ equals
$\|\varphi\| \sin(t_0 + \arg \varphi)$. -/
theorem fastTimeMode_im_eq_norm_sin (φ : ℂ) (t₀ : ℝ) :
    (φ * Complex.exp (Complex.I * (t₀ : ℂ))).im = ‖φ‖ * Real.sin (t₀ + Complex.arg φ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I φ]
  rw [mul_assoc, ← Complex.exp_add]
  have harg : (Complex.arg φ : ℂ) * Complex.I + Complex.I * (t₀ : ℂ) =
      Complex.I * ((t₀ + Complex.arg φ : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    exp_I_ofReal_im]

/-- Fast-time integration of the $O(\varepsilon)$ capsule velocity equation
$\partial_{t_0} s_0 = a \sin(t_0 + \delta)$ gives $s_0(t_0) = D - a \cos(t_0 + \delta)$. -/
theorem hasDerivAt_capsuleFastVel (D a δ t₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ D - a * Real.cos (s + δ)) (a * Real.sin (t₀ + δ)) t₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s + δ) 1 t₀ := (hasDerivAt_id t₀).add_const δ
  exact ((hasDerivAt_const t₀ D).sub ((h1.cos).const_mul a)).congr_deriv (by ring)

/-- Forcing on the right-hand side of the $O(\varepsilon)$ complexified pendulum equation
evaluated at fast time $t_0$ with complex amplitude $\varphi$ and slow-time derivative
$\varphi_{t_1}$. -/
noncomputable def oscEq23Forcing (P ξ σ t₁ : ℝ) (φ φ_t₁ : ℂ) (t₀ : ℝ) : ℂ :=
  let e := Complex.exp (Complex.I * (t₀ : ℂ))
  let Ψ₀ := φ * e
  let cosω := (Complex.exp (Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) +
    Complex.exp (-Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ))) / 2
  (-φ_t₁ * e + (Complex.I / 2) * (Ψ₀ - star Ψ₀) -
    (Complex.I / 2) * (P : ℂ) * cosω * (Ψ₀ - star Ψ₀) +
    (1 / 6 : ℂ) * (-(Complex.I / 2) * (Ψ₀ - star Ψ₀)) ^ 3 -
    ((ξ / 2 : ℝ) : ℂ) * (Ψ₀ + star Ψ₀))

theorem oscEq23Forcing_def (P ξ σ t₁ : ℝ) (φ φ_t₁ : ℂ) (t₀ : ℝ) :
    oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀ =
      -φ_t₁ * Complex.exp (Complex.I * (t₀ : ℂ)) +
        (Complex.I / 2) * (φ * Complex.exp (Complex.I * (t₀ : ℂ)) -
          star (φ * Complex.exp (Complex.I * (t₀ : ℂ)))) -
        (Complex.I / 2) * (P : ℂ) *
          ((Complex.exp (Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ))) / 2) *
          (φ * Complex.exp (Complex.I * (t₀ : ℂ)) -
            star (φ * Complex.exp (Complex.I * (t₀ : ℂ)))) +
        (1 / 6 : ℂ) * (-(Complex.I / 2) * (φ * Complex.exp (Complex.I * (t₀ : ℂ)) -
          star (φ * Complex.exp (Complex.I * (t₀ : ℂ))))) ^ 3 -
        ((ξ / 2 : ℝ) : ℂ) * (φ * Complex.exp (Complex.I * (t₀ : ℂ)) +
          star (φ * Complex.exp (Complex.I * (t₀ : ℂ)))) := by rfl

/-- Non-autonomous slow-flow right-hand side for the complex amplitude derivative
$\partial_{t_1} \varphi$. -/
noncomputable def oscSlowFlowNonautRHS (P ξ σ t₁ : ℝ) (φ : ℂ) : ℂ :=
  (Complex.I / 2) * φ +
    (Complex.I / 4) * (P : ℂ) * star φ * Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ)) -
    (Complex.I / 16) * (‖φ‖ ^ 2 : ℂ) * φ - ((ξ / 2 : ℝ) : ℂ) * φ

theorem oscSlowFlowNonautRHS_def (P ξ σ t₁ : ℝ) (φ : ℂ) :
    oscSlowFlowNonautRHS P ξ σ t₁ φ =
      (Complex.I / 2) * φ +
        (Complex.I / 4) * (P : ℂ) * star φ * Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ)) -
        (Complex.I / 16) * (‖φ‖ ^ 2 : ℂ) * φ - ((ξ / 2 : ℝ) : ℂ) * φ := by rfl

/-- Autonomous slow-flow right-hand side for the rotating-frame complex amplitude derivative
$\partial_{t_1} \phi$. -/
noncomputable def oscSlowFlowRHS (P ξ σ : ℝ) (φ : ℂ) : ℂ :=
  (Complex.I / 2) * ((1 - σ : ℝ) : ℂ) * φ + (Complex.I / 4) * (P : ℂ) * star φ -
    (Complex.I / 16) * (‖φ‖ ^ 2 : ℂ) * φ - ((ξ / 2 : ℝ) : ℂ) * φ

theorem oscSlowFlowRHS_def (P ξ σ : ℝ) (φ : ℂ) :
    oscSlowFlowRHS P ξ σ φ =
      (Complex.I / 2) * ((1 - σ : ℝ) : ℂ) * φ + (Complex.I / 4) * (P : ℂ) * star φ -
        (Complex.I / 16) * (‖φ‖ ^ 2 : ℂ) * φ - ((ξ / 2 : ℝ) : ℂ) * φ := by rfl

@[simp, grind =]
theorem oscSlowFlowRHS_zero (P ξ σ : ℝ) : oscSlowFlowRHS P ξ σ 0 = 0 := by
  simp [oscSlowFlowRHS_def]

@[simp, grind =]
theorem oscSlowFlowRHS_neg (P ξ σ : ℝ) (φ : ℂ) :
    oscSlowFlowRHS P ξ σ (-φ) = -oscSlowFlowRHS P ξ σ φ := by
  simp only [oscSlowFlowRHS_def, star_neg, norm_neg]; ring

private lemma integral_cexp_int_mul_I {k : ℤ} (hk : k ≠ 0) :
    (∫ t₀ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t₀ : ℂ))) = 0 := by
  let c : ℂ := Complex.I * (k : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  have hderiv : ∀ t₀ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ c⁻¹ * Complex.exp (c * (s : ℂ)))
        (Complex.exp (c * (t₀ : ℂ))) t₀ := fun t₀ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t₀ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t₀)).const_mul c
    exact (h1.cexp.const_mul c⁻¹).congr_deriv (by
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hc, one_mul])
  have hcont : Continuous (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h2pi : c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [c]; push_cast; ring
  rw [h2pi, Complex.exp_int_mul_two_pi_mul_I k]; simp

private lemma star_cexp_I_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

private lemma oscEq23Forcing_mul_cexp_decomp (P ξ σ t₁ : ℝ) (φ φ_t₁ : ℂ) (t₀ : ℝ) :
    oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀ * Complex.exp (-Complex.I * (t₀ : ℂ)) =
      (-φ_t₁ + oscSlowFlowNonautRHS P ξ σ t₁ φ) +
        (-(Complex.I / 4) * (P : ℂ) * φ * Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ)) +
          (Complex.I / 48) * φ ^ 3) * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (t₀ : ℂ)) +
        (-(Complex.I / 2) * star φ - ((ξ / 2 : ℝ) : ℂ) * star φ -
          (Complex.I / 4) * (P : ℂ) * φ * Complex.exp (-Complex.I * ((σ * t₁ : ℝ) : ℂ)) +
          (Complex.I / 16) * (‖φ‖ ^ 2 : ℂ) * star φ) *
          Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (t₀ : ℂ)) +
        ((Complex.I / 4) * (P : ℂ) * star φ * Complex.exp (-Complex.I * ((σ * t₁ : ℝ) : ℂ)) -
          (Complex.I / 48) * (star φ) ^ 3) *
          Complex.exp (Complex.I * ((-4 : ℤ) : ℂ) * (t₀ : ℂ)) := by
  rw [oscEq23Forcing_def, oscSlowFlowNonautRHS_def]
  set e := Complex.exp (Complex.I * (t₀ : ℂ))
  set em := Complex.exp (-Complex.I * (t₀ : ℂ))
  set es := Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ))
  set esm := Complex.exp (-Complex.I * ((σ * t₁ : ℝ) : ℂ))
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hem_inv : em = e⁻¹ := by
    dsimp [e, em]; rw [← Complex.exp_neg]; congr 1; ring
  have hstar : star (φ * e) = star φ * em := by
    rw [star_mul, star_cexp_I_ofReal, mul_comm]
  have he2 : Complex.exp (Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) = e ^ 2 * es := by
    dsimp [e, es]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hem2 : Complex.exp (-Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) = em ^ 2 * esm := by
    dsimp [em, esm]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hk2 : Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (t₀ : ℂ)) = e ^ 2 := by
    dsimp [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hkm2 : Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (t₀ : ℂ)) = em ^ 2 := by
    dsimp [em]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hkm4 : Complex.exp (Complex.I * ((-4 : ℤ) : ℂ) * (t₀ : ℂ)) = em ^ 4 := by
    dsimp [em]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hcubic : (1 / 6 : ℂ) * (-(Complex.I / 2) * (φ * e - star φ * em)) ^ 3 =
      (Complex.I / 48) * (φ * e - star φ * em) ^ 3 := by
    calc (1 / 6 : ℂ) * (-(Complex.I / 2) * (φ * e - star φ * em)) ^ 3
        = -(1 / 48 : ℂ) * Complex.I ^ 3 * (φ * e - star φ * em) ^ 3 := by ring
      _ = (Complex.I / 48) * (φ * e - star φ * em) ^ 3 := by rw [hI3]; ring
  rw [hstar, he2, hem2, hk2, hkm2, hkm4, hcubic, ← complex_mul_star_eq_norm_sq, hem_inv]
  field_simp [he0]
  ring

/-- Secular-term extraction for the $O(\varepsilon)$ complexified pendulum forcing: its $e^{i t_0}$
Fourier harmonic equals
$-\varphi_{t_1} + \mathrm{oscSlowFlowNonautRHS}(P, \xi, \sigma, t_1, \varphi)$. -/
theorem secularHarmonic_oscEq23Forcing (P ξ σ t₁ : ℝ) (φ φ_t₁ : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ t₀ in (0 : ℝ)..(2 * Real.pi),
          oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀ * Complex.exp (-Complex.I * (t₀ : ℂ))) =
      -φ_t₁ + oscSlowFlowNonautRHS P ξ σ t₁ φ := by
  have hint : ∀ (c : ℂ) (k : ℤ),
      IntervalIntegrable (fun t₀ : ℝ ↦ c * Complex.exp (Complex.I * (k : ℂ) * (t₀ : ℂ)))
        volume 0 (2 * Real.pi) := fun c k ↦
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hfn : (fun t₀ : ℝ ↦ oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀ *
        Complex.exp (-Complex.I * (t₀ : ℂ))) =
      fun t₀ : ℝ ↦ (-φ_t₁ + oscSlowFlowNonautRHS P ξ σ t₁ φ) +
        (-(Complex.I / 4) * (P : ℂ) * φ * Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ)) +
          (Complex.I / 48) * φ ^ 3) * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (t₀ : ℂ)) +
        (-(Complex.I / 2) * star φ - ((ξ / 2 : ℝ) : ℂ) * star φ -
          (Complex.I / 4) * (P : ℂ) * φ * Complex.exp (-Complex.I * ((σ * t₁ : ℝ) : ℂ)) +
          (Complex.I / 16) * (‖φ‖ ^ 2 : ℂ) * star φ) *
          Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (t₀ : ℂ)) +
        ((Complex.I / 4) * (P : ℂ) * star φ * Complex.exp (-Complex.I * ((σ * t₁ : ℝ) : ℂ)) -
          (Complex.I / 48) * (star φ) ^ 3) *
          Complex.exp (Complex.I * ((-4 : ℤ) : ℂ) * (t₀ : ℂ)) := by
    funext t₀
    exact oscEq23Forcing_mul_cexp_decomp P ξ σ t₁ φ φ_t₁ t₀
  rw [hfn]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_const.add (hint _ 2)).add (hint _ (-2))) (hint _ (-4)),
    intervalIntegral.integral_add (intervalIntegrable_const.add (hint _ 2)) (hint _ (-2)),
    intervalIntegral.integral_add intervalIntegrable_const (hint _ 2)]
  simp only [intervalIntegral.integral_const_mul,
    integral_cexp_int_mul_I (show (2 : ℤ) ≠ 0 by omega),
    integral_cexp_int_mul_I (show (-2 : ℤ) ≠ 0 by omega),
    integral_cexp_int_mul_I (show (-4 : ℤ) ≠ 0 by omega),
    mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- Vanishing of the $e^{i t_0}$ secular harmonic of `oscEq23Forcing` is equivalent to the
non-autonomous slow-flow condition
$\varphi_{t_1} = \mathrm{oscSlowFlowNonautRHS}(P, \xi, \sigma, t_1, \varphi)$. -/
theorem secularHarmonic_oscEq23Forcing_eq_zero_iff (P ξ σ t₁ : ℝ) (φ φ_t₁ : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ *
        (∫ t₀ in (0 : ℝ)..(2 * Real.pi),
          oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀ * Complex.exp (-Complex.I * (t₀ : ℂ))) = 0 ↔
      φ_t₁ = oscSlowFlowNonautRHS P ξ σ t₁ φ := by
  rw [secularHarmonic_oscEq23Forcing, neg_add_eq_zero, eq_comm]

/-- Concrete witness showing that setting the amplitude derivative $\varphi_{t_1} = 0$ leaves a
nonzero $e^{i t_0}$ secular harmonic at $P = 8$, $\xi = 1$, $\sigma = 0$, $t_1 = 0$, and
$\varphi = 1$, confirming that a nonzero slow-time derivative is essential. -/
theorem secularHarmonic_eq23_zero_deriv_mismatch :
    (2 * Real.pi : ℂ)⁻¹ *
      (∫ t₀ in (0 : ℝ)..(2 * Real.pi),
        oscEq23Forcing 8 1 0 0 1 0 t₀ * Complex.exp (-Complex.I * (t₀ : ℂ))) ≠ 0 := by
  rw [secularHarmonic_oscEq23Forcing, neg_zero, zero_add, oscSlowFlowNonautRHS_def]
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- Exact ODE equivalence under the rotating-frame transformation
$\varphi(t_1) = \phi(t_1) e^{i\sigma t_1 / 2}$ between the non-autonomous slow-flow equation and
the autonomous slow-flow equation. -/
theorem hasDerivAt_oscSlowFlowNonaut_iff_autonomous (P ξ σ : ℝ) (ϕ : ℝ → ℂ) (t₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ϕ s * Complex.exp (Complex.I * ((σ * s / 2 : ℝ) : ℂ)))
        (oscSlowFlowNonautRHS P ξ σ t₁
          (ϕ t₁ * Complex.exp (Complex.I * ((σ * t₁ / 2 : ℝ) : ℂ)))) t₁ ↔
      HasDerivAt ϕ (oscSlowFlowRHS P ξ σ (ϕ t₁)) t₁ := by
  let E : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((σ * s / 2 : ℝ) : ℂ))
  let Em : ℝ → ℂ := fun s ↦ Complex.exp (-Complex.I * ((σ * s / 2 : ℝ) : ℂ))
  have hE : HasDerivAt E ((Complex.I * ((σ / 2 : ℝ) : ℂ)) * E t₁) t₁ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ σ * s / 2) (σ / 2) t₁ := by
      simpa using ((hasDerivAt_id t₁).const_mul σ).div_const 2
    exact (h1.ofReal_comp.const_mul Complex.I).cexp.congr_deriv (by ring)
  have hEm : HasDerivAt Em (-(Complex.I * ((σ / 2 : ℝ) : ℂ)) * Em t₁) t₁ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ σ * s / 2) (σ / 2) t₁ := by
      simpa using ((hasDerivAt_id t₁).const_mul σ).div_const 2
    exact (h1.ofReal_comp.const_mul (-Complex.I)).cexp.congr_deriv (by ring)
  have hE_norm : ‖E t₁‖ = 1 := by
    dsimp [E]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hE_star : star (E t₁) * Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ)) = E t₁ := by
    change star (Complex.exp (Complex.I * ((σ * t₁ / 2 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ)) = _
    rw [star_cexp_I_ofReal, ← Complex.exp_add]; congr 1; push_cast; ring
  have hEmE : ∀ s, E s * Em s = 1 := fun s ↦ by dsimp [E, Em]; rw [← Complex.exp_add]; simp
  have hrhs : oscSlowFlowNonautRHS P ξ σ t₁ (ϕ t₁ * E t₁) =
      (oscSlowFlowRHS P ξ σ (ϕ t₁) + ϕ t₁ * (Complex.I * ((σ / 2 : ℝ) : ℂ))) * E t₁ := by
    rw [oscSlowFlowNonautRHS_def, oscSlowFlowRHS_def, star_mul, norm_mul, hE_norm, mul_one]
    have hst : star (E t₁) * star (ϕ t₁) * Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ)) =
        star (ϕ t₁) * E t₁ := by
      calc star (E t₁) * star (ϕ t₁) * Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ))
          = star (ϕ t₁) * (star (E t₁) * Complex.exp (Complex.I * ((σ * t₁ : ℝ) : ℂ))) := by ring
        _ = star (ϕ t₁) * E t₁ := by rw [hE_star]
    rw [mul_assoc ((Complex.I / 4) * (P : ℂ)), hst]; push_cast; ring
  constructor
  · intro hφ
    have hprod : HasDerivAt (fun s ↦ (ϕ s * E s) * Em s)
        (oscSlowFlowNonautRHS P ξ σ t₁ (ϕ t₁ * E t₁) * Em t₁ +
          (ϕ t₁ * E t₁) * (-(Complex.I * ((σ / 2 : ℝ) : ℂ)) * Em t₁)) t₁ := hφ.fun_mul hEm
    have hfun : (fun s ↦ (ϕ s * E s) * Em s) = ϕ :=
      funext fun s ↦ by rw [mul_assoc, hEmE s, mul_one]
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    rw [hrhs]
    calc (oscSlowFlowRHS P ξ σ (ϕ t₁) + ϕ t₁ * (Complex.I * ((σ / 2 : ℝ) : ℂ))) * E t₁ * Em t₁ +
          ϕ t₁ * E t₁ * (-(Complex.I * ((σ / 2 : ℝ) : ℂ)) * Em t₁)
        = oscSlowFlowRHS P ξ σ (ϕ t₁) * (E t₁ * Em t₁) := by ring
      _ = oscSlowFlowRHS P ξ σ (ϕ t₁) := by rw [hEmE t₁, mul_one]
  · intro hϕ
    refine (hϕ.fun_mul hE).congr_deriv ?_
    rw [hrhs]; ring

/-- Slow-time partial derivative $\partial_{t_1} s_0 = D'(t_1) - r'(t_1)\cos(t_0 + \delta(t_1)) +
r(t_1)\delta'(t_1)\sin(t_0 + \delta(t_1))$ of $s_0(t_0, t_1) = D(t_1) - r(t_1)\cos(t_0 +
\delta(t_1))$ at fixed fast time $t_0$. -/
theorem hasDerivAt_capsuleFastVel_slowTime {D r δ : ℝ → ℝ} {D_t₁ r_t₁ δ_t₁ t₀ t₁ : ℝ}
    (hD : HasDerivAt D D_t₁ t₁) (hr : HasDerivAt r r_t₁ t₁) (hδ : HasDerivAt δ δ_t₁ t₁) :
    HasDerivAt (fun s : ℝ ↦ D s - r s * Real.cos (t₀ + δ s))
      (D_t₁ - r_t₁ * Real.cos (t₀ + δ t₁) + r t₁ * δ_t₁ * Real.sin (t₀ + δ t₁)) t₁ := by
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (t₀ + δ s)) (-Real.sin (t₀ + δ t₁) * δ_t₁) t₁ :=
    (hδ.const_add t₀).cos
  exact (hD.sub (hr.mul hcos)).congr_deriv (by ring)

/-- Oscillatory real-valued forcing terms in the $O(\varepsilon^2)$ capsule velocity equation
(excluding the DC term $-\partial_{t_1} D$, the asymmetric damping term, and $\Theta_1$). -/
noncomputable def oscEq28OscillatoryPart (P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ : ℝ) : ℝ :=
  -r * δ_t₁ * Real.sin (t₀ + δ) - (d₂ - r_t₁) * Real.cos (t₀ + δ) +
    r * Real.sin (t₀ + δ) + r * Real.sin (t₀ + δ) * (r * Real.cos (t₀ + δ)) ^ 2 -
    (2 / 3) * (r * Real.sin (t₀ + δ)) ^ 3 -
    P * Real.cos (2 * t₀ + σ * t₁) * (r * Real.sin (t₀ + δ)) + ξ * (r * Real.cos (t₀ + δ))

theorem oscEq28OscillatoryPart_def (P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ : ℝ) :
    oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ =
      -r * δ_t₁ * Real.sin (t₀ + δ) - (d₂ - r_t₁) * Real.cos (t₀ + δ) +
        r * Real.sin (t₀ + δ) + r * Real.sin (t₀ + δ) * (r * Real.cos (t₀ + δ)) ^ 2 -
        (2 / 3) * (r * Real.sin (t₀ + δ)) ^ 3 -
        P * Real.cos (2 * t₀ + σ * t₁) * (r * Real.sin (t₀ + δ)) +
        ξ * (r * Real.cos (t₀ + δ)) := by rfl

/-- Exact algebraic reduction of the $O(\varepsilon^2)$ complexified capsule velocity equation to
its real trigonometric form `oscEq28OscillatoryPart` when $\Psi_0 = r e^{i(t_0 + \delta)}$,
$\partial_{t_1} s_0 = D_{t_1} - r_{t_1}\cos(t_0 + \delta) + r\delta_{t_1}\sin(t_0 + \delta)$, and
$\mu(s_0) s_0 = d_0 + d_2\cos(t_0 + \delta)$. -/
theorem oscEq18_to_oscEq28_identity (P ξ σ t₁ r δ r_t₁ δ_t₁ D_t₁ d₀ d₂ t₀ : ℝ) {Ψ₀ : ℂ}
    (hΨ₀ : Ψ₀ = (r : ℂ) * Complex.exp (Complex.I * ((t₀ + δ : ℝ) : ℂ))) (Ψ₁ : ℂ) :
    -(Complex.I / 2) * (Ψ₁ - star Ψ₁) - (Complex.I / 2) * (Ψ₀ - star Ψ₀) +
        (Complex.I / 8) * (-(Ψ₀ ^ 3) - Ψ₀ * (‖Ψ₀‖ ^ 2 : ℂ) +
          star Ψ₀ * (‖Ψ₀‖ ^ 2 : ℂ) + (star Ψ₀) ^ 3) -
        (Complex.I / 12) * (3 * star Ψ₀ * (‖Ψ₀‖ ^ 2 : ℂ) - 3 * Ψ₀ * (‖Ψ₀‖ ^ 2 : ℂ) -
          (star Ψ₀) ^ 3 + Ψ₀ ^ 3) +
        Complex.I * ((P : ℂ) / 2) *
          (Complex.exp (Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) +
            Complex.exp (-Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ))) *
          ((Ψ₀ - star Ψ₀) / 2) +
        (ξ : ℂ) * ((Ψ₀ + star Ψ₀) / 2) - ((d₀ + d₂ * Real.cos (t₀ + δ) : ℝ) : ℂ) -
        ((D_t₁ - r_t₁ * Real.cos (t₀ + δ) + r * δ_t₁ * Real.sin (t₀ + δ) : ℝ) : ℂ) =
      ((-(D_t₁ + d₀) + oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ + Ψ₁.im : ℝ) : ℂ) := by
  have him : Ψ₀.im = r * Real.sin (t₀ + δ) := by
    rw [hΨ₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      exp_I_ofReal_im]
  have hre : Ψ₀.re = r * Real.cos (t₀ + δ) := by
    rw [hΨ₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hcos2 : Complex.exp (Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) =
      2 * ((Real.cos (2 * t₀ + σ * t₁) : ℝ) : ℂ) := by
    have hc : (Complex.exp (Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ))) / 2 =
        ((Real.cos (2 * t₀ + σ * t₁) : ℝ) : ℂ) := by
      rw [show Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ) =
          (((2 * t₀ + σ * t₁ : ℝ) : ℂ)) * Complex.I by ring,
        show -Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ) =
          (-(((2 * t₀ + σ * t₁ : ℝ) : ℂ))) * Complex.I by ring,
        ← Complex.cos, Complex.ofReal_cos]
    linear_combination 2 * hc
  have h1 := complexify_im Ψ₁
  have h0 := complexify_im Ψ₀
  have hr0 := complexify_re Ψ₀
  have hcub1 := complexify_im_mul_re_sq Ψ₀
  have hcub2 := complexify_cubic_neg_two_thirds Ψ₀
  rw [hcos2, oscEq28OscillatoryPart_def, ← him, ← hre]
  set c2 : ℝ := Real.cos (2 * t₀ + σ * t₁)
  set sr : ℝ := Real.sin (t₀ + δ)
  set cr : ℝ := Real.cos (t₀ + δ)
  push_cast
  linear_combination -h1 - h0 - hcub1 - hcub2 - (ξ : ℂ) * hr0 + (P : ℂ) * (c2 : ℂ) * h0

private lemma integral_two_pi_eq_zero_of_antiperiodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg_cont : Continuous g)
    (hanti : ∀ t : ℝ, g (t + Real.pi) = -g t) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = 0 := by
  have h1 : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) =
      (∫ t in (0 : ℝ)..Real.pi, g t) + ∫ t in Real.pi..(2 * Real.pi), g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have h2 : (∫ t in Real.pi..(2 * Real.pi), g t) = ∫ t in (0 : ℝ)..Real.pi, g (t + Real.pi) := by
    have hs := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hs
    exact hs.symm
  rw [h1, h2, intervalIntegral.integral_congr (fun t _ ↦ hanti t),
    intervalIntegral.integral_neg, add_neg_cancel]

/-- Every oscillatory term in `oscEq28OscillatoryPart` is $\pi$-antiperiodic, so its $2\pi$
fast-time phase average vanishes identically. -/
theorem phaseAverage_oscEq28OscillatoryPart (P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ : ℝ) :
    phaseAverage (oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂) = 0 := by
  rw [phaseAverage_def]
  have hcont : Continuous (oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂) := by
    unfold oscEq28OscillatoryPart; fun_prop
  have hanti : ∀ t₀ : ℝ, oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ (t₀ + Real.pi) =
      -oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ := fun t₀ ↦ by
    rw [oscEq28OscillatoryPart_def, oscEq28OscillatoryPart_def]
    have hs : Real.sin (t₀ + Real.pi + δ) = -Real.sin (t₀ + δ) := by
      rw [show t₀ + Real.pi + δ = (t₀ + δ) + Real.pi by ring, Real.sin_add_pi]
    have hc : Real.cos (t₀ + Real.pi + δ) = -Real.cos (t₀ + δ) := by
      rw [show t₀ + Real.pi + δ = (t₀ + δ) + Real.pi by ring, Real.cos_add_pi]
    have hc2 : Real.cos (2 * (t₀ + Real.pi) + σ * t₁) = Real.cos (2 * t₀ + σ * t₁) := by
      rw [show 2 * (t₀ + Real.pi) + σ * t₁ = (2 * t₀ + σ * t₁) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    rw [hs, hc, hc2]; ring
  rw [integral_two_pi_eq_zero_of_antiperiodic hcont hanti, mul_zero]

/-- Any $2\pi$-periodic solution $\Psi_1$ (satisfying $\Psi_1(2\pi) = \Psi_1(0)$) of the
$O(\varepsilon)$ complexified pendulum equation $\partial_{t_0}\Psi_1 = i\Psi_1 + F$ has zero
fast-time phase average in its imaginary part $\Theta_1 = \mathrm{Im}\,\Psi_1$. -/
theorem phaseAverage_eq23_periodic_im_zero (P ξ σ t₁ : ℝ) (φ φ_t₁ : ℂ) {Ψ₁ : ℝ → ℂ}
    (hper : Ψ₁ (2 * Real.pi) = Ψ₁ 0)
    (hode : ∀ t₀ : ℝ, HasDerivAt Ψ₁ (Complex.I * Ψ₁ t₀ + oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀) t₀) :
    phaseAverage (fun t₀ ↦ (Ψ₁ t₀).im) = 0 := by
  have hcontΨ : Continuous Ψ₁ := continuous_iff_continuousAt.mpr fun t ↦ (hode t).continuousAt
  have hcontF : Continuous (oscEq23Forcing P ξ σ t₁ φ φ_t₁) := by
    unfold oscEq23Forcing; fun_prop
  have hantiF : ∀ t₀ : ℝ, oscEq23Forcing P ξ σ t₁ φ φ_t₁ (t₀ + Real.pi) =
      -oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀ := fun t₀ ↦ by
    rw [oscEq23Forcing_def, oscEq23Forcing_def]
    have he : Complex.exp (Complex.I * ((t₀ + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (t₀ : ℂ)) := by
      rw [show Complex.I * ((t₀ + Real.pi : ℝ) : ℂ) =
        Complex.I * (t₀ : ℂ) + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hc1 : Complex.exp (Complex.I * ((2 * (t₀ + Real.pi) + σ * t₁ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) := by
      rw [show Complex.I * ((2 * (t₀ + Real.pi) + σ * t₁ : ℝ) : ℂ) =
        Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hc2 : Complex.exp (-Complex.I * ((2 * (t₀ + Real.pi) + σ * t₁ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ)) := by
      rw [show -Complex.I * ((2 * (t₀ + Real.pi) + σ * t₁ : ℝ) : ℂ) =
        -Complex.I * ((2 * t₀ + σ * t₁ : ℝ) : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [he, hc1, hc2, mul_neg, star_neg]; ring
  have hftc : (∫ t₀ in (0 : ℝ)..(2 * Real.pi),
      (Complex.I * Ψ₁ t₀ + oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t₀ _ ↦ hode t₀)
      (((continuous_const.mul hcontΨ).add hcontF).intervalIntegrable _ _), hper, sub_self]
  have hsplit : (∫ t₀ in (0 : ℝ)..(2 * Real.pi),
        (Complex.I * Ψ₁ t₀ + oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀)) =
      (∫ t₀ in (0 : ℝ)..(2 * Real.pi), Complex.I * Ψ₁ t₀) +
        (∫ t₀ in (0 : ℝ)..(2 * Real.pi), oscEq23Forcing P ξ σ t₁ φ φ_t₁ t₀) :=
    intervalIntegral.integral_add ((continuous_const.mul hcontΨ).intervalIntegrable _ _)
      (hcontF.intervalIntegrable _ _)
  rw [hsplit, intervalIntegral.integral_const_mul,
    integral_two_pi_eq_zero_of_antiperiodic hcontF hantiF, add_zero] at hftc
  have hintΨ : (∫ t₀ in (0 : ℝ)..(2 * Real.pi), Ψ₁ t₀) = 0 :=
    (mul_eq_zero.mp hftc).resolve_left Complex.I_ne_zero
  have him : (∫ t₀ in (0 : ℝ)..(2 * Real.pi), (Ψ₁ t₀).im) =
      (∫ t₀ in (0 : ℝ)..(2 * Real.pi), Ψ₁ t₀).im := by
    simpa [Complex.imCLM_apply] using
      (Complex.imCLM.intervalIntegral_comp_comm (hcontΨ.intervalIntegrable 0 (2 * Real.pi)))
  rw [phaseAverage_def, him, hintΨ, Complex.zero_im, mul_zero]

private lemma phaseAverage_eq28_secular_aux (P ξ σ t₁ μ₁ μ₂ δ r_t₁ δ_t₁ d₂ D_t₁ r D : ℝ) :
    phaseAverage (fun t₀ ↦ -D_t₁ + oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ -
        asymmetricDampingForce μ₁ μ₂ (D - r * Real.cos (t₀ + δ))) =
      -D_t₁ - phaseAverage (asymDampSignal μ₁ μ₂ r D) := by
  have hosc_cont : Continuous (oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂) := by
    unfold oscEq28OscillatoryPart; fun_prop
  have hdamp_cont : Continuous (fun t₀ ↦ asymDampSignal μ₁ μ₂ r D (t₀ + δ)) :=
    (continuous_asymDampSignal μ₁ μ₂ r D).comp (continuous_id.add continuous_const)
  have hfun : (fun t₀ ↦ -D_t₁ + oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ -
        asymmetricDampingForce μ₁ μ₂ (D - r * Real.cos (t₀ + δ))) =
      fun t₀ ↦ (-D_t₁ + oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀) -
        asymDampSignal μ₁ μ₂ r D (t₀ + δ) := funext fun t₀ ↦ by
    rw [asymmetricDampingForce_def, asymmetricDampingCoeff_def, asymDampSignal_def]
  rw [hfun, phaseAverage_sub (intervalIntegrable_const.add (hosc_cont.intervalIntegrable _ _))
      (hdamp_cont.intervalIntegrable _ _),
    phaseAverage_add intervalIntegrable_const (hosc_cont.intervalIntegrable _ _),
    phaseAverage_const, phaseAverage_oscEq28OscillatoryPart, add_zero,
    (periodic_asymDampSignal μ₁ μ₂ r D).phaseAverage_add_right δ]

/-- Capsule slow-drift secular averaging condition on $|D| \le r$ ($r > 0$): averaging the
$O(\varepsilon^2)$ capsule equation over one fast-time period yields
$-\partial_{t_1} D - d_0(\mu_1, \mu_2, r, D)$. -/
theorem phaseAverage_eq28_secular_eq_driftFourierD0 (P ξ σ t₁ μ₁ μ₂ δ r_t₁ δ_t₁ d₂ D_t₁ : ℝ)
    {r D : ℝ} (hr : 0 < r) (hD : |D| ≤ r) :
    phaseAverage (fun t₀ ↦ -D_t₁ + oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ -
        asymmetricDampingForce μ₁ μ₂ (D - r * Real.cos (t₀ + δ))) =
      -D_t₁ - driftFourierD0 μ₁ μ₂ r D := by
  rw [phaseAverage_eq28_secular_aux, phaseAverage_asymDampSignal_eq_driftFourierD0 μ₁ μ₂ hr hD]

/-- Global version of the capsule slow-drift secular averaging condition for every
$D \in \mathbb{R}$ and $r > 0$, expressed via `driftFourierD0Ext`. -/
theorem phaseAverage_eq28_secular_eq_driftFourierD0Ext (P ξ σ t₁ μ₁ μ₂ δ r_t₁ δ_t₁ d₂ D_t₁ : ℝ)
    {r : ℝ} (hr : 0 < r) (D : ℝ) :
    phaseAverage (fun t₀ ↦ -D_t₁ + oscEq28OscillatoryPart P ξ σ t₁ r δ r_t₁ δ_t₁ d₂ t₀ -
        asymmetricDampingForce μ₁ μ₂ (D - r * Real.cos (t₀ + δ))) =
      -D_t₁ - driftFourierD0Ext μ₁ μ₂ r D := by
  rw [phaseAverage_eq28_secular_aux, phaseAverage_asymDampSignal_eq_driftFourierD0Ext μ₁ μ₂ hr D]

end ComplexificationAndMultiScale

end Papers.arxiv_2602_16277

end
