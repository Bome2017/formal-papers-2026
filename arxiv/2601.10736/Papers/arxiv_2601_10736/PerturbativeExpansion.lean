module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Perturbative Expansion and Invariant Coefficient Formalism

Lean 4 formalization of the perturbative cumulant expansion and invariant/discriminant
coefficient formalism from Section 3 of Johannes Hagel,
*Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion* (`arXiv:2601.10736v1`).

## Main declarations

- **Perturbative cumulant functions and exponential vs. Taylor approximations**:
  `Papers.arxiv_2601_10736.Dynamics.rho1Core`,
  `Papers.arxiv_2601_10736.Dynamics.contDiff_rho1Core`,
  `Papers.arxiv_2601_10736.Dynamics.deriv_rho1Core`,
  `Papers.arxiv_2601_10736.Dynamics.deriv2_rho1Core`,
  `Papers.arxiv_2601_10736.Dynamics.deriv3_rho1Core`,
  `Papers.arxiv_2601_10736.Dynamics.rho2Core`,
  `Papers.arxiv_2601_10736.Dynamics.contDiff_rho2Core`,
  `Papers.arxiv_2601_10736.Dynamics.deriv_rho2Core`,
  `Papers.arxiv_2601_10736.Dynamics.deriv2_rho2Core`,
  `Papers.arxiv_2601_10736.Dynamics.deriv3_rho2Core`,
  `Papers.arxiv_2601_10736.Dynamics.rho1`, `Papers.arxiv_2601_10736.Dynamics.rho2`,
  `Papers.arxiv_2601_10736.Dynamics.rho2Paper`,
  `Papers.arxiv_2601_10736.Dynamics.rho2_eq_rho2Paper_of_eq_one`,
  `Papers.arxiv_2601_10736.Dynamics.pertExponent`,
  `Papers.arxiv_2601_10736.Dynamics.pertExponentPaper`,
  `Papers.arxiv_2601_10736.Dynamics.pertExponent_one_eq_paper`,
  `Papers.arxiv_2601_10736.Dynamics.yExpPert`,
  `Papers.arxiv_2601_10736.Dynamics.yExpPertPaper`,
  `Papers.arxiv_2601_10736.Dynamics.yExpPert_one_eq_paper`,
  `Papers.arxiv_2601_10736.Dynamics.yExpPert_eq_exp_log`,
  `Papers.arxiv_2601_10736.Dynamics.yExpPert_pos`,
  `Papers.arxiv_2601_10736.Dynamics.yExpPertPaper_pos`,
  `Papers.arxiv_2601_10736.Dynamics.yTaylorPert`,
  `Papers.arxiv_2601_10736.Dynamics.yTaylorPertPaper`,
  `Papers.arxiv_2601_10736.Dynamics.isBigO_yExpPert_sub_yTaylorPert_cube`,
  `Papers.arxiv_2601_10736.Dynamics.exists_yTaylorPert_neg`,
  `Papers.arxiv_2601_10736.Dynamics.exists_yTaylorPertPaper_neg`.
- **Cumulant ODE hierarchy and auxiliary ODE residual**:
  `Papers.arxiv_2601_10736.Dynamics.rho1_cumulant_ode`,
  `Papers.arxiv_2601_10736.Dynamics.rho2_cumulant_ode`,
  `Papers.arxiv_2601_10736.Dynamics.pertAuxResidual`,
  `Papers.arxiv_2601_10736.Dynamics.isBigO_pertAuxResidual_yExpPert_cube`,
  `Papers.arxiv_2601_10736.Dynamics.not_isBigO_pertAuxResidual_yExpPertPaper_at_four`,
  `Papers.arxiv_2601_10736.Dynamics.pertAuxResidual_benchmark_ne_zero`.
- **Approximate invariant and cubic discriminant coefficients**:
  `Papers.arxiv_2601_10736.Dynamics.invariantCoeffA1`–`invariantCoeffA6`,
  `Papers.arxiv_2601_10736.Dynamics.invariantCoeffA6_eq_rpow`,
  `Papers.arxiv_2601_10736.Dynamics.approxInvariantHom`,
  `Papers.arxiv_2601_10736.Dynamics.initialLevelK`,
  `Papers.arxiv_2601_10736.Dynamics.initialLevelK_yExpPert`,
  `Papers.arxiv_2601_10736.Dynamics.initialLevelK_yExpPert_pos`,
  `Papers.arxiv_2601_10736.Dynamics.approxInvariantRel`,
  `Papers.arxiv_2601_10736.Dynamics.momentumDisc`,
  `Papers.arxiv_2601_10736.Dynamics.momentumBranchPos`,
  `Papers.arxiv_2601_10736.Dynamics.momentumBranchNeg`,
  `Papers.arxiv_2601_10736.Dynamics.momentumDiscCubic`,
  `Papers.arxiv_2601_10736.Dynamics.momentumDiscCubic_a_eq_rpow`,
  `Papers.arxiv_2601_10736.Dynamics.momentumDiscCubic_a_neg`,
  `Papers.arxiv_2601_10736.Dynamics.eval_toPoly_momentumDiscCubic`,
  `Papers.arxiv_2601_10736.Dynamics.deriv_momentumDisc_eq_eval_derivative`,
  `Papers.arxiv_2601_10736.Dynamics.momentumDiscCubic_a_of_exp`,
  `Papers.arxiv_2601_10736.Dynamics.momentumDiscCubic_b_of_exp`,
  `Papers.arxiv_2601_10736.Dynamics.momentumDiscCubic_c_of_exp`,
  `Papers.arxiv_2601_10736.Dynamics.momentumDiscCubic_d_eq`,
  `Papers.arxiv_2601_10736.Dynamics.four_mul_invariantCoeffA5_mul_approxInvariantHom_sub`,
  `Papers.arxiv_2601_10736.Dynamics.bridgeDiscriminant`.

## Source correspondence

Formalizes Section 3 of `arXiv:2601.10736v1` (`paper4.tex`,
lines 276–409, 440–459, and 493–500):
- Exponential perturbative ansatz, Eq. (8) (`lines 294–298`, `331–334`):
  `yExpPert`, `yExpPert_eq_exp_log`, `yExpPert_pos`.
- First-order cumulant, Eq. (9) (`line 301`): `rho1Core`, `rho1`, `rho1_cumulant_ode`.
- Second-order cumulant display, Eq. (10) (`lines 304–306`): `rho2Core`, `rho2`, `rho2Paper`,
  `rho2_cumulant_ode`.
- Truncation non-exactness, $O(\varepsilon^3)$ auxiliary residual, and exponential vs. direct
  second-order Taylor comparison (`lines 310–343`): `pertAuxResidual`,
  `isBigO_pertAuxResidual_yExpPert_cube`, `not_isBigO_pertAuxResidual_yExpPertPaper_at_four`,
  `pertAuxResidual_benchmark_ne_zero`, `yTaylorPert`, `isBigO_yExpPert_sub_yTaylorPert_cube`,
  `exists_yTaylorPert_neg`.
- Approximate invariant Eq. (11) and coefficients Eqs. (12)–(17)
  (`lines 371–400`): `invariantCoeffA1`–`invariantCoeffA6`, `approxInvariantHom`, `initialLevelK`,
  `approxInvariantRel`.
- Quadratic momentum equation, Eq. (18), and two-branched solution, Eq. (19)
  (`lines 402–409`): `momentumDisc`, `momentumBranchPos`, `momentumBranchNeg`.
- Cubic discriminant polynomial in $z$ (`lines 440–459`) and scalar bridge discriminant, Eq. (23)
  (`lines 493–500`): `momentumDiscCubic`, `bridgeDiscriminant`.

## Source notes

In `arXiv:2601.10736v1` (Section 3, line 304 of `paper4.tex`), the display for $\rho_2(t)$ writes
the prefactor $y_0^{-7/2}$ instead of $y_0^{-7}$. At $y_0 = 1$ the two prefactors agree
(`rho2_eq_rho2Paper_of_eq_one`, `yExpPert_one_eq_paper`), whereas for $y_0 \neq 1$ satisfying
$y''' + 4y' = \varepsilon y^{-5/2}\cos t$ up to $O(\varepsilon^3)$ requires $y_0^{-7}$:
`isBigO_pertAuxResidual_yExpPert_cube` establishes the $O(\varepsilon^3)$ bound for the $y_0^{-7}$
scaling (`rho2`), while `not_isBigO_pertAuxResidual_yExpPertPaper_at_four` witnesses that the
$y_0^{-7/2}$ prefactor (`rho2Paper`) fails the $O(\varepsilon^3)$ residual bound at $y_0 = 4$ and
$t = \pi/2$. (Additionally, line 408 omits the opening parenthesis in `(A_2+A_4 z)^2`.)
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

open scoped ContDiff

/-! ### 1. Perturbative Cumulant Functions and Derivatives -/

/-- Core first-order cumulant function $\frac{1}{3}\sin t - \frac{1}{6}\sin(2t)$ (Eq. (9)
at $y_0 = 1$). -/
noncomputable def rho1Core (t : ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t)

theorem rho1Core_def (t : ℝ) :
    rho1Core t = (1 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t) := by rfl

/-- Core second-order cumulant function at $y_0 = 1$ (Section 3, `lines 304–306`). -/
noncomputable def rho2Core (t : ℝ) : ℝ :=
  -(5 / 288 : ℝ) - (1 / 24 : ℝ) * Real.cos t + (19 / 288 : ℝ) * Real.cos (2 * t) -
    (1 / 72 : ℝ) * Real.cos (3 * t) + (1 / 144 : ℝ) * Real.cos (4 * t) +
    (5 / 96 : ℝ) * t * Real.sin (2 * t)

theorem rho2Core_def (t : ℝ) :
    rho2Core t = -(5 / 288 : ℝ) - (1 / 24 : ℝ) * Real.cos t + (19 / 288 : ℝ) * Real.cos (2 * t) -
      (1 / 72 : ℝ) * Real.cos (3 * t) + (1 / 144 : ℝ) * Real.cos (4 * t) +
      (5 / 96 : ℝ) * t * Real.sin (2 * t) := by rfl

private lemma contDiff_sin_mul (k : ℝ) : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sin (k * t)) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_cos_mul (k : ℝ) : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (k * t)) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma hasDerivAt_sin_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (k * s)) (k * Real.cos (k * t)) t :=
  ((Real.hasDerivAt_sin (k * t)).comp t ((hasDerivAt_id t).const_mul k)).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (k * s)) (-k * Real.sin (k * t)) t :=
  ((Real.hasDerivAt_cos (k * t)).comp t ((hasDerivAt_id t).const_mul k)).congr_deriv (by ring)

private lemma hasDerivAt_cmul_sin (c k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.sin (k * s)) (c * k * Real.cos (k * t)) t :=
  ((hasDerivAt_sin_mul k t).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_cmul_cos (c k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.cos (k * s)) (-c * k * Real.sin (k * t)) t :=
  ((hasDerivAt_cos_mul k t).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_cmul_id_sin (c k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s * Real.sin (k * s))
      (c * Real.sin (k * t) + c * k * t * Real.cos (k * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  exact (h1.fun_mul (hasDerivAt_sin_mul k t)).congr_deriv (by ring)

private lemma hasDerivAt_cmul_id_cos (c k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s * Real.cos (k * s))
      (c * Real.cos (k * t) - c * k * t * Real.sin (k * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  exact (h1.fun_mul (hasDerivAt_cos_mul k t)).congr_deriv (by ring)

/-- `Dynamics.rho1Core` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rho1Core : ContDiff ℝ ⊤ rho1Core :=
  (contDiff_const.mul Real.contDiff_sin).sub (contDiff_const.mul (contDiff_sin_mul 2))

/-- `Dynamics.rho2Core` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rho2Core : ContDiff ℝ ⊤ rho2Core := by
  have h0 : ContDiff ℝ ⊤ (fun _ : ℝ ↦ -(5 / 288 : ℝ)) := contDiff_const
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 / 24 : ℝ) * Real.cos t) :=
    contDiff_const.mul Real.contDiff_cos
  have h2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ (19 / 288 : ℝ) * Real.cos (2 * t)) :=
    contDiff_const.mul (contDiff_cos_mul 2)
  have h3 : ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 / 72 : ℝ) * Real.cos (3 * t)) :=
    contDiff_const.mul (contDiff_cos_mul 3)
  have h4 : ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 / 144 : ℝ) * Real.cos (4 * t)) :=
    contDiff_const.mul (contDiff_cos_mul 4)
  have h5 : ContDiff ℝ ⊤ (fun t : ℝ ↦ (5 / 96 : ℝ) * t * Real.sin (2 * t)) :=
    (contDiff_const.mul contDiff_id).mul (contDiff_sin_mul 2)
  exact ((((h0.sub h1).add h2).sub h3).add h4).add h5

@[simp]
theorem rho1Core_zero : rho1Core 0 = 0 := by simp [rho1Core]

/-- Closed-form first derivative of `Dynamics.rho1Core`. -/
theorem deriv_rho1Core (t : ℝ) :
    deriv rho1Core t = (1 / 3 : ℝ) * Real.cos t - (1 / 3 : ℝ) * Real.cos (2 * t) :=
  (((Real.hasDerivAt_sin t).const_mul (1 / 3 : ℝ)).fun_sub
    (hasDerivAt_cmul_sin (1 / 6 : ℝ) 2 t)).congr_deriv (by ring) |>.deriv

/-- Closed-form second derivative of `Dynamics.rho1Core`. -/
theorem deriv2_rho1Core (t : ℝ) :
    deriv^[2] rho1Core t = -(1 / 3 : ℝ) * Real.sin t + (2 / 3 : ℝ) * Real.sin (2 * t) := by
  change deriv (deriv rho1Core) t = _
  rw [show deriv rho1Core = fun s ↦ (1 / 3 : ℝ) * Real.cos s - (1 / 3 : ℝ) * Real.cos (2 * s)
    from funext deriv_rho1Core]
  exact (((Real.hasDerivAt_cos t).const_mul (1 / 3 : ℝ)).fun_sub
    (hasDerivAt_cmul_cos (1 / 3 : ℝ) 2 t)).congr_deriv (by ring) |>.deriv

/-- Closed-form third derivative of `Dynamics.rho1Core`. -/
theorem deriv3_rho1Core (t : ℝ) :
    deriv^[3] rho1Core t = -(1 / 3 : ℝ) * Real.cos t + (4 / 3 : ℝ) * Real.cos (2 * t) := by
  change deriv (deriv^[2] rho1Core) t = _
  rw [show deriv^[2] rho1Core = fun s ↦ -(1 / 3 : ℝ) * Real.sin s + (2 / 3 : ℝ) * Real.sin (2 * s)
    from funext deriv2_rho1Core]
  exact (((Real.hasDerivAt_sin t).const_mul (-(1 / 3 : ℝ))).fun_add
    (hasDerivAt_cmul_sin (2 / 3 : ℝ) 2 t)).congr_deriv (by ring) |>.deriv

@[simp] theorem deriv_rho1Core_zero : deriv rho1Core 0 = 0 := by rw [deriv_rho1Core]; norm_num
@[simp] theorem deriv2_rho1Core_zero : deriv^[2] rho1Core 0 = 0 := by
  rw [deriv2_rho1Core]; norm_num
@[simp] theorem rho2Core_zero : rho2Core 0 = 0 := by rw [rho2Core_def]; norm_num

/-- Closed-form first derivative of `Dynamics.rho2Core`. -/
theorem deriv_rho2Core (t : ℝ) :
    deriv rho2Core t =
      (1 / 24 : ℝ) * Real.sin t - (23 / 288 : ℝ) * Real.sin (2 * t) +
        (1 / 24 : ℝ) * Real.sin (3 * t) - (1 / 36 : ℝ) * Real.sin (4 * t) +
        (5 / 48 : ℝ) * t * Real.cos (2 * t) :=
  (((((hasDerivAt_const t (-(5 / 288 : ℝ))).fun_sub
    ((Real.hasDerivAt_cos t).const_mul (1 / 24 : ℝ))).fun_add
    (hasDerivAt_cmul_cos (19 / 288 : ℝ) 2 t)).fun_sub
    (hasDerivAt_cmul_cos (1 / 72 : ℝ) 3 t)).fun_add
    (hasDerivAt_cmul_cos (1 / 144 : ℝ) 4 t) |>.fun_add
    (hasDerivAt_cmul_id_sin (5 / 96 : ℝ) 2 t)).congr_deriv (by ring) |>.deriv

/-- Closed-form second derivative of `Dynamics.rho2Core`. -/
theorem deriv2_rho2Core (t : ℝ) :
    deriv^[2] rho2Core t =
      (1 / 24 : ℝ) * Real.cos t - (1 / 18 : ℝ) * Real.cos (2 * t) +
        (1 / 8 : ℝ) * Real.cos (3 * t) - (1 / 9 : ℝ) * Real.cos (4 * t) -
        (5 / 24 : ℝ) * t * Real.sin (2 * t) := by
  change deriv (deriv rho2Core) t = _
  rw [show deriv rho2Core = fun s ↦ (1 / 24 : ℝ) * Real.sin s - (23 / 288 : ℝ) * Real.sin (2 * s) +
      (1 / 24 : ℝ) * Real.sin (3 * s) - (1 / 36 : ℝ) * Real.sin (4 * s) +
      (5 / 48 : ℝ) * s * Real.cos (2 * s) from funext deriv_rho2Core]
  exact (((((Real.hasDerivAt_sin t).const_mul (1 / 24 : ℝ)).fun_sub
    (hasDerivAt_cmul_sin (23 / 288 : ℝ) 2 t)).fun_add
    (hasDerivAt_cmul_sin (1 / 24 : ℝ) 3 t)).fun_sub
    (hasDerivAt_cmul_sin (1 / 36 : ℝ) 4 t) |>.fun_add
    (hasDerivAt_cmul_id_cos (5 / 48 : ℝ) 2 t)).congr_deriv (by ring) |>.deriv

/-- Closed-form third derivative of `Dynamics.rho2Core`. -/
theorem deriv3_rho2Core (t : ℝ) :
    deriv^[3] rho2Core t =
      -(1 / 24 : ℝ) * Real.sin t - (7 / 72 : ℝ) * Real.sin (2 * t) -
        (3 / 8 : ℝ) * Real.sin (3 * t) + (4 / 9 : ℝ) * Real.sin (4 * t) -
        (5 / 12 : ℝ) * t * Real.cos (2 * t) := by
  change deriv (deriv^[2] rho2Core) t = _
  rw [show deriv^[2] rho2Core = fun s ↦ (1 / 24 : ℝ) * Real.cos s -
      (1 / 18 : ℝ) * Real.cos (2 * s) + (1 / 8 : ℝ) * Real.cos (3 * s) -
      (1 / 9 : ℝ) * Real.cos (4 * s) - (5 / 24 : ℝ) * s * Real.sin (2 * s)
    from funext deriv2_rho2Core]
  exact (((((Real.hasDerivAt_cos t).const_mul (1 / 24 : ℝ)).fun_sub
    (hasDerivAt_cmul_cos (1 / 18 : ℝ) 2 t)).fun_add
    (hasDerivAt_cmul_cos (1 / 8 : ℝ) 3 t)).fun_sub
    (hasDerivAt_cmul_cos (1 / 9 : ℝ) 4 t) |>.fun_sub
    (hasDerivAt_cmul_id_sin (5 / 24 : ℝ) 2 t)).congr_deriv (by ring) |>.deriv

@[simp] theorem deriv_rho2Core_zero : deriv rho2Core 0 = 0 := by rw [deriv_rho2Core]; norm_num
@[simp] theorem deriv2_rho2Core_zero : deriv^[2] rho2Core 0 = 0 := by
  rw [deriv2_rho2Core]; norm_num

private lemma deriv_cmul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c t : ℝ) :
    deriv (fun s ↦ c * f s) t = c * deriv f t :=
  ((hf t).hasDerivAt.const_mul c).deriv

private lemma deriv2_cmul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (c t : ℝ) :
    deriv^[2] (fun s ↦ c * f s) t = c * deriv^[2] f t := by
  change deriv (deriv (fun s ↦ c * f s)) t = _
  rw [show deriv (fun s ↦ c * f s) = fun s ↦ c * deriv f s
    from funext (deriv_cmul (hf.differentiable (by simp)) c)]
  exact deriv_cmul hf.differentiable_deriv_two c t

private lemma deriv3_cmul {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c t : ℝ) :
    deriv^[3] (fun s ↦ c * f s) t = c * deriv^[3] f t := by
  change deriv (deriv^[2] (fun s ↦ c * f s)) t = _
  rw [show deriv^[2] (fun s ↦ c * f s) = fun s ↦ c * deriv^[2] f s
    from funext (deriv2_cmul (hf.of_le (by norm_num)) c)]
  exact deriv_cmul hf.deriv'.differentiable_deriv_two c t

private lemma deriv_lincomb {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a b t : ℝ) : deriv (fun s ↦ a * f s + b * g s) t = a * deriv f t + b * deriv g t :=
  (((hf t).hasDerivAt.const_mul a).fun_add ((hg t).hasDerivAt.const_mul b)).deriv

private lemma deriv2_lincomb {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (a b t : ℝ) :
    deriv^[2] (fun s ↦ a * f s + b * g s) t = a * deriv^[2] f t + b * deriv^[2] g t := by
  change deriv (deriv (fun s ↦ a * f s + b * g s)) t = _
  rw [show deriv (fun s ↦ a * f s + b * g s) = fun s ↦ a * deriv f s + b * deriv g s
    from funext (deriv_lincomb (hf.differentiable (by simp)) (hg.differentiable (by simp)) a b)]
  exact deriv_lincomb hf.differentiable_deriv_two hg.differentiable_deriv_two a b t

private lemma deriv3_lincomb {f g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (a b t : ℝ) :
    deriv^[3] (fun s ↦ a * f s + b * g s) t = a * deriv^[3] f t + b * deriv^[3] g t := by
  change deriv (deriv^[2] (fun s ↦ a * f s + b * g s)) t = _
  rw [show deriv^[2] (fun s ↦ a * f s + b * g s) = fun s ↦ a * deriv^[2] f s + b * deriv^[2] g s
    from funext (deriv2_lincomb (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) a b)]
  exact deriv_lincomb hf.deriv'.differentiable_deriv_two hg.deriv'.differentiable_deriv_two a b t

/-- First-order perturbative cumulant Eq. (9) (`paper4.tex` line 301). -/
noncomputable def rho1 (y₀ t : ℝ) : ℝ := y₀ ^ (-(7 / 2 : ℝ)) * rho1Core t
theorem rho1_def (y₀ t : ℝ) : rho1 y₀ t = y₀ ^ (-(7 / 2 : ℝ)) * rho1Core t := by rfl

/-- Second-order perturbative cumulant with the $O(\varepsilon^3)$-consistent prefactor
$y_0^{-7}$. -/
noncomputable def rho2 (y₀ t : ℝ) : ℝ := y₀ ^ (-7 : ℝ) * rho2Core t
theorem rho2_def (y₀ t : ℝ) : rho2 y₀ t = y₀ ^ (-7 : ℝ) * rho2Core t := by rfl

/-- Verbatim second-order perturbative cumulant as printed on line 304 of `arXiv:2601.10736v1`. -/
noncomputable def rho2Paper (y₀ t : ℝ) : ℝ := y₀ ^ (-(7 / 2 : ℝ)) * rho2Core t
theorem rho2Paper_def (y₀ t : ℝ) : rho2Paper y₀ t = y₀ ^ (-(7 / 2 : ℝ)) * rho2Core t := by rfl

/-- `Dynamics.rho1 y₀` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rho1 (y₀ : ℝ) : ContDiff ℝ ⊤ (rho1 y₀) := contDiff_const.mul contDiff_rho1Core
/-- `Dynamics.rho2 y₀` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rho2 (y₀ : ℝ) : ContDiff ℝ ⊤ (rho2 y₀) := contDiff_const.mul contDiff_rho2Core
/-- `Dynamics.rho2Paper y₀` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_rho2Paper (y₀ : ℝ) : ContDiff ℝ ⊤ (rho2Paper y₀) :=
  contDiff_const.mul contDiff_rho2Core

@[simp] theorem rho1_one (t : ℝ) : rho1 1 t = rho1Core t := by simp [rho1]
@[simp] theorem rho2_one (t : ℝ) : rho2 1 t = rho2Core t := by simp [rho2]
@[simp] theorem rho2Paper_one (t : ℝ) : rho2Paper 1 t = rho2Core t := by simp [rho2Paper]

/-- At $y_0 = 1$, the repaired and verbatim second-order cumulant functions coincide. -/
theorem rho2_eq_rho2Paper_of_eq_one {y₀ t : ℝ} (hy₀ : y₀ = 1) :
    rho2 y₀ t = rho2Paper y₀ t := by subst hy₀; simp

@[simp] theorem rho1_zero (y₀ : ℝ) : rho1 y₀ 0 = 0 := by simp [rho1]
@[simp] theorem rho2_zero (y₀ : ℝ) : rho2 y₀ 0 = 0 := by simp [rho2]
@[simp] theorem rho2Paper_zero (y₀ : ℝ) : rho2Paper y₀ 0 = 0 := by simp [rho2Paper]

/-- First derivative of `Dynamics.rho1 y₀`. -/
theorem deriv_rho1 (y₀ t : ℝ) : deriv (rho1 y₀) t = y₀ ^ (-(7 / 2 : ℝ)) * deriv rho1Core t :=
  deriv_cmul (contDiff_rho1Core.differentiable (by simp)) _ t
/-- Second derivative of `Dynamics.rho1 y₀`. -/
theorem deriv2_rho1 (y₀ t : ℝ) :
    deriv^[2] (rho1 y₀) t = y₀ ^ (-(7 / 2 : ℝ)) * deriv^[2] rho1Core t :=
  deriv2_cmul (contDiff_rho1Core.of_le le_top) _ t
/-- Third derivative of `Dynamics.rho1 y₀`. -/
theorem deriv3_rho1 (y₀ t : ℝ) :
    deriv^[3] (rho1 y₀) t = y₀ ^ (-(7 / 2 : ℝ)) * deriv^[3] rho1Core t :=
  deriv3_cmul (contDiff_rho1Core.of_le le_top) _ t
@[simp] theorem deriv_rho1_zero (y₀ : ℝ) : deriv (rho1 y₀) 0 = 0 := by
  rw [deriv_rho1, deriv_rho1Core_zero, mul_zero]
@[simp] theorem deriv2_rho1_zero (y₀ : ℝ) : deriv^[2] (rho1 y₀) 0 = 0 := by
  rw [deriv2_rho1, deriv2_rho1Core_zero, mul_zero]

/-- First derivative of `Dynamics.rho2 y₀`. -/
theorem deriv_rho2 (y₀ t : ℝ) : deriv (rho2 y₀) t = y₀ ^ (-7 : ℝ) * deriv rho2Core t :=
  deriv_cmul (contDiff_rho2Core.differentiable (by simp)) _ t
/-- Second derivative of `Dynamics.rho2 y₀`. -/
theorem deriv2_rho2 (y₀ t : ℝ) : deriv^[2] (rho2 y₀) t = y₀ ^ (-7 : ℝ) * deriv^[2] rho2Core t :=
  deriv2_cmul (contDiff_rho2Core.of_le le_top) _ t
/-- Third derivative of `Dynamics.rho2 y₀`. -/
theorem deriv3_rho2 (y₀ t : ℝ) : deriv^[3] (rho2 y₀) t = y₀ ^ (-7 : ℝ) * deriv^[3] rho2Core t :=
  deriv3_cmul (contDiff_rho2Core.of_le le_top) _ t
@[simp] theorem deriv_rho2_zero (y₀ : ℝ) : deriv (rho2 y₀) 0 = 0 := by
  rw [deriv_rho2, deriv_rho2Core_zero, mul_zero]
@[simp] theorem deriv2_rho2_zero (y₀ : ℝ) : deriv^[2] (rho2 y₀) 0 = 0 := by
  rw [deriv2_rho2, deriv2_rho2Core_zero, mul_zero]

/-- First derivative of `Dynamics.rho2Paper y₀`. -/
theorem deriv_rho2Paper (y₀ t : ℝ) :
    deriv (rho2Paper y₀) t = y₀ ^ (-(7 / 2 : ℝ)) * deriv rho2Core t :=
  deriv_cmul (contDiff_rho2Core.differentiable (by simp)) _ t
/-- Second derivative of `Dynamics.rho2Paper y₀`. -/
theorem deriv2_rho2Paper (y₀ t : ℝ) :
    deriv^[2] (rho2Paper y₀) t = y₀ ^ (-(7 / 2 : ℝ)) * deriv^[2] rho2Core t :=
  deriv2_cmul (contDiff_rho2Core.of_le le_top) _ t
/-- Third derivative of `Dynamics.rho2Paper y₀`. -/
theorem deriv3_rho2Paper (y₀ t : ℝ) :
    deriv^[3] (rho2Paper y₀) t = y₀ ^ (-(7 / 2 : ℝ)) * deriv^[3] rho2Core t :=
  deriv3_cmul (contDiff_rho2Core.of_le le_top) _ t
@[simp] theorem deriv_rho2Paper_zero (y₀ : ℝ) : deriv (rho2Paper y₀) 0 = 0 := by
  rw [deriv_rho2Paper, deriv_rho2Core_zero, mul_zero]
@[simp] theorem deriv2_rho2Paper_zero (y₀ : ℝ) : deriv^[2] (rho2Paper y₀) 0 = 0 := by
  rw [deriv2_rho2Paper, deriv2_rho2Core_zero, mul_zero]

/-! ### 2. Perturbative Exponent and Exponential vs. Taylor Approximations -/

/-- Second-order perturbative exponent $\varepsilon\rho_1(t) + \varepsilon^2\rho_2(t)$. -/
noncomputable def pertExponent (y₀ ε t : ℝ) : ℝ := ε * rho1 y₀ t + ε ^ 2 * rho2 y₀ t
theorem pertExponent_def (y₀ ε t : ℝ) :
    pertExponent y₀ ε t = ε * rho1 y₀ t + ε ^ 2 * rho2 y₀ t := by rfl

/-- Verbatim second-order perturbative exponent using `Dynamics.rho2Paper`. -/
noncomputable def pertExponentPaper (y₀ ε t : ℝ) : ℝ := ε * rho1 y₀ t + ε ^ 2 * rho2Paper y₀ t
theorem pertExponentPaper_def (y₀ ε t : ℝ) :
    pertExponentPaper y₀ ε t = ε * rho1 y₀ t + ε ^ 2 * rho2Paper y₀ t := by rfl

/-- `Dynamics.pertExponent y₀ ε` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_pertExponent (y₀ ε : ℝ) : ContDiff ℝ ⊤ (pertExponent y₀ ε) :=
  (contDiff_const.mul (contDiff_rho1 y₀)).add (contDiff_const.mul (contDiff_rho2 y₀))

/-- `Dynamics.pertExponentPaper y₀ ε` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_pertExponentPaper (y₀ ε : ℝ) : ContDiff ℝ ⊤ (pertExponentPaper y₀ ε) :=
  (contDiff_const.mul (contDiff_rho1 y₀)).add (contDiff_const.mul (contDiff_rho2Paper y₀))

@[simp] theorem pertExponent_one_eq_paper (ε t : ℝ) :
    pertExponent 1 ε t = pertExponentPaper 1 ε t := by simp [pertExponent, pertExponentPaper]

/-- Bridge between `Dynamics.pertExponent` and `Dynamics.pertExponentPaper` at $y_0 = 1$. -/
theorem pertExponent_eq_paper_of_eq_one {y₀ : ℝ} (hy₀ : y₀ = 1) (ε t : ℝ) :
    pertExponent y₀ ε t = pertExponentPaper y₀ ε t := by
  subst hy₀; exact pertExponent_one_eq_paper ε t

@[simp] theorem pertExponent_zero (y₀ ε : ℝ) : pertExponent y₀ ε 0 = 0 := by simp [pertExponent]
@[simp] theorem pertExponentPaper_zero (y₀ ε : ℝ) : pertExponentPaper y₀ ε 0 = 0 := by
  simp [pertExponentPaper]

/-- First derivative of `Dynamics.pertExponent y₀ ε`. -/
theorem deriv_pertExponent (y₀ ε t : ℝ) :
    deriv (pertExponent y₀ ε) t = ε * deriv (rho1 y₀) t + ε ^ 2 * deriv (rho2 y₀) t :=
  deriv_lincomb ((contDiff_rho1 y₀).differentiable (by simp))
    ((contDiff_rho2 y₀).differentiable (by simp)) ε (ε ^ 2) t
/-- Second derivative of `Dynamics.pertExponent y₀ ε`. -/
theorem deriv2_pertExponent (y₀ ε t : ℝ) :
    deriv^[2] (pertExponent y₀ ε) t =
      ε * deriv^[2] (rho1 y₀) t + ε ^ 2 * deriv^[2] (rho2 y₀) t :=
  deriv2_lincomb ((contDiff_rho1 y₀).of_le le_top) ((contDiff_rho2 y₀).of_le le_top) ε (ε ^ 2) t
/-- Third derivative of `Dynamics.pertExponent y₀ ε`. -/
theorem deriv3_pertExponent (y₀ ε t : ℝ) :
    deriv^[3] (pertExponent y₀ ε) t =
      ε * deriv^[3] (rho1 y₀) t + ε ^ 2 * deriv^[3] (rho2 y₀) t :=
  deriv3_lincomb ((contDiff_rho1 y₀).of_le le_top) ((contDiff_rho2 y₀).of_le le_top) ε (ε ^ 2) t

/-- First derivative of `Dynamics.pertExponentPaper y₀ ε`. -/
theorem deriv_pertExponentPaper (y₀ ε t : ℝ) :
    deriv (pertExponentPaper y₀ ε) t =
      ε * deriv (rho1 y₀) t + ε ^ 2 * deriv (rho2Paper y₀) t :=
  deriv_lincomb ((contDiff_rho1 y₀).differentiable (by simp))
    ((contDiff_rho2Paper y₀).differentiable (by simp)) ε (ε ^ 2) t
/-- Second derivative of `Dynamics.pertExponentPaper y₀ ε`. -/
theorem deriv2_pertExponentPaper (y₀ ε t : ℝ) :
    deriv^[2] (pertExponentPaper y₀ ε) t =
      ε * deriv^[2] (rho1 y₀) t + ε ^ 2 * deriv^[2] (rho2Paper y₀) t :=
  deriv2_lincomb ((contDiff_rho1 y₀).of_le le_top)
    ((contDiff_rho2Paper y₀).of_le le_top) ε (ε ^ 2) t
/-- Third derivative of `Dynamics.pertExponentPaper y₀ ε`. -/
theorem deriv3_pertExponentPaper (y₀ ε t : ℝ) :
    deriv^[3] (pertExponentPaper y₀ ε) t =
      ε * deriv^[3] (rho1 y₀) t + ε ^ 2 * deriv^[3] (rho2Paper y₀) t :=
  deriv3_lincomb ((contDiff_rho1 y₀).of_le le_top)
    ((contDiff_rho2Paper y₀).of_le le_top) ε (ε ^ 2) t

@[simp] theorem deriv_pertExponent_zero (y₀ ε : ℝ) : deriv (pertExponent y₀ ε) 0 = 0 := by
  rw [deriv_pertExponent, deriv_rho1_zero, deriv_rho2_zero]; ring
@[simp] theorem deriv2_pertExponent_zero (y₀ ε : ℝ) : deriv^[2] (pertExponent y₀ ε) 0 = 0 := by
  rw [deriv2_pertExponent, deriv2_rho1_zero, deriv2_rho2_zero]; ring
@[simp] theorem deriv_pertExponentPaper_zero (y₀ ε : ℝ) :
    deriv (pertExponentPaper y₀ ε) 0 = 0 := by
  rw [deriv_pertExponentPaper, deriv_rho1_zero, deriv_rho2Paper_zero]; ring
@[simp] theorem deriv2_pertExponentPaper_zero (y₀ ε : ℝ) :
    deriv^[2] (pertExponentPaper y₀ ε) 0 = 0 := by
  rw [deriv2_pertExponentPaper, deriv2_rho1_zero, deriv2_rho2Paper_zero]; ring

private lemma deriv_mul_exp {y₀ : ℝ} {u : ℝ → ℝ} {t : ℝ} (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ y₀ * Real.exp (u s)) t = (y₀ * Real.exp (u t)) * deriv u t :=
  ((hu.hasDerivAt.exp).const_mul y₀).congr_deriv (by ring) |>.deriv

private lemma deriv2_mul_exp {y₀ : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    deriv^[2] (fun s ↦ y₀ * Real.exp (u s)) t =
      (y₀ * Real.exp (u t)) * ((deriv u t) ^ 2 + deriv^[2] u t) := by
  change deriv (deriv (fun s ↦ y₀ * Real.exp (u s))) t = _
  have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
  rw [show deriv (fun s ↦ y₀ * Real.exp (u s)) = fun s ↦ (y₀ * Real.exp (u s)) * deriv u s
    from funext fun s ↦ deriv_mul_exp (hu1 s)]
  have h1 : HasDerivAt (fun s ↦ y₀ * Real.exp (u s)) ((y₀ * Real.exp (u t)) * deriv u t) t :=
    (((hu1 t).hasDerivAt.exp).const_mul y₀).congr_deriv (by ring)
  have h2 : HasDerivAt (deriv u) (deriv^[2] u t) t := (hu.differentiable_deriv_two t).hasDerivAt
  exact (h1.fun_mul h2).congr_deriv (by ring) |>.deriv

private lemma deriv3_mul_exp {y₀ : ℝ} {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (t : ℝ) :
    deriv^[3] (fun s ↦ y₀ * Real.exp (u s)) t =
      (y₀ * Real.exp (u t)) *
        ((deriv u t) ^ 3 + 3 * deriv u t * deriv^[2] u t + deriv^[3] u t) := by
  change deriv (deriv^[2] (fun s ↦ y₀ * Real.exp (u s))) t = _
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  rw [show deriv^[2] (fun s ↦ y₀ * Real.exp (u s)) =
      fun s ↦ (y₀ * Real.exp (u s)) * ((deriv u s) ^ 2 + deriv^[2] u s)
    from funext (deriv2_mul_exp hu2)]
  have hu1 : Differentiable ℝ u := hu2.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv u) := hu2.differentiable_deriv_two
  have hd2 : Differentiable ℝ (deriv^[2] u) := hu.deriv'.differentiable_deriv_two
  have h1 : HasDerivAt (fun s ↦ y₀ * Real.exp (u s)) ((y₀ * Real.exp (u t)) * deriv u t) t :=
    (((hu1 t).hasDerivAt.exp).const_mul y₀).congr_deriv (by ring)
  have hsq : HasDerivAt (fun s ↦ (deriv u s) ^ 2) (2 * deriv u t * deriv^[2] u t) t := by
    have hd_eq : deriv (deriv u) t = deriv^[2] u t := rfl
    exact ((hd1 t).hasDerivAt.pow 2).congr_deriv (by rw [hd_eq]; ring)
  have h2 := hsq.fun_add (hd2 t).hasDerivAt
  have hd3 : deriv (deriv^[2] u) t = deriv^[3] u t := rfl
  exact (h1.fun_mul h2).congr_deriv (by rw [hd3]; ring) |>.deriv

/-- Positivity-preserving second-order exponential perturbative approximation
 (`paper4.tex` lines 295–298). -/
noncomputable def yExpPert (y₀ ε t : ℝ) : ℝ := y₀ * Real.exp (pertExponent y₀ ε t)
theorem yExpPert_def (y₀ ε t : ℝ) : yExpPert y₀ ε t = y₀ * Real.exp (pertExponent y₀ ε t) := by rfl

/-- Verbatim second-order exponential perturbative approximation using
`Dynamics.pertExponentPaper`. -/
noncomputable def yExpPertPaper (y₀ ε t : ℝ) : ℝ := y₀ * Real.exp (pertExponentPaper y₀ ε t)
theorem yExpPertPaper_def (y₀ ε t : ℝ) :
    yExpPertPaper y₀ ε t = y₀ * Real.exp (pertExponentPaper y₀ ε t) := by rfl

/-- At $y_0 = 1$, `Dynamics.yExpPert` and `Dynamics.yExpPertPaper` agree. -/
theorem yExpPert_one_eq_paper (ε t : ℝ) : yExpPert 1 ε t = yExpPertPaper 1 ε t := by
  simp [yExpPert, yExpPertPaper]

/-- Logarithmic exponential form of `Dynamics.yExpPert` (`paper4.tex` line 333). -/
theorem yExpPert_eq_exp_log {y₀ : ℝ} (hy₀ : 0 < y₀) (ε t : ℝ) :
    yExpPert y₀ ε t = Real.exp (Real.log y₀ + ε * rho1 y₀ t + ε ^ 2 * rho2 y₀ t) := by
  rw [yExpPert_def, pertExponent_def, add_assoc, Real.exp_add, Real.exp_add, Real.exp_log hy₀,
    ← Real.exp_add]

/-- `Dynamics.yExpPert y₀ ε` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_yExpPert (y₀ ε : ℝ) : ContDiff ℝ ⊤ (yExpPert y₀ ε) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_pertExponent y₀ ε))
/-- `Dynamics.yExpPertPaper y₀ ε` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_yExpPertPaper (y₀ ε : ℝ) : ContDiff ℝ ⊤ (yExpPertPaper y₀ ε) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_pertExponentPaper y₀ ε))

/-- First derivative of `Dynamics.yExpPert y₀ ε`. -/
theorem deriv_yExpPert (y₀ ε t : ℝ) :
    deriv (yExpPert y₀ ε) t = yExpPert y₀ ε t * deriv (pertExponent y₀ ε) t :=
  deriv_mul_exp ((contDiff_pertExponent y₀ ε).differentiable (by simp) t)
/-- Second derivative of `Dynamics.yExpPert y₀ ε`. -/
theorem deriv2_yExpPert (y₀ ε t : ℝ) :
    deriv^[2] (yExpPert y₀ ε) t =
      yExpPert y₀ ε t * ((deriv (pertExponent y₀ ε) t) ^ 2 + deriv^[2] (pertExponent y₀ ε) t) :=
  deriv2_mul_exp ((contDiff_pertExponent y₀ ε).of_le le_top) t
/-- Third derivative of `Dynamics.yExpPert y₀ ε`. -/
theorem deriv3_yExpPert (y₀ ε t : ℝ) :
    deriv^[3] (yExpPert y₀ ε) t =
      yExpPert y₀ ε t *
        ((deriv (pertExponent y₀ ε) t) ^ 3 +
          3 * deriv (pertExponent y₀ ε) t * deriv^[2] (pertExponent y₀ ε) t +
          deriv^[3] (pertExponent y₀ ε) t) :=
  deriv3_mul_exp ((contDiff_pertExponent y₀ ε).of_le le_top) t

/-- First derivative of `Dynamics.yExpPertPaper y₀ ε`. -/
theorem deriv_yExpPertPaper (y₀ ε t : ℝ) :
    deriv (yExpPertPaper y₀ ε) t = yExpPertPaper y₀ ε t * deriv (pertExponentPaper y₀ ε) t :=
  deriv_mul_exp ((contDiff_pertExponentPaper y₀ ε).differentiable (by simp) t)
/-- Second derivative of `Dynamics.yExpPertPaper y₀ ε`. -/
theorem deriv2_yExpPertPaper (y₀ ε t : ℝ) :
    deriv^[2] (yExpPertPaper y₀ ε) t =
      yExpPertPaper y₀ ε t *
        ((deriv (pertExponentPaper y₀ ε) t) ^ 2 + deriv^[2] (pertExponentPaper y₀ ε) t) :=
  deriv2_mul_exp ((contDiff_pertExponentPaper y₀ ε).of_le le_top) t
/-- Third derivative of `Dynamics.yExpPertPaper y₀ ε`. -/
theorem deriv3_yExpPertPaper (y₀ ε t : ℝ) :
    deriv^[3] (yExpPertPaper y₀ ε) t =
      yExpPertPaper y₀ ε t *
        ((deriv (pertExponentPaper y₀ ε) t) ^ 3 +
          3 * deriv (pertExponentPaper y₀ ε) t * deriv^[2] (pertExponentPaper y₀ ε) t +
          deriv^[3] (pertExponentPaper y₀ ε) t) :=
  deriv3_mul_exp ((contDiff_pertExponentPaper y₀ ε).of_le le_top) t

@[simp] theorem yExpPert_zero (y₀ ε : ℝ) : yExpPert y₀ ε 0 = y₀ := by simp [yExpPert]
@[simp] theorem deriv_yExpPert_zero (y₀ ε : ℝ) : deriv (yExpPert y₀ ε) 0 = 0 := by
  rw [deriv_yExpPert, deriv_pertExponent_zero, mul_zero]
@[simp] theorem deriv2_yExpPert_zero (y₀ ε : ℝ) : deriv^[2] (yExpPert y₀ ε) 0 = 0 := by
  rw [deriv2_yExpPert, deriv_pertExponent_zero, deriv2_pertExponent_zero]; ring
@[simp] theorem yExpPertPaper_zero (y₀ ε : ℝ) : yExpPertPaper y₀ ε 0 = y₀ := by simp [yExpPertPaper]
@[simp] theorem deriv_yExpPertPaper_zero (y₀ ε : ℝ) : deriv (yExpPertPaper y₀ ε) 0 = 0 := by
  rw [deriv_yExpPertPaper, deriv_pertExponentPaper_zero, mul_zero]
@[simp] theorem deriv2_yExpPertPaper_zero (y₀ ε : ℝ) :
    deriv^[2] (yExpPertPaper y₀ ε) 0 = 0 := by
  rw [deriv2_yExpPertPaper, deriv_pertExponentPaper_zero, deriv2_pertExponentPaper_zero]; ring

/-- `Dynamics.yExpPert` preserves strict positivity $y(t) > 0$ whenever $y_0 > 0$
(`paper4.tex` lines 324–335). -/
theorem yExpPert_pos {y₀ : ℝ} (hy₀ : 0 < y₀) (ε t : ℝ) : 0 < yExpPert y₀ ε t :=
  mul_pos hy₀ (Real.exp_pos _)

/-- `Dynamics.yExpPertPaper` preserves strict positivity $y(t) > 0$ whenever $y_0 > 0$. -/
theorem yExpPertPaper_pos {y₀ : ℝ} (hy₀ : 0 < y₀) (ε t : ℝ) : 0 < yExpPertPaper y₀ ε t :=
  mul_pos hy₀ (Real.exp_pos _)

/-- Direct second-order Taylor polynomial expansion of `Dynamics.yExpPert` in $\varepsilon$
(`paper4.tex` lines 339–342). -/
noncomputable def yTaylorPert (y₀ ε t : ℝ) : ℝ :=
  y₀ * (1 + ε * rho1 y₀ t + ε ^ 2 * (rho2 y₀ t + (1 / 2 : ℝ) * (rho1 y₀ t) ^ 2))
theorem yTaylorPert_def (y₀ ε t : ℝ) :
    yTaylorPert y₀ ε t =
      y₀ * (1 + ε * rho1 y₀ t + ε ^ 2 * (rho2 y₀ t + (1 / 2 : ℝ) * (rho1 y₀ t) ^ 2)) := by rfl

/-- Direct second-order Taylor polynomial expansion using `Dynamics.rho2Paper`. -/
noncomputable def yTaylorPertPaper (y₀ ε t : ℝ) : ℝ :=
  y₀ * (1 + ε * rho1 y₀ t + ε ^ 2 * (rho2Paper y₀ t + (1 / 2 : ℝ) * (rho1 y₀ t) ^ 2))
theorem yTaylorPertPaper_def (y₀ ε t : ℝ) :
    yTaylorPertPaper y₀ ε t =
      y₀ * (1 + ε * rho1 y₀ t + ε ^ 2 * (rho2Paper y₀ t + (1 / 2 : ℝ) * (rho1 y₀ t) ^ 2)) := by rfl

private lemma abs_sub_le_abs_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [sub_eq_add_neg]; exact (abs_add_le x (-y)).trans_eq (by rw [abs_neg])

private lemma quad_abs_le {a b ε : ℝ} (hε1 : |ε| ≤ 1) :
    |ε * a + ε ^ 2 * b| ≤ (|a| + |b|) * |ε| := by
  calc
    |ε * a + ε ^ 2 * b| ≤ |ε * a| + |ε ^ 2 * b| := abs_add_le _ _
    _ = |ε| * |a| + |ε| ^ 2 * |b| := by rw [abs_mul, abs_mul, abs_pow]
    _ ≤ |ε| * |a| + |ε| * |b| := by gcongr; nlinarith [abs_nonneg ε]
    _ = (|a| + |b|) * |ε| := by ring

private lemma exists_quad_scale_le_one (c a b : ℝ) (hc : 0 < c) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ δ → c * |ε * a + ε ^ 2 * b| ≤ 1 ∧ |ε| ≤ 1 := by
  refine ⟨min 1 (1 / (c * (|a| + |b|) + 1)), by positivity, fun ε hε ↦ ?_⟩
  have hε1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
  have hε2 : |ε| ≤ 1 / (c * (|a| + |b|) + 1) := hε.trans (min_le_right _ _)
  refine ⟨?_, hε1⟩
  calc
    c * |ε * a + ε ^ 2 * b| ≤ c * ((|a| + |b|) * |ε|) := by gcongr; exact quad_abs_le hε1
    _ = c * (|a| + |b|) * |ε| := by ring
    _ ≤ (c * (|a| + |b|) + 1) * (1 / (c * (|a| + |b|) + 1)) := by
      gcongr; linarith [mul_nonneg hc.le (add_nonneg (abs_nonneg a) (abs_nonneg b))]
    _ = 1 := by field_simp

/-- `Dynamics.yTaylorPert` agrees with `Dynamics.yExpPert` up to $O(\varepsilon^3)$ as
$\varepsilon \to 0$. -/
theorem isBigO_yExpPert_sub_yTaylorPert_cube (y₀ t : ℝ) :
    (fun ε ↦ yExpPert y₀ ε t - yTaylorPert y₀ ε t) =O[nhds 0] (fun ε ↦ ε ^ 3) := by
  set a := rho1 y₀ t
  set b := rho2 y₀ t
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_quad_scale_le_one 1 a b zero_lt_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨|y₀| * ((|a| + |b|) ^ 3 + |a * b| + (1 / 2 : ℝ) * b ^ 2), ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {ε} hε ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  obtain ⟨hx1', hε1⟩ := hδ_spec ε hε.le
  have hx1 : |ε * a + ε ^ 2 * b| ≤ 1 := by simpa using hx1'
  set x := ε * a + ε ^ 2 * b
  have hexp : |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
    have hb := Real.exp_bound hx1 (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      div_one] at hb
    have hfact : (Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * 3) ≤ 1 := by norm_num
    exact hb.trans (mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) 3) hfact)
  have hx_le : |x| ≤ (|a| + |b|) * |ε| := quad_abs_le hε1
  have hpoly : 1 + x + x ^ 2 / 2 - (1 + ε * a + (b + (1 / 2 : ℝ) * a ^ 2) * ε ^ 2) =
      ε ^ 3 * (a * b + (1 / 2 : ℝ) * b ^ 2 * ε) := by dsimp [x]; ring
  have hpoly_abs :
      |1 + x + x ^ 2 / 2 - (1 + ε * a + (b + (1 / 2 : ℝ) * a ^ 2) * ε ^ 2)| ≤
        (|a * b| + (1 / 2 : ℝ) * b ^ 2) * |ε| ^ 3 := by
    have hin : |a * b + (1 / 2 : ℝ) * b ^ 2 * ε| ≤ |a * b| + (1 / 2 : ℝ) * b ^ 2 := by
      calc
        |a * b + (1 / 2 : ℝ) * b ^ 2 * ε| ≤ |a * b| + |(1 / 2 : ℝ) * b ^ 2 * ε| :=
          abs_add_le _ _
        _ = |a * b| + (1 / 2 : ℝ) * b ^ 2 * |ε| := by
          rw [abs_mul ((1 / 2 : ℝ) * b ^ 2) ε,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * b ^ 2)]
        _ ≤ |a * b| + (1 / 2 : ℝ) * b ^ 2 * 1 := by gcongr
        _ = |a * b| + (1 / 2 : ℝ) * b ^ 2 := by ring
    rw [hpoly, abs_mul, abs_pow]
    calc
      |ε| ^ 3 * |a * b + (1 / 2 : ℝ) * b ^ 2 * ε|
        ≤ |ε| ^ 3 * (|a * b| + (1 / 2 : ℝ) * b ^ 2) := by gcongr
      _ = (|a * b| + (1 / 2 : ℝ) * b ^ 2) * |ε| ^ 3 := by ring
  have hdiff : yExpPert y₀ ε t - yTaylorPert y₀ ε t =
      y₀ * (Real.exp x - (1 + ε * a + (b + (1 / 2 : ℝ) * a ^ 2) * ε ^ 2)) := by
    rw [yExpPert_def, pertExponent_def, yTaylorPert_def]
    change y₀ * Real.exp x - y₀ * (1 + ε * a + ε ^ 2 * (b + (1 / 2 : ℝ) * a ^ 2)) = _
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul, abs_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg y₀)
  calc
    |Real.exp x - (1 + ε * a + (b + (1 / 2 : ℝ) * a ^ 2) * ε ^ 2)|
      = |(Real.exp x - (1 + x + x ^ 2 / 2)) +
          (1 + x + x ^ 2 / 2 - (1 + ε * a + (b + (1 / 2 : ℝ) * a ^ 2) * ε ^ 2))| := by ring_nf
    _ ≤ |Real.exp x - (1 + x + x ^ 2 / 2)| +
          |1 + x + x ^ 2 / 2 - (1 + ε * a + (b + (1 / 2 : ℝ) * a ^ 2) * ε ^ 2)| :=
        abs_add_le _ _
    _ ≤ |x| ^ 3 + (|a * b| + (1 / 2 : ℝ) * b ^ 2) * |ε| ^ 3 := add_le_add hexp hpoly_abs
    _ ≤ ((|a| + |b|) * |ε|) ^ 3 + (|a * b| + (1 / 2 : ℝ) * b ^ 2) * |ε| ^ 3 := by gcongr
    _ = ((|a| + |b|) ^ 3 + |a * b| + (1 / 2 : ℝ) * b ^ 2) * |ε| ^ 3 := by ring

private lemma rho1Core_abs_le (t : ℝ) : |rho1Core t| ≤ (1 / 2 : ℝ) := by
  rw [rho1Core_def]
  calc
    |(1 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t)|
      ≤ |(1 / 3 : ℝ) * Real.sin t| + |(1 / 6 : ℝ) * Real.sin (2 * t)| := abs_sub_le_abs_add _ _
    _ = (1 / 3 : ℝ) * |Real.sin t| + (1 / 6 : ℝ) * |Real.sin (2 * t)| := by simp [abs_mul]
    _ ≤ (1 / 3 : ℝ) * 1 + (1 / 6 : ℝ) * 1 := by gcongr <;> exact Real.abs_sin_le_one _
    _ = (1 / 2 : ℝ) := by norm_num

private lemma rho2Core_secular_upper (k : ℕ) :
    let t := 2 * (k : ℝ) * Real.pi - Real.pi / 4
    rho2Core t ≤ 1 - (5 / 96 : ℝ) * t := by
  intro t
  have hsin : Real.sin (2 * t) = -1 := by
    have ht2 : 2 * t = -Real.pi / 2 + (2 * k : ℕ) * (2 * Real.pi) := by
      dsimp [t]; push_cast; ring
    rw [ht2, Real.sin_add_nat_mul_two_pi]; simp [neg_div]
  rw [rho2Core_def, hsin]
  have h1 := Real.neg_one_le_cos t
  have h1' := Real.cos_le_one t
  have h2 := Real.neg_one_le_cos (2 * t)
  have h2' := Real.cos_le_one (2 * t)
  have h3 := Real.neg_one_le_cos (3 * t)
  have h3' := Real.cos_le_one (3 * t)
  have h4 := Real.neg_one_le_cos (4 * t)
  have h4' := Real.cos_le_one (4 * t)
  linarith

private lemma exists_taylor_poly_neg {y₀ ε p : ℝ} (hy₀ : 0 < y₀) (hp : 0 < p) (hε : ε ≠ 0) :
    ∃ t > 0, y₀ * (1 + ε * rho1 y₀ t +
      ε ^ 2 * (p * rho2Core t + (1 / 2 : ℝ) * (rho1 y₀ t) ^ 2)) < 0 := by
  set c₁ := y₀ ^ (-(7 / 2 : ℝ))
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hy₀ _
  set B := 1 + |ε| * c₁ * (1 / 2 : ℝ) + ε ^ 2 * ((1 / 2 : ℝ) * (c₁ * (1 / 2 : ℝ)) ^ 2)
  have hc₂ : 0 < ε ^ 2 * p := mul_pos (sq_pos_of_ne_zero hε) hp
  set D := (5 / 96 : ℝ) * (ε ^ 2 * p) * (2 * Real.pi)
  have hD : 0 < D := by have := Real.pi_pos; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + ε ^ 2 * p) / D + 1)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have hB : 0 ≤ B := by positivity
    have : 0 ≤ (B + ε ^ 2 * p) / D := by positivity
    linarith
  set t := 2 * (k : ℝ) * Real.pi - Real.pi / 4
  have ht_pos : 0 < t := by
    have hpi := Real.pi_pos
    have h2pi : 2 * Real.pi ≤ 2 * (k : ℝ) * Real.pi := by nlinarith
    dsimp [t]; linarith
  refine ⟨t, ht_pos, mul_neg_of_pos_of_neg hy₀ ?_⟩
  have hr1 : |rho1 y₀ t| ≤ c₁ * (1 / 2 : ℝ) := by
    rw [rho1_def, abs_mul, abs_of_pos hc₁]
    exact mul_le_mul_of_nonneg_left (rho1Core_abs_le t) hc₁.le
  have h1 : ε * rho1 y₀ t ≤ |ε| * c₁ * (1 / 2 : ℝ) := by
    calc
      ε * rho1 y₀ t ≤ |ε * rho1 y₀ t| := le_abs_self _
      _ = |ε| * |rho1 y₀ t| := abs_mul _ _
      _ ≤ |ε| * (c₁ * (1 / 2 : ℝ)) := by gcongr
      _ = |ε| * c₁ * (1 / 2 : ℝ) := by ring
  have h2 : (rho1 y₀ t) ^ 2 ≤ (c₁ * (1 / 2 : ℝ)) ^ 2 := by
    nlinarith [sq_abs (rho1 y₀ t), abs_nonneg (rho1 y₀ t)]
  have h3 : rho2Core t ≤ 1 - (5 / 96 : ℝ) * t := rho2Core_secular_upper k
  have h_prod : ε ^ 2 * (p * rho2Core t) ≤ ε ^ 2 * (p * (1 - (5 / 96 : ℝ) * t)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hp.le) (sq_nonneg ε)
  have h_sq : ε ^ 2 * ((1 / 2 : ℝ) * (rho1 y₀ t) ^ 2) ≤
      ε ^ 2 * ((1 / 2 : ℝ) * (c₁ * (1 / 2 : ℝ)) ^ 2) := by gcongr
  have hB_bound :
      1 + ε * rho1 y₀ t + ε ^ 2 * (p * rho2Core t + (1 / 2 : ℝ) * (rho1 y₀ t) ^ 2) ≤
        B + ε ^ 2 * p - (5 / 96 : ℝ) * (ε ^ 2 * p) * t := by dsimp [B]; linarith
  have hk' : (B + ε ^ 2 * p) / D < (k : ℝ) - 1 := by linarith
  have hmul : B + ε ^ 2 * p < ((k : ℝ) - 1) * D := (div_lt_iff₀ hD).mp hk'
  have ht_ge : ((k : ℝ) - 1) * (2 * Real.pi) ≤ t := by dsimp [t]; linarith [Real.pi_pos]
  have hmain : B + ε ^ 2 * p < (5 / 96 : ℝ) * (ε ^ 2 * p) * t := by
    calc
      B + ε ^ 2 * p < ((k : ℝ) - 1) * D := hmul
      _ = ((5 / 96 : ℝ) * (ε ^ 2 * p)) * (((k : ℝ) - 1) * (2 * Real.pi)) := by dsimp [D]; ring
      _ ≤ ((5 / 96 : ℝ) * (ε ^ 2 * p)) * t := by gcongr
      _ = (5 / 96 : ℝ) * (ε ^ 2 * p) * t := by ring
  linarith

/-- Direct second-order Taylor expansion `Dynamics.yTaylorPert` fails to preserve positivity for
every nonzero $\varepsilon$ (`paper4.tex` lines 339–342). -/
theorem exists_yTaylorPert_neg {y₀ ε : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0) :
    ∃ t > 0, yTaylorPert y₀ ε t < 0 := by
  simpa [yTaylorPert_def, rho2_def] using
    exists_taylor_poly_neg hy₀ (Real.rpow_pos_of_pos hy₀ (-7 : ℝ)) hε

/-- Verbatim direct second-order Taylor expansion `Dynamics.yTaylorPertPaper` also fails to
preserve positivity for every nonzero $\varepsilon$. -/
theorem exists_yTaylorPertPaper_neg {y₀ ε : ℝ} (hy₀ : 0 < y₀) (hε : ε ≠ 0) :
    ∃ t > 0, yTaylorPertPaper y₀ ε t < 0 := by
  simpa [yTaylorPertPaper_def, rho2Paper_def] using
    exists_taylor_poly_neg hy₀ (Real.rpow_pos_of_pos hy₀ (-(7 / 2 : ℝ))) hε

/-! ### 3. Cumulant ODE Hierarchy, $O(\varepsilon^3)$ Residual, and Counterexamples -/

private lemma rho1Core_cumulant_ode (t : ℝ) :
    deriv^[3] rho1Core t + 4 * deriv rho1Core t = Real.cos t := by
  rw [deriv3_rho1Core, deriv_rho1Core]; ring

private lemma rho2Core_cumulant_ode (t : ℝ) :
    deriv^[3] rho2Core t + 4 * deriv rho2Core t +
      3 * deriv rho1Core t * deriv^[2] rho1Core t =
      -(7 / 2 : ℝ) * rho1Core t * Real.cos t := by
  rw [deriv3_rho2Core, deriv_rho2Core, deriv_rho1Core, deriv2_rho1Core, rho1Core_def]
  have h1 : Real.sin t * Real.cos t = (1 / 2 : ℝ) * Real.sin (2 * t) := by
    rw [Real.sin_two_mul]; ring
  have h2 : Real.cos t * Real.sin (2 * t) =
      (1 / 2 : ℝ) * (Real.sin (3 * t) + Real.sin t) := by
    have ha := Real.sin_add (2 * t) t
    have hb := Real.sin_sub (2 * t) t
    rw [show 2 * t + t = 3 * t by ring] at ha
    rw [show 2 * t - t = t by ring] at hb
    linarith
  have h3 : Real.sin t * Real.cos (2 * t) =
      (1 / 2 : ℝ) * (Real.sin (3 * t) - Real.sin t) := by
    have ha := Real.sin_add (2 * t) t
    have hb := Real.sin_sub (2 * t) t
    rw [show 2 * t + t = 3 * t by ring] at ha
    rw [show 2 * t - t = t by ring] at hb
    linarith
  have h4 : Real.sin (2 * t) * Real.cos (2 * t) = (1 / 2 : ℝ) * Real.sin (4 * t) := by
    have hs := Real.sin_two_mul (2 * t)
    rw [show 2 * (2 * t) = 4 * t by ring] at hs
    linarith
  calc
    -(1 / 24 : ℝ) * Real.sin t - (7 / 72 : ℝ) * Real.sin (2 * t) -
        (3 / 8 : ℝ) * Real.sin (3 * t) + (4 / 9 : ℝ) * Real.sin (4 * t) -
        (5 / 12 : ℝ) * t * Real.cos (2 * t) +
      4 * ((1 / 24 : ℝ) * Real.sin t - (23 / 288 : ℝ) * Real.sin (2 * t) +
        (1 / 24 : ℝ) * Real.sin (3 * t) - (1 / 36 : ℝ) * Real.sin (4 * t) +
        (5 / 48 : ℝ) * t * Real.cos (2 * t)) +
      3 * ((1 / 3 : ℝ) * Real.cos t - (1 / 3 : ℝ) * Real.cos (2 * t)) *
        (-(1 / 3 : ℝ) * Real.sin t + (2 / 3 : ℝ) * Real.sin (2 * t))
      = (1 / 8 : ℝ) * Real.sin t - (5 / 12 : ℝ) * Real.sin (2 * t) -
          (5 / 24 : ℝ) * Real.sin (3 * t) + (1 / 3 : ℝ) * Real.sin (4 * t) -
          (1 / 3 : ℝ) * (Real.sin t * Real.cos t) +
          (2 / 3 : ℝ) * (Real.cos t * Real.sin (2 * t)) +
          (1 / 3 : ℝ) * (Real.sin t * Real.cos (2 * t)) -
          (2 / 3 : ℝ) * (Real.sin (2 * t) * Real.cos (2 * t)) := by ring
    _ = (7 / 24 : ℝ) * Real.sin t - (7 / 12 : ℝ) * Real.sin (2 * t) +
          (7 / 24 : ℝ) * Real.sin (3 * t) := by rw [h1, h2, h3, h4]; ring
    _ = -(7 / 6 : ℝ) * (Real.sin t * Real.cos t) +
          (7 / 12 : ℝ) * (Real.cos t * Real.sin (2 * t)) := by rw [h1, h2]; ring
    _ = -(7 / 2 : ℝ) * ((1 / 3 : ℝ) * Real.sin t - (1 / 6 : ℝ) * Real.sin (2 * t)) *
          Real.cos t := by ring

/-- First-order cumulant ODE $\rho_1''' + 4\rho_1' = y_0^{-7/2}\cos t$. -/
theorem rho1_cumulant_ode (y₀ t : ℝ) :
    deriv^[3] (rho1 y₀) t + 4 * deriv (rho1 y₀) t = y₀ ^ (-(7 / 2 : ℝ)) * Real.cos t := by
  rw [deriv3_rho1, deriv_rho1]
  calc
    y₀ ^ (-(7 / 2 : ℝ)) * deriv^[3] rho1Core t + 4 * (y₀ ^ (-(7 / 2 : ℝ)) * deriv rho1Core t)
      = y₀ ^ (-(7 / 2 : ℝ)) * (deriv^[3] rho1Core t + 4 * deriv rho1Core t) := by ring
    _ = y₀ ^ (-(7 / 2 : ℝ)) * Real.cos t := by rw [rho1Core_cumulant_ode]

/-- Second-order cumulant ODE
$\rho_2''' + 4\rho_2' + 3\rho_1'\rho_1'' = -\frac{7}{2}y_0^{-7/2}\rho_1\cos t$. -/
theorem rho2_cumulant_ode {y₀ : ℝ} (hy₀ : 0 < y₀) (t : ℝ) :
    deriv^[3] (rho2 y₀) t + 4 * deriv (rho2 y₀) t +
      3 * deriv (rho1 y₀) t * deriv^[2] (rho1 y₀) t =
      -(7 / 2 : ℝ) * y₀ ^ (-(7 / 2 : ℝ)) * rho1 y₀ t * Real.cos t := by
  rw [deriv3_rho2, deriv_rho2, deriv_rho1, deriv2_rho1, rho1_def]
  have hrpow : y₀ ^ (-(7 / 2 : ℝ)) * y₀ ^ (-(7 / 2 : ℝ)) = y₀ ^ (-7 : ℝ) := by
    rw [← Real.rpow_add hy₀]; norm_num
  have h := rho2Core_cumulant_ode t
  calc
    y₀ ^ (-7 : ℝ) * deriv^[3] rho2Core t + 4 * (y₀ ^ (-7 : ℝ) * deriv rho2Core t) +
        3 * (y₀ ^ (-(7 / 2 : ℝ)) * deriv rho1Core t) *
          (y₀ ^ (-(7 / 2 : ℝ)) * deriv^[2] rho1Core t)
      = y₀ ^ (-7 : ℝ) * (deriv^[3] rho2Core t + 4 * deriv rho2Core t +
          3 * deriv rho1Core t * deriv^[2] rho1Core t) := by rw [← hrpow]; ring
    _ = y₀ ^ (-7 : ℝ) * (-(7 / 2 : ℝ) * rho1Core t * Real.cos t) := by rw [h]
    _ = -(7 / 2 : ℝ) * y₀ ^ (-(7 / 2 : ℝ)) * (y₀ ^ (-(7 / 2 : ℝ)) * rho1Core t) * Real.cos t := by
        rw [← hrpow]; ring

/-- Residual of the auxiliary equation $y''' + 4y' - \varepsilon\cos(t)\,y^{-5/2}$
(`paper4.tex` line 316). -/
noncomputable def pertAuxResidual (ε : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv^[3] y t + 4 * deriv y t - ε * Real.cos t * (y t) ^ (-(5 / 2 : ℝ))

theorem pertAuxResidual_def :
    pertAuxResidual =
      fun ε y t ↦ deriv^[3] y t + 4 * deriv y t - ε * Real.cos t * (y t) ^ (-(5 / 2 : ℝ)) := by
  rfl

@[simp, grind =]
theorem pertAuxResidual_apply (ε : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    pertAuxResidual ε y t =
      deriv^[3] y t + 4 * deriv y t - ε * Real.cos t * (y t) ^ (-(5 / 2 : ℝ)) := by rfl

private lemma rpow_neg_five_halves_eq_mul_neg_seven_halves {y₀ u : ℝ} (hy₀ : 0 < y₀) :
    (y₀ * Real.exp u) ^ (-(5 / 2 : ℝ)) =
      (y₀ * Real.exp u) * (y₀ ^ (-(7 / 2 : ℝ)) * Real.exp (-(7 / 2 : ℝ) * u)) := by
  have hy_pos : 0 < y₀ * Real.exp u := mul_pos hy₀ (Real.exp_pos u)
  calc
    (y₀ * Real.exp u) ^ (-(5 / 2 : ℝ))
      = (y₀ * Real.exp u) ^ ((1 : ℝ) + -(7 / 2 : ℝ)) := by norm_num
    _ = (y₀ * Real.exp u) ^ (1 : ℝ) * (y₀ * Real.exp u) ^ (-(7 / 2 : ℝ)) :=
        Real.rpow_add hy_pos 1 (-(7 / 2 : ℝ))
    _ = (y₀ * Real.exp u) * (y₀ ^ (-(7 / 2 : ℝ)) * (Real.exp u) ^ (-(7 / 2 : ℝ))) := by
        rw [Real.rpow_one, Real.mul_rpow hy₀.le (Real.exp_pos u).le]
    _ = (y₀ * Real.exp u) * (y₀ ^ (-(7 / 2 : ℝ)) * Real.exp (-(7 / 2 : ℝ) * u)) := by
        rw [← Real.exp_mul, mul_comm u]

/-- The exponential perturbative ansatz `Dynamics.yExpPert y₀ ε` satisfies the auxiliary ODE up
to an $O(\varepsilon^3)$ residual as $\varepsilon \to 0$ when $y_0 > 0$. -/
theorem isBigO_pertAuxResidual_yExpPert_cube {y₀ : ℝ} (hy₀ : 0 < y₀) (t : ℝ) :
    (fun ε ↦ pertAuxResidual ε (yExpPert y₀ ε) t) =O[nhds 0] (fun ε ↦ ε ^ 3) := by
  set a := rho1 y₀ t
  set b := rho2 y₀ t
  set d1 := deriv (rho1 y₀) t
  set d2 := deriv^[2] (rho1 y₀) t
  set e1 := deriv (rho2 y₀) t
  set e2 := deriv^[2] (rho2 y₀) t
  set k := y₀ ^ (-(7 / 2 : ℝ)) * Real.cos t
  have hres : ∀ ε : ℝ, pertAuxResidual ε (yExpPert y₀ ε) t =
      yExpPert y₀ ε t * (
        ε ^ 3 * ((d1 + ε * e1) ^ 3 + 3 * (d1 * e2 + e1 * d2) + 3 * ε * e1 * e2) -
        ε * k * (Real.exp (-(7 / 2 : ℝ) * pertExponent y₀ ε t) -
          (1 - (7 / 2 : ℝ) * ε * a))) := by
    intro ε
    rw [pertAuxResidual_apply, deriv3_yExpPert, deriv_yExpPert, yExpPert_def,
      rpow_neg_five_halves_eq_mul_neg_seven_halves hy₀]
    have hode1 := rho1_cumulant_ode y₀ t
    have hode2 := rho2_cumulant_ode hy₀ t
    rw [deriv_pertExponent, deriv2_pertExponent, deriv3_pertExponent]
    dsimp [a, d1, d2, e1, e2, k] at hode1 hode2 ⊢
    linear_combination (y₀ * Real.exp (pertExponent y₀ ε t)) * (ε * hode1 + ε ^ 2 * hode2)
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_quad_scale_le_one (7 / 2 : ℝ) a b (by positivity)
  set C_rem := ((7 / 2 : ℝ) * (|a| + |b|)) ^ 2 + (7 / 2 : ℝ) * |b|
  set C_inner := (|d1| + |e1|) ^ 3 + 3 * (|d1 * e2 + e1 * d2| + |e1 * e2|) + |k| * C_rem
  rw [Asymptotics.isBigO_iff]
  refine ⟨y₀ * Real.exp 1 * C_inner, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {ε} hε ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  obtain ⟨hzu', hε1⟩ := hδ_spec ε hε.le
  set u := pertExponent y₀ ε t
  have hu_eq : u = ε * a + ε ^ 2 * b := rfl
  have hzu : |-(7 / 2 : ℝ) * u| ≤ 1 := by
    rw [hu_eq, abs_mul, abs_neg, abs_of_pos (by positivity)]; exact hzu'
  have hu_abs : |u| ≤ 1 := by
    have h72 : |u| ≤ (7 / 2 : ℝ) * |u| := by linarith [abs_nonneg u]
    have hzu2 : (7 / 2 : ℝ) * |u| ≤ 1 := by
      rwa [abs_mul, abs_neg, abs_of_pos (by positivity)] at hzu
    linarith
  have hy_le : |yExpPert y₀ ε t| ≤ y₀ * Real.exp 1 := by
    rw [yExpPert_def, abs_mul, abs_of_pos hy₀, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self u).trans hu_abs)) hy₀.le
  have hexp_rem : |Real.exp (-(7 / 2 : ℝ) * u) - (1 - (7 / 2 : ℝ) * ε * a)| ≤
      C_rem * |ε| ^ 2 := by
    have hb := Real.abs_exp_sub_one_sub_id_le hzu
    have hrem_eq : Real.exp (-(7 / 2 : ℝ) * u) - (1 - (7 / 2 : ℝ) * ε * a) =
        (Real.exp (-(7 / 2 : ℝ) * u) - 1 - (-(7 / 2 : ℝ) * u)) - (7 / 2 : ℝ) * b * ε ^ 2 := by
      rw [hu_eq]; ring
    have hu_bound : |-(7 / 2 : ℝ) * u| ≤ (7 / 2 : ℝ) * (|a| + |b|) * |ε| := by
      rw [hu_eq, abs_mul, abs_neg, abs_of_pos (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (quad_abs_le (a := a) (b := b) hε1)
        (by positivity : (0 : ℝ) ≤ 7 / 2)]
    have h_term : |(7 / 2 : ℝ) * b * ε ^ 2| = (7 / 2 : ℝ) * |b| * |ε| ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_pow]
    calc
      |Real.exp (-(7 / 2 : ℝ) * u) - (1 - (7 / 2 : ℝ) * ε * a)|
        ≤ |Real.exp (-(7 / 2 : ℝ) * u) - 1 - (-(7 / 2 : ℝ) * u)| +
            |(7 / 2 : ℝ) * b * ε ^ 2| := by rw [hrem_eq]; exact abs_sub_le_abs_add _ _
      _ ≤ (-(7 / 2 : ℝ) * u) ^ 2 + (7 / 2 : ℝ) * |b| * |ε| ^ 2 := by
          rw [h_term]; gcongr
      _ = |-(7 / 2 : ℝ) * u| ^ 2 + (7 / 2 : ℝ) * |b| * |ε| ^ 2 := by
          rw [← sq_abs (-(7 / 2 : ℝ) * u)]
      _ ≤ ((7 / 2 : ℝ) * (|a| + |b|) * |ε|) ^ 2 + (7 / 2 : ℝ) * |b| * |ε| ^ 2 := by gcongr
      _ = C_rem * |ε| ^ 2 := by dsimp [C_rem]; ring
  have hpoly_bound : |(d1 + ε * e1) ^ 3 + 3 * (d1 * e2 + e1 * d2) + 3 * ε * e1 * e2| ≤
      (|d1| + |e1|) ^ 3 + 3 * (|d1 * e2 + e1 * d2| + |e1 * e2|) := by
    have hcube : |(d1 + ε * e1) ^ 3| ≤ (|d1| + |e1|) ^ 3 := by
      rw [abs_pow]
      have hbase : |d1 + ε * e1| ≤ |d1| + |e1| := by
        calc
          |d1 + ε * e1| ≤ |d1| + |ε * e1| := abs_add_le _ _
          _ = |d1| + |ε| * |e1| := by rw [abs_mul]
          _ ≤ |d1| + 1 * |e1| := by gcongr
          _ = |d1| + |e1| := by ring
      exact pow_le_pow_left₀ (abs_nonneg _) hbase 3
    have hlast : |3 * ε * e1 * e2| ≤ 3 * |e1 * e2| := by
      rw [show 3 * ε * e1 * e2 = 3 * ε * (e1 * e2) by ring, abs_mul, abs_mul,
        abs_of_pos (by positivity)]
      calc
        3 * |ε| * |e1 * e2| ≤ 3 * 1 * |e1 * e2| := by gcongr
        _ = 3 * |e1 * e2| := by ring
    have hmid : |3 * (d1 * e2 + e1 * d2)| = 3 * |d1 * e2 + e1 * d2| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    linarith [abs_add_le ((d1 + ε * e1) ^ 3 + 3 * (d1 * e2 + e1 * d2)) (3 * ε * e1 * e2),
      abs_add_le ((d1 + ε * e1) ^ 3) (3 * (d1 * e2 + e1 * d2))]
  have hinner : |ε ^ 3 * ((d1 + ε * e1) ^ 3 + 3 * (d1 * e2 + e1 * d2) + 3 * ε * e1 * e2) -
      ε * k * (Real.exp (-(7 / 2 : ℝ) * u) - (1 - (7 / 2 : ℝ) * ε * a))| ≤ C_inner * |ε| ^ 3 := by
    calc
      |ε ^ 3 * ((d1 + ε * e1) ^ 3 + 3 * (d1 * e2 + e1 * d2) + 3 * ε * e1 * e2) -
          ε * k * (Real.exp (-(7 / 2 : ℝ) * u) - (1 - (7 / 2 : ℝ) * ε * a))|
        ≤ |ε ^ 3 * ((d1 + ε * e1) ^ 3 + 3 * (d1 * e2 + e1 * d2) + 3 * ε * e1 * e2)| +
            |ε * k * (Real.exp (-(7 / 2 : ℝ) * u) - (1 - (7 / 2 : ℝ) * ε * a))| :=
          abs_sub_le_abs_add _ _
      _ = |ε| ^ 3 * |(d1 + ε * e1) ^ 3 + 3 * (d1 * e2 + e1 * d2) + 3 * ε * e1 * e2| +
            |ε| * |k| * |Real.exp (-(7 / 2 : ℝ) * u) - (1 - (7 / 2 : ℝ) * ε * a)| := by
          simp [abs_mul, abs_pow]
      _ ≤ |ε| ^ 3 * ((|d1| + |e1|) ^ 3 + 3 * (|d1 * e2 + e1 * d2| + |e1 * e2|)) +
            |ε| * |k| * (C_rem * |ε| ^ 2) := by gcongr
      _ = C_inner * |ε| ^ 3 := by dsimp [C_inner]; ring
  simp only [Real.norm_eq_abs, abs_pow, hres ε, abs_mul]
  calc
    |yExpPert y₀ ε t| *
        |ε ^ 3 * ((d1 + ε * e1) ^ 3 + 3 * (d1 * e2 + e1 * d2) + 3 * ε * e1 * e2) -
          ε * k * (Real.exp (-(7 / 2 : ℝ) * u) - (1 - (7 / 2 : ℝ) * ε * a))|
      ≤ (y₀ * Real.exp 1) * (C_inner * |ε| ^ 3) := by gcongr
    _ = y₀ * Real.exp 1 * C_inner * |ε| ^ 3 := by ring

private lemma deriv_rho1Core_pi_div_two : deriv rho1Core (Real.pi / 2) = 1 / 3 := by
  rw [deriv_rho1Core]; simp [Real.cos_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring]

private lemma deriv2_rho1Core_pi_div_two : deriv^[2] rho1Core (Real.pi / 2) = -1 / 3 := by
  rw [deriv2_rho1Core]; simp [Real.sin_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring]
  norm_num

private lemma deriv3_rho1Core_pi_div_two : deriv^[3] rho1Core (Real.pi / 2) = -4 / 3 := by
  rw [deriv3_rho1Core]; simp [Real.cos_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring]
  norm_num

private lemma deriv_rho2Core_pi_div_two :
    deriv rho2Core (Real.pi / 2) = -5 * Real.pi / 96 := by
  rw [deriv_rho2Core]
  simp [Real.sin_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring,
    show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
    show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_add]
  ring

private lemma deriv2_rho2Core_pi_div_two : deriv^[2] rho2Core (Real.pi / 2) = -1 / 18 := by
  rw [deriv2_rho2Core]
  simp [Real.cos_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring,
    show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
    show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.cos_add]
  norm_num

private lemma deriv3_rho2Core_pi_div_two :
    deriv^[3] rho2Core (Real.pi / 2) = 1 / 3 + 5 * Real.pi / 24 := by
  rw [deriv3_rho2Core]
  simp [Real.sin_pi_div_two, show 2 * (Real.pi / 2) = Real.pi by ring,
    show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring,
    show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_add]
  ring

/-- Discrepancy counterexample: the verbatim $y_0^{-7/2}$ prefactor (`Dynamics.rho2Paper`) in
`arXiv:2601.10736v1` line 304 violates the $O(\varepsilon^3)$ auxiliary-equation residual bound at
$y_0 = 4$ and $t = \pi / 2$. -/
theorem not_isBigO_pertAuxResidual_yExpPertPaper_at_four :
    ¬ ((fun ε ↦ pertAuxResidual ε (yExpPertPaper 4 ε) (Real.pi / 2)) =O[nhds 0]
      (fun ε ↦ ε ^ 3)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hδ_spec⟩ := hC
  have h4_rpow : (4 : ℝ) ^ (-(7 / 2 : ℝ)) = 1 / 128 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hres_formula : ∀ ε : ℝ,
      pertAuxResidual ε (yExpPertPaper 4 ε) (Real.pi / 2) =
        yExpPertPaper 4 ε (Real.pi / 2) *
          (ε ^ 2 * (127 / 49152 : ℝ) +
            ε ^ 3 * (-1 / 294912 + 5 * Real.pi / 1572864 +
              (1 / 384 - ε * (5 * Real.pi / 12288)) ^ 3) +
            ε ^ 4 * (5 * Real.pi / 9437184)) := by
    intro ε
    rw [pertAuxResidual_apply, Real.cos_pi_div_two, mul_zero, zero_mul, sub_zero,
      deriv3_yExpPertPaper, deriv_yExpPertPaper, deriv3_pertExponentPaper,
      deriv2_pertExponentPaper, deriv_pertExponentPaper, deriv_rho1, deriv2_rho1, deriv3_rho1,
      deriv_rho2Paper, deriv2_rho2Paper, deriv3_rho2Paper, h4_rpow, deriv_rho1Core_pi_div_two,
      deriv2_rho1Core_pi_div_two, deriv3_rho1Core_pi_div_two, deriv_rho2Core_pi_div_two,
      deriv2_rho2Core_pi_div_two, deriv3_rho2Core_pi_div_two]
    ring
  have hy_pos : ∀ ε : ℝ, 0 < yExpPertPaper 4 ε (Real.pi / 2) := fun ε ↦
    yExpPertPaper_pos (by norm_num) ε (Real.pi / 2)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := exists_quad_scale_le_one 1
    (rho1 4 (Real.pi / 2)) (rho2Paper 4 (Real.pi / 2)) zero_lt_one
  set M := |C| * Real.exp 1 + 1
  set ε := min (δ / 2) (min δ₁ (min (1 / 2000 : ℝ) ((127 / 98304 : ℝ) / M)))
  have hM : 0 < M := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_ball : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε_δ₁ : |ε| ≤ δ₁ := by
    rw [abs_of_pos hε_pos]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε_small : ε ≤ 1 / 2000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_M : ε ≤ (127 / 98304 : ℝ) / M :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCε := hδ_spec hε_ball
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hres_formula ε, abs_mul, abs_pow,
    abs_of_pos (hy_pos ε), abs_of_pos hε_pos] at hCε
  have hu_le : |pertExponentPaper 4 ε (Real.pi / 2)| ≤ 1 := by
    simpa [pertExponentPaper_def] using (hδ₁_spec ε hε_δ₁).1
  have hy_lower : 4 * Real.exp (-1) ≤ yExpPertPaper 4 ε (Real.pi / 2) := by
    rw [yExpPertPaper_def]; gcongr; linarith [(abs_le.mp hu_le).1]
  have hpi4 := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have hterm_pos : 0 ≤ 1 / 384 - ε * (5 * Real.pi / 12288) := by nlinarith
  have hterm_le : 1 / 384 - ε * (5 * Real.pi / 12288) ≤ 1 := by nlinarith
  have hcube_le : (1 / 384 - ε * (5 * Real.pi / 12288)) ^ 3 ≤ 1 :=
    pow_le_one₀ hterm_pos hterm_le
  have hc3_lower : -(1 : ℝ) ≤ -1 / 294912 + 5 * Real.pi / 1572864 +
      (1 / 384 - ε * (5 * Real.pi / 12288)) ^ 3 := by
    have : 0 ≤ (1 / 384 - ε * (5 * Real.pi / 12288)) ^ 3 := pow_nonneg hterm_pos 3
    linarith
  have hpoly_lower : ε ^ 2 * (127 / 98304 : ℝ) ≤
      ε ^ 2 * (127 / 49152 : ℝ) +
        ε ^ 3 * (-1 / 294912 + 5 * Real.pi / 1572864 +
          (1 / 384 - ε * (5 * Real.pi / 12288)) ^ 3) +
        ε ^ 4 * (5 * Real.pi / 9437184) := by
    have h_e3 : -ε ^ 3 ≤ ε ^ 3 * (-1 / 294912 + 5 * Real.pi / 1572864 +
        (1 / 384 - ε * (5 * Real.pi / 12288)) ^ 3) := by
      have := mul_le_mul_of_nonneg_left hc3_lower (pow_nonneg hε_pos.le 3); linarith
    have h_e4 : 0 ≤ ε ^ 4 * (5 * Real.pi / 9437184) := by positivity
    have h_e2 : ε ^ 2 * (127 / 98304 : ℝ) ≤ ε ^ 2 * (127 / 49152 : ℝ) - ε ^ 3 := by nlinarith
    linarith
  have hpoly_pos : 0 < ε ^ 2 * (127 / 49152 : ℝ) +
      ε ^ 3 * (-1 / 294912 + 5 * Real.pi / 1572864 +
        (1 / 384 - ε * (5 * Real.pi / 12288)) ^ 3) +
      ε ^ 4 * (5 * Real.pi / 9437184) := by
    have : 0 < ε ^ 2 * (127 / 98304 : ℝ) := by positivity
    linarith
  rw [abs_of_pos hpoly_pos] at hCε
  have hC_nonneg : 0 ≤ C := by
    by_contra hCneg
    push Not at hCneg
    have hneg : C * ε ^ 3 < 0 := mul_neg_of_neg_of_pos hCneg (pow_pos hε_pos 3)
    linarith [mul_pos (hy_pos ε) hpoly_pos]
  have hdiv : (127 / 98304 : ℝ) ≤ C * ε / (4 * Real.exp (-1)) := by
    have h1 : yExpPertPaper 4 ε (Real.pi / 2) * (ε ^ 2 * (127 / 98304 : ℝ)) ≤ C * ε ^ 3 := by
      have := mul_le_mul_of_nonneg_left hpoly_lower (hy_pos ε).le
      linarith
    have h2 : 4 * Real.exp (-1) * (127 / 98304 : ℝ) * ε ^ 2 ≤ C * ε ^ 3 := by nlinarith
    have h3 : 4 * Real.exp (-1) * (127 / 98304 : ℝ) ≤ C * ε := by nlinarith [pow_pos hε_pos 2]
    rw [le_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos (-1)))]
    linarith
  have hexp_inv : (Real.exp (-1))⁻¹ = Real.exp 1 := by rw [Real.exp_neg, inv_inv]
  have hcontra : C * ε / (4 * Real.exp (-1)) < 127 / 98304 := by
    rw [div_eq_mul_inv, mul_inv, hexp_inv]
    have h_exp : 0 < Real.exp 1 := Real.exp_pos 1
    have h4 : C * ε * ((4 : ℝ)⁻¹ * Real.exp 1) ≤ |C| * Real.exp 1 * ε := by
      calc
        C * ε * ((4 : ℝ)⁻¹ * Real.exp 1) ≤ C * ε * (1 * Real.exp 1) := by
          gcongr; norm_num
        _ = C * Real.exp 1 * ε := by ring
        _ ≤ |C| * Real.exp 1 * ε := by gcongr; exact le_abs_self C
    have h5 : |C| * Real.exp 1 * ε < M * ε := by
      have : |C| * Real.exp 1 < M := by dsimp [M]; linarith
      exact mul_lt_mul_of_pos_right this hε_pos
    have h6 : M * ε ≤ 127 / 98304 := by
      have := (le_div_iff₀ hM).mp hε_M
      linarith
    linarith
  linarith

/-- Non-exactness benchmark (`paper4.tex` lines 314–316, 327): at the standard parameter set
$y_0 = 1$, $\varepsilon = 0.08$, and $t = \pi / 2$, `Dynamics.yExpPert` does not solve the
auxiliary ODE exactly. -/
theorem pertAuxResidual_benchmark_ne_zero :
    pertAuxResidual (8 / 100) (yExpPert 1 (8 / 100)) (Real.pi / 2) ≠ 0 := by
  rw [pertAuxResidual_apply, Real.cos_pi_div_two, mul_zero, zero_mul, sub_zero,
    deriv3_yExpPert, deriv_yExpPert, deriv3_pertExponent, deriv2_pertExponent,
    deriv_pertExponent, deriv_rho1, deriv2_rho1, deriv3_rho1, deriv_rho2, deriv2_rho2,
    deriv3_rho2]
  simp only [Real.one_rpow, one_mul, deriv_rho1Core_pi_div_two, deriv2_rho1Core_pi_div_two,
    deriv3_rho1Core_pi_div_two, deriv_rho2Core_pi_div_two, deriv2_rho2Core_pi_div_two,
    deriv3_rho2Core_pi_div_two]
  have hy_pos : 0 < yExpPert 1 (8 / 100) (Real.pi / 2) :=
    yExpPert_pos zero_lt_one (8 / 100) (Real.pi / 2)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hu1 : 0 < (8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96) := by nlinarith
  have hu1_cube : 0 < ((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96)) ^ 3 :=
    pow_pos hu1 3
  have h_inner :
      0 < ((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96)) ^ 3 +
        3 * ((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96)) *
          ((8 / 100 : ℝ) * (-1 / 3) + (8 / 100) ^ 2 * (-1 / 18)) +
        ((8 / 100 : ℝ) * (-4 / 3) + (8 / 100) ^ 2 * (1 / 3 + 5 * Real.pi / 24)) +
        4 * ((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96)) := by
    have hrem : 0 < (8 / 100 : ℝ) ^ 3 * (5 * Real.pi / 96 - 1 / 18) +
        (8 / 100 : ℝ) ^ 4 * (5 * Real.pi / 576) := by nlinarith
    linarith
  have h_eq :
      yExpPert 1 (8 / 100) (Real.pi / 2) *
          (((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96)) ^ 3 +
            3 * ((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96)) *
              ((8 / 100 : ℝ) * (-1 / 3) + (8 / 100) ^ 2 * (-1 / 18)) +
            ((8 / 100 : ℝ) * (-4 / 3) + (8 / 100) ^ 2 * (1 / 3 + 5 * Real.pi / 24))) +
        4 * (yExpPert 1 (8 / 100) (Real.pi / 2) *
          ((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96))) =
      yExpPert 1 (8 / 100) (Real.pi / 2) *
        (((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96)) ^ 3 +
          3 * ((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96)) *
            ((8 / 100 : ℝ) * (-1 / 3) + (8 / 100) ^ 2 * (-1 / 18)) +
          ((8 / 100 : ℝ) * (-4 / 3) + (8 / 100) ^ 2 * (1 / 3 + 5 * Real.pi / 24)) +
          4 * ((8 / 100 : ℝ) * (1 / 3) + (8 / 100) ^ 2 * (-5 * Real.pi / 96))) := by ring
  rw [h_eq]
  exact ne_of_gt (mul_pos hy_pos h_inner)

/-! ### 4. Invariant and Cubic Discriminant Coefficient Definitions -/

/-- Coefficient $A_1(t) = \frac{\varepsilon}{2}\sin t$ (Eq. (12), `paper4.tex` line 384). -/
noncomputable def invariantCoeffA1 (ε t : ℝ) : ℝ := (ε / 2) * Real.sin t
theorem invariantCoeffA1_def : invariantCoeffA1 = fun ε t ↦ (ε / 2) * Real.sin t := by rfl
@[simp, grind =] theorem invariantCoeffA1_apply (ε t : ℝ) :
    invariantCoeffA1 ε t = (ε / 2) * Real.sin t := by rfl

/-- Coefficient $A_2(t) = \frac{\varepsilon}{2}\cos t$ (Eq. (13), `paper4.tex` line 387). -/
noncomputable def invariantCoeffA2 (ε t : ℝ) : ℝ := (ε / 2) * Real.cos t
theorem invariantCoeffA2_def : invariantCoeffA2 = fun ε t ↦ (ε / 2) * Real.cos t := by rfl
@[simp, grind =] theorem invariantCoeffA2_apply (ε t : ℝ) :
    invariantCoeffA2 ε t = (ε / 2) * Real.cos t := by rfl

/-- Coefficient $A_3(t) = y(t) + \frac{1}{2}y''(t)$ (Eq. (14), `paper4.tex` line 390). -/
noncomputable def invariantCoeffA3 (y : ℝ → ℝ) (t : ℝ) : ℝ := y t + (1 / 2 : ℝ) * deriv^[2] y t
theorem invariantCoeffA3_def : invariantCoeffA3 = fun y t ↦ y t + (1 / 2 : ℝ) * deriv^[2] y t := by
  rfl
@[simp, grind =] theorem invariantCoeffA3_apply (y : ℝ → ℝ) (t : ℝ) :
    invariantCoeffA3 y t = y t + (1 / 2 : ℝ) * deriv^[2] y t := by rfl

/-- Coefficient $A_4(t) = -y'(t)$ (Eq. (15), `paper4.tex` line 393). -/
noncomputable def invariantCoeffA4 (y : ℝ → ℝ) (t : ℝ) : ℝ := -deriv y t
theorem invariantCoeffA4_def : invariantCoeffA4 = fun y t ↦ -deriv y t := by rfl
@[simp, grind =] theorem invariantCoeffA4_apply (y : ℝ → ℝ) (t : ℝ) :
    invariantCoeffA4 y t = -deriv y t := by rfl

/-- Coefficient $A_5(t) = y(t)$ (Eq. (16), `paper4.tex` line 396). -/
noncomputable def invariantCoeffA5 (y : ℝ → ℝ) (t : ℝ) : ℝ := y t
theorem invariantCoeffA5_def : invariantCoeffA5 = fun y t ↦ y t := by rfl
@[simp, grind =] theorem invariantCoeffA5_apply (y : ℝ → ℝ) (t : ℝ) :
    invariantCoeffA5 y t = y t := by rfl

/-- Coefficient $A_6(t) = \frac{2}{3} y(t) y(t)^{-5/2}$ (Eq. (17), `paper4.tex` line 399,
with $g(t) = y(t)^{-5/2}$). -/
noncomputable def invariantCoeffA6 (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * y t * (y t) ^ (-(5 / 2 : ℝ))
theorem invariantCoeffA6_def :
    invariantCoeffA6 = fun y t ↦ (2 / 3 : ℝ) * y t * (y t) ^ (-(5 / 2 : ℝ)) := by rfl
@[simp, grind =] theorem invariantCoeffA6_apply (y : ℝ → ℝ) (t : ℝ) :
    invariantCoeffA6 y t = (2 / 3 : ℝ) * y t * (y t) ^ (-(5 / 2 : ℝ)) := by rfl

/-- Simplifies `Dynamics.invariantCoeffA6 y t` to $\frac{2}{3} y(t)^{-3/2}$ when $y(t) > 0$. -/
theorem invariantCoeffA6_eq_rpow {y : ℝ → ℝ} {t : ℝ} (hy : 0 < y t) :
    invariantCoeffA6 y t = (2 / 3 : ℝ) * (y t) ^ (-(3 / 2 : ℝ)) := by
  rw [invariantCoeffA6_apply, mul_assoc]
  nth_rw 1 [← Real.rpow_one (y t)]
  rw [← Real.rpow_add hy]
  congr 2; norm_num

/-- Homogeneous part of the approximate invariant in Eq. (11)
(`paper4.tex` lines 372–379). -/
noncomputable def approxInvariantHom (ε : ℝ) (y : ℝ → ℝ) (z p t : ℝ) : ℝ :=
  invariantCoeffA1 ε t * z + invariantCoeffA2 ε t * p +
    invariantCoeffA3 y t * z ^ 2 + invariantCoeffA4 y t * z * p +
    invariantCoeffA5 y t * p ^ 2 + invariantCoeffA6 y t * z ^ 3
theorem approxInvariantHom_def :
    approxInvariantHom = fun ε y z p t ↦
      invariantCoeffA1 ε t * z + invariantCoeffA2 ε t * p +
        invariantCoeffA3 y t * z ^ 2 + invariantCoeffA4 y t * z * p +
        invariantCoeffA5 y t * p ^ 2 + invariantCoeffA6 y t * z ^ 3 := by rfl
@[simp, grind =] theorem approxInvariantHom_apply (ε : ℝ) (y : ℝ → ℝ) (z p t : ℝ) :
    approxInvariantHom ε y z p t =
      invariantCoeffA1 ε t * z + invariantCoeffA2 ε t * p +
        invariantCoeffA3 y t * z ^ 2 + invariantCoeffA4 y t * z * p +
        invariantCoeffA5 y t * p ^ 2 + invariantCoeffA6 y t * z ^ 3 := by rfl

/-- Initial invariant level $K = I(z_0, 0, 0)$ (`paper4.tex` lines 379, 402). -/
noncomputable def initialLevelK (ε : ℝ) (y : ℝ → ℝ) (z₀ : ℝ) : ℝ :=
  approxInvariantHom ε y z₀ 0 0
theorem initialLevelK_def :
    initialLevelK = fun ε y z₀ ↦ approxInvariantHom ε y z₀ 0 0 := by rfl
@[simp, grind =] theorem initialLevelK_apply (ε : ℝ) (y : ℝ → ℝ) (z₀ : ℝ) :
    initialLevelK ε y z₀ = approxInvariantHom ε y z₀ 0 0 := by rfl

theorem initialLevelK_yExpPert {y₀ : ℝ} (hy₀ : 0 < y₀) (ε z₀ : ℝ) :
    initialLevelK ε (yExpPert y₀ ε) z₀ =
      (2 / 3 : ℝ) * y₀ ^ (-(3 / 2 : ℝ)) * z₀ ^ 3 + y₀ * z₀ ^ 2 := by
  rw [initialLevelK_apply, approxInvariantHom_apply, invariantCoeffA1_apply, invariantCoeffA2_apply,
    invariantCoeffA3_apply, invariantCoeffA4_apply, invariantCoeffA5_apply,
    invariantCoeffA6_eq_rpow (by simpa using hy₀)]
  simp [yExpPert_zero, deriv2_yExpPert_zero]
  ring

/-- Positivity of the initial invariant level $K = I(z_0, 0, 0)$ along `Dynamics.yExpPert` when
$y_0 > 0$ and $z_0 > 0$. -/
theorem initialLevelK_yExpPert_pos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) (hz₀ : 0 < z₀) (ε : ℝ) :
    0 < initialLevelK ε (yExpPert y₀ ε) z₀ := by
  rw [initialLevelK_yExpPert hy₀]; positivity

/-- Full approximate invariant relation $I(z, p, t) - I(z_0, 0, 0)$ (Eq. (11),
`paper4.tex` line 379). -/
noncomputable def approxInvariantRel (ε : ℝ) (y : ℝ → ℝ) (z₀ z p t : ℝ) : ℝ :=
  approxInvariantHom ε y z p t - initialLevelK ε y z₀
theorem approxInvariantRel_def :
    approxInvariantRel = fun ε y z₀ z p t ↦
      approxInvariantHom ε y z p t - initialLevelK ε y z₀ := by rfl
@[simp, grind =] theorem approxInvariantRel_apply (ε : ℝ) (y : ℝ → ℝ) (z₀ z p t : ℝ) :
    approxInvariantRel ε y z₀ z p t = approxInvariantHom ε y z p t - initialLevelK ε y z₀ := by rfl

/-- Quadratic discriminant $\mathrm{Disc}(z, t)$ of the momentum equation
(`paper4.tex` lines 404, 408, 448–452). -/
noncomputable def momentumDisc (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) : ℝ :=
  (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) ^ 2 -
    4 * invariantCoeffA5 y t *
      (invariantCoeffA6 y t * z ^ 3 + invariantCoeffA3 y t * z ^ 2 +
        invariantCoeffA1 ε t * z - K)
theorem momentumDisc_def :
    momentumDisc = fun ε y K z t ↦
      (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) ^ 2 -
        4 * invariantCoeffA5 y t *
          (invariantCoeffA6 y t * z ^ 3 + invariantCoeffA3 y t * z ^ 2 +
            invariantCoeffA1 ε t * z - K) := by rfl
@[simp, grind =] theorem momentumDisc_apply (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    momentumDisc ε y K z t =
      (invariantCoeffA2 ε t + invariantCoeffA4 y t * z) ^ 2 -
        4 * invariantCoeffA5 y t *
          (invariantCoeffA6 y t * z ^ 3 + invariantCoeffA3 y t * z ^ 2 +
            invariantCoeffA1 ε t * z - K) := by rfl

/-- Quadratic completion identity relating `Dynamics.approxInvariantHom` and
`Dynamics.momentumDisc` (`paper4.tex` lines 404–408). -/
theorem four_mul_invariantCoeffA5_mul_approxInvariantHom_sub (ε : ℝ) (y : ℝ → ℝ) (K z p t : ℝ) :
    4 * invariantCoeffA5 y t * (approxInvariantHom ε y z p t - K) =
      (2 * invariantCoeffA5 y t * p + (invariantCoeffA2 ε t + invariantCoeffA4 y t * z)) ^ 2 -
        momentumDisc ε y K z t := by
  simp only [approxInvariantHom_apply, momentumDisc_apply]
  ring

/-- Positive momentum branch $p_+(z, t)$ from Eq. (19) (`paper4.tex` line 408). -/
noncomputable def momentumBranchPos (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) : ℝ :=
  (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) +
      Real.sqrt (momentumDisc ε y K z t)) / (2 * invariantCoeffA5 y t)
theorem momentumBranchPos_def :
    momentumBranchPos = fun ε y K z t ↦
      (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) +
          Real.sqrt (momentumDisc ε y K z t)) / (2 * invariantCoeffA5 y t) := by rfl
@[simp, grind =] theorem momentumBranchPos_apply (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    momentumBranchPos ε y K z t =
      (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) +
          Real.sqrt (momentumDisc ε y K z t)) / (2 * invariantCoeffA5 y t) := by rfl

/-- Negative momentum branch $p_-(z, t)$ from Eq. (19) (`paper4.tex` line 408). -/
noncomputable def momentumBranchNeg (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) : ℝ :=
  (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) -
      Real.sqrt (momentumDisc ε y K z t)) / (2 * invariantCoeffA5 y t)
theorem momentumBranchNeg_def :
    momentumBranchNeg = fun ε y K z t ↦
      (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) -
          Real.sqrt (momentumDisc ε y K z t)) / (2 * invariantCoeffA5 y t) := by rfl
@[simp, grind =] theorem momentumBranchNeg_apply (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    momentumBranchNeg ε y K z t =
      (-(invariantCoeffA2 ε t + invariantCoeffA4 y t * z) -
          Real.sqrt (momentumDisc ε y K z t)) / (2 * invariantCoeffA5 y t) := by rfl

/-- Cubic polynomial in $z$ representing $z \mapsto \mathrm{Disc}(z, t)$ at fixed time $t$
(`paper4.tex` lines 457–459). -/
noncomputable def momentumDiscCubic (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : Cubic ℝ where
  a := -4 * invariantCoeffA5 y t * invariantCoeffA6 y t
  b := (invariantCoeffA4 y t) ^ 2 - 4 * invariantCoeffA5 y t * invariantCoeffA3 y t
  c :=
    2 * invariantCoeffA2 ε t * invariantCoeffA4 y t -
      4 * invariantCoeffA5 y t * invariantCoeffA1 ε t
  d := (invariantCoeffA2 ε t) ^ 2 + 4 * invariantCoeffA5 y t * K

theorem momentumDiscCubic_def (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    momentumDiscCubic ε y K t =
      { a := -4 * invariantCoeffA5 y t * invariantCoeffA6 y t
        b := (invariantCoeffA4 y t) ^ 2 - 4 * invariantCoeffA5 y t * invariantCoeffA3 y t
        c := 2 * invariantCoeffA2 ε t * invariantCoeffA4 y t -
          4 * invariantCoeffA5 y t * invariantCoeffA1 ε t
        d := (invariantCoeffA2 ε t) ^ 2 + 4 * invariantCoeffA5 y t * K } := by rfl

@[simp, grind =] theorem momentumDiscCubic_a (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    (momentumDiscCubic ε y K t).a = -4 * invariantCoeffA5 y t * invariantCoeffA6 y t := by rfl
@[simp, grind =] theorem momentumDiscCubic_b (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    (momentumDiscCubic ε y K t).b =
      (invariantCoeffA4 y t) ^ 2 - 4 * invariantCoeffA5 y t * invariantCoeffA3 y t := by rfl
@[simp, grind =] theorem momentumDiscCubic_c (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    (momentumDiscCubic ε y K t).c =
      2 * invariantCoeffA2 ε t * invariantCoeffA4 y t -
        4 * invariantCoeffA5 y t * invariantCoeffA1 ε t := by rfl
@[simp, grind =] theorem momentumDiscCubic_d (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    (momentumDiscCubic ε y K t).d = (invariantCoeffA2 ε t) ^ 2 + 4 * invariantCoeffA5 y t * K := by
  rfl

/-- Leading cubic coefficient $a(t) = -\frac{8}{3} y(t)^{-1/2}$ when $y(t) > 0$. -/
theorem momentumDiscCubic_a_eq_rpow {ε : ℝ} {y : ℝ → ℝ} {K t : ℝ} (hy : 0 < y t) :
    (momentumDiscCubic ε y K t).a = -(8 / 3 : ℝ) * (y t) ^ (-(1 / 2 : ℝ)) := by
  rw [momentumDiscCubic_a, invariantCoeffA5_apply, invariantCoeffA6_eq_rpow hy]
  calc
    -4 * y t * ((2 / 3 : ℝ) * (y t) ^ (-(3 / 2 : ℝ)))
      = -(8 / 3 : ℝ) * ((y t) ^ (1 : ℝ) * (y t) ^ (-(3 / 2 : ℝ))) := by
        rw [Real.rpow_one]; ring
    _ = -(8 / 3 : ℝ) * (y t) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hy]; congr 2; norm_num

/-- Strict negativity of the leading cubic coefficient $a(t)$ whenever $y(t) > 0$. -/
theorem momentumDiscCubic_a_neg {ε : ℝ} {y : ℝ → ℝ} {K t : ℝ} (hy : 0 < y t) :
    (momentumDiscCubic ε y K t).a < 0 := by
  rw [momentumDiscCubic_a_eq_rpow hy]
  exact mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hy _)

@[simp]
theorem eval_toPoly_momentumDiscCubic (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    (momentumDiscCubic ε y K t).toPoly.eval z = momentumDisc ε y K z t := by
  simp only [Cubic.toPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, momentumDiscCubic_a, momentumDiscCubic_b,
    momentumDiscCubic_c, momentumDiscCubic_d, momentumDisc_apply]
  ring

/-- Derivative of `z ↦ momentumDisc ε y K z t` agrees with the polynomial derivative of
`(momentumDiscCubic ε y K t).toPoly`. -/
theorem deriv_momentumDisc_eq_eval_derivative (ε : ℝ) (y : ℝ → ℝ) (K z t : ℝ) :
    deriv (fun z' ↦ momentumDisc ε y K z' t) z =
      (momentumDiscCubic ε y K t).toPoly.derivative.eval z := by
  simp_rw [← eval_toPoly_momentumDiscCubic]
  exact (momentumDiscCubic ε y K t).toPoly.deriv

/-- Leading cubic coefficient for an exponential profile $y(s) = y_0 \exp(u(s))$ with
$y_0 > 0$. -/
theorem momentumDiscCubic_a_of_exp {ε : ℝ} {y u : ℝ → ℝ} {y₀ : ℝ}
    (hy : y = fun s ↦ y₀ * Real.exp (u s)) (hy₀ : 0 < y₀) (K t : ℝ) :
    (momentumDiscCubic ε y K t).a =
      -(8 / 3 : ℝ) * y₀ ^ (-(1 / 2 : ℝ)) * Real.exp (-u t / 2) := by
  have hyt : 0 < y t := by rw [hy]; exact mul_pos hy₀ (Real.exp_pos _)
  rw [momentumDiscCubic_a_eq_rpow hyt, hy]
  dsimp only
  rw [Real.mul_rpow hy₀.le (Real.exp_pos _).le, ← Real.exp_mul]
  rw [show u t * -(1 / 2 : ℝ) = -u t / 2 by ring]
  ring

/-- Quadratic coefficient $b(t)$ for an exponential profile $y(s) = y_0 \exp(u(s))$ with
$u \in C^2$. -/
theorem momentumDiscCubic_b_of_exp {ε : ℝ} {y u : ℝ → ℝ} {y₀ : ℝ}
    (hy : y = fun s ↦ y₀ * Real.exp (u s)) (hu : ContDiff ℝ 2 u) (K t : ℝ) :
    (momentumDiscCubic ε y K t).b =
      -(y t) ^ 2 * ((deriv u t) ^ 2 + 2 * deriv^[2] u t + 4) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
  rw [momentumDiscCubic_b, invariantCoeffA4_apply, invariantCoeffA5_apply, invariantCoeffA3_apply,
    hy]
  dsimp only
  rw [deriv_mul_exp (hu1 t), deriv2_mul_exp hu t]
  ring

/-- Linear coefficient $c(t)$ for an exponential profile $y(s) = y_0 \exp(u(s))$ with
$u \in C^2$. -/
theorem momentumDiscCubic_c_of_exp {ε : ℝ} {y u : ℝ → ℝ} {y₀ : ℝ}
    (hy : y = fun s ↦ y₀ * Real.exp (u s)) (hu : ContDiff ℝ 2 u) (K t : ℝ) :
    (momentumDiscCubic ε y K t).c =
      -ε * y t * (deriv u t * Real.cos t + 2 * Real.sin t) := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
  rw [momentumDiscCubic_c, invariantCoeffA2_apply, invariantCoeffA4_apply,
    invariantCoeffA5_apply, invariantCoeffA1_apply, hy]
  dsimp only
  rw [deriv_mul_exp (hu1 t)]
  ring

/-- Constant coefficient $d(t)$ of `Dynamics.momentumDiscCubic`. -/
theorem momentumDiscCubic_d_eq (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    (momentumDiscCubic ε y K t).d = (ε ^ 2 / 4) * (Real.cos t) ^ 2 + 4 * K * y t := by
  rw [momentumDiscCubic_d, invariantCoeffA2_apply, invariantCoeffA5_apply]; ring

/-- Scalar cubic discriminant $\Delta_z[\mathrm{Disc}(z, t)]$ (`paper4.tex` lines 491–500). -/
noncomputable def bridgeDiscriminant (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) : ℝ :=
  (momentumDiscCubic ε y K t).discr
theorem bridgeDiscriminant_def :
    bridgeDiscriminant = fun ε y K t ↦ (momentumDiscCubic ε y K t).discr := by rfl
@[simp, grind =] theorem bridgeDiscriminant_apply (ε : ℝ) (y : ℝ → ℝ) (K t : ℝ) :
    bridgeDiscriminant ε y K t = (momentumDiscCubic ε y K t).discr := by rfl

end Papers.arxiv_2601_10736.Dynamics

end
