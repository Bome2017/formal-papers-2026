module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.ErrorDynamics

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Infinite-Dimensional Backstepping Transformation and Target PDE-ODE System

Formalization of Section 3.1 (`\eqref{eq:30}`–`\eqref{eq:54}`) of Muchave, Coutinho, Oliveira,
and Krstić (`arXiv:2601.02607v1`), *Extremum Seeking Control for Wave-PDE Actuation with
Distributed Effects*:
- Admissible backstepping gain parameters `(D, c₀, KBar)` (`\eqref{eq:33}`,
  `\eqref{eq:lambda_condition}`), automatic admissibility for `0 < c₀ < 1`, and logarithmic
  non-singularity characterization for `c₀ > 1`.
- Exponential backstepping kernel `\gamma(x)` (`\eqref{eq:54}`), its first and second spatial
  derivatives (`\eqref{eq:51}`), and boundary conditions at `x = 0` (`\eqref{eq:5}`) and
  `x = D` (`\eqref{eq:53}`).
- Forward backstepping transformation `(Z, w)` (`\eqref{eq:31}`, `\eqref{eq:36}`) mapping the
  closed-loop distributed error system (`\eqref{eq:20}`–`\eqref{eq:23}`, `\eqref{eq:30}`) to the
  exponentially stable ODE + boundary-damped wave PDE target system (`\eqref{eq:37}`–
  `\eqref{eq:40}`).
- Exact algebraic and integral inversion identities expressing `\partial_t u`, `\partial_x u`,
  `u`, and `\vartheta` in terms of `w` and `Z`.

## Main declarations

- `Papers.arxiv_2601_02607.backsteppingR`,
  `Papers.arxiv_2601_02607.IsAdmissibleBacksteppingParams`,
  `Papers.arxiv_2601_02607.isAdmissibleBacksteppingParams_of_lt_one`,
  `Papers.arxiv_2601_02607.isAdmissibleBacksteppingParams_iff_ne_log`:
  backstepping reflection ratio `r = (1 + c₀)/(1 - c₀)` and parameter admissibility.
- `Papers.arxiv_2601_02607.backsteppingGamma`,
  `Papers.arxiv_2601_02607.deriv_deriv_backsteppingGamma`,
  `Papers.arxiv_2601_02607.deriv_backsteppingGamma_zero`,
  `Papers.arxiv_2601_02607.backsteppingGamma_self`:
  kernel `\gamma(x)` and its boundary value problem (`\eqref{eq:51}`–`\eqref{eq:54}`).
- `Papers.arxiv_2601_02607.backsteppingW`,
  `Papers.arxiv_2601_02607.hasDerivAt_backsteppingZ`,
  `Papers.arxiv_2601_02607.backsteppingW_wave_eq`,
  `Papers.arxiv_2601_02607.backsteppingW_robin_zero`,
  `Papers.arxiv_2601_02607.backsteppingW_dirichlet_D`:
  infinite-dimensional backstepping transformation and target PDE-ODE system
  (`\eqref{eq:36}`–`\eqref{eq:50}`).
- `Papers.arxiv_2601_02607.deriv_u_t_eq_of_backsteppingW`,
  `Papers.arxiv_2601_02607.deriv_u_x_eq_of_backsteppingW`,
  `Papers.arxiv_2601_02607.u_eq_of_backsteppingW`,
  `Papers.arxiv_2601_02607.vartheta_eq_of_backsteppingZ`:
  algebraic and integral inverse transformation formulas.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  - `\eqref{eq:33}`, `\eqref{eq:lambda_condition}` → `IsAdmissibleBacksteppingParams`,
    `isAdmissibleBacksteppingParams_of_lt_one`, `isAdmissibleBacksteppingParams_iff_ne_log`
  - `\eqref{eq:51}`–`\eqref{eq:54}` → `backsteppingR`, `backsteppingGamma`,
    `hasDerivAt_backsteppingGamma`, `deriv_backsteppingGamma`,
    `hasDerivAt_deriv_backsteppingGamma`, `deriv_deriv_backsteppingGamma`,
    `deriv_backsteppingGamma_zero`, `backsteppingGamma_self`
  - `\eqref{eq:36}`–`\eqref{eq:50}`, `\eqref{eq:w_diff_t}`, `\eqref{eq:w_diff_x}` →
    `backsteppingW`, `hasDerivAt_backsteppingZ`, `hasDerivAt_backsteppingW_t`,
    `deriv_backsteppingW_t`, `hasDerivAt_backsteppingW_x`, `deriv_backsteppingW_x`,
    `backsteppingW_wave_eq`, `backsteppingW_robin_zero`, `backsteppingW_dirichlet_D`
  - Section 3.1 algebraic/integral inversion → `deriv_u_t_eq_of_backsteppingW`,
    `deriv_u_x_eq_of_backsteppingW`, `u_eq_of_backsteppingW`, `vartheta_eq_of_backsteppingZ`.

## Formalization Notes

- In `\eqref{eq:41}`, the paper prints `-g(0)\partial_x u(x,t)` instead of `-g(0)\partial_x u(0,t)`
  for the left endpoint evaluation in integration by parts; both vanish identically by the
  Neumann boundary condition `\partial_x u(0,t) = 0` (`\eqref{eq:22}`).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

/-! ### Backstepping Parameters and Kernel $\gamma(x)$ -/

/-- Reflection parameter $r = \frac{1 + c_0}{1 - c_0}$ in the backstepping kernel
(`\eqref{eq:54}`). -/
@[expose] def backsteppingR (c₀ : ℝ) : ℝ :=
  (1 + c₀) / (1 - c₀)

theorem backsteppingR_def :
    backsteppingR = fun c₀ ↦ (1 + c₀) / (1 - c₀) := rfl

@[simp, grind =] theorem backsteppingR_apply (c₀ : ℝ) :
    backsteppingR c₀ = (1 + c₀) / (1 - c₀) := rfl

/-- Admissibility condition on the domain length $D > 0$, boundary damping gain $c_0 > 0$
($c_0 \neq 1$), and feedback gain $\overline{K} < 0$ ensuring $\lambda = -D\overline{K} > 0$
(`\eqref{eq:33}`) and non-vanishing denominator in `\eqref{eq:54}`
(`\eqref{eq:lambda_condition}`). -/
@[expose] def IsAdmissibleBacksteppingParams (D c₀ KBar : ℝ) : Prop :=
  0 < D ∧ 0 < c₀ ∧ c₀ ≠ 1 ∧ KBar < 0 ∧
    Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-((-D * KBar) * D)) ≠ 0

theorem isAdmissibleBacksteppingParams_def (D c₀ KBar : ℝ) :
    IsAdmissibleBacksteppingParams D c₀ KBar =
      (0 < D ∧ 0 < c₀ ∧ c₀ ≠ 1 ∧ KBar < 0 ∧
        Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-((-D * KBar) * D)) ≠ 0) := rfl

@[simp, grind =] theorem isAdmissibleBacksteppingParams_iff (D c₀ KBar : ℝ) :
    IsAdmissibleBacksteppingParams D c₀ KBar ↔
      0 < D ∧ 0 < c₀ ∧ c₀ ≠ 1 ∧ KBar < 0 ∧
        Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-((-D * KBar) * D)) ≠ 0 :=
  Iff.rfl

/-- Positivity of $\lambda = g'(D)\overline{K} = -D\overline{K} > 0$ (`\eqref{eq:33}`). -/
theorem backsteppingLambda_pos {D KBar : ℝ} (hD : 0 < D) (hK : KBar < 0) :
    0 < -D * KBar :=
  mul_pos_of_neg_of_neg (neg_lt_zero.mpr hD) hK

/-- For $0 < c_0 < 1$, $r = (1 + c_0)/(1 - c_0) > 0$, so the kernel denominator is strictly
positive and `IsAdmissibleBacksteppingParams` holds automatically whenever $D > 0$ and
$\overline{K} < 0$. -/
theorem isAdmissibleBacksteppingParams_of_lt_one {D c₀ KBar : ℝ}
    (hD : 0 < D) (hc₀ : 0 < c₀) (hc1 : c₀ < 1) (hK : KBar < 0) :
    IsAdmissibleBacksteppingParams D c₀ KBar := by
  refine ⟨hD, hc₀, hc1.ne, hK, ?_⟩
  have hr : 0 < backsteppingR c₀ := by
    rw [backsteppingR_apply]
    exact div_pos (by linarith) (by linarith)
  have hpos : 0 < Real.exp ((-D * KBar) * D) +
      backsteppingR c₀ * Real.exp (-((-D * KBar) * D)) :=
    add_pos (Real.exp_pos _) (mul_pos hr (Real.exp_pos _))
  exact hpos.ne'

/-- For $c_0 > 1$, $r < 0$ and `IsAdmissibleBacksteppingParams D c₀ KBar` is equivalent to the
non-resonance log condition $\lambda \neq \frac{1}{2D} \ln(-r)$ (`\eqref{eq:lambda_condition}`). -/
theorem isAdmissibleBacksteppingParams_iff_ne_log {D c₀ KBar : ℝ}
    (hD : 0 < D) (hc1 : 1 < c₀) (hK : KBar < 0) :
    IsAdmissibleBacksteppingParams D c₀ KBar ↔
      -D * KBar ≠ (1 / (2 * D)) * Real.log (-backsteppingR c₀) := by
  have hc₀ : 0 < c₀ := by linarith
  have hcne : c₀ ≠ 1 := hc1.ne'
  have hnegR : 0 < -backsteppingR c₀ := by
    rw [backsteppingR_apply]
    have h1 : 1 - c₀ ≠ 0 := by linarith
    have h2 : c₀ - 1 ≠ 0 := by linarith
    have heq : -((1 + c₀) / (1 - c₀)) = (1 + c₀) / (c₀ - 1) := by
      field_simp
      ring
    rw [heq]
    exact div_pos (by linarith) (by linarith)
  have hexp_mul : (Real.exp ((-D * KBar) * D) +
      backsteppingR c₀ * Real.exp (-((-D * KBar) * D))) * Real.exp ((-D * KBar) * D) =
      Real.exp (2 * (-D * KBar) * D) + backsteppingR c₀ := by
    calc
      (Real.exp ((-D * KBar) * D) +
          backsteppingR c₀ * Real.exp (-((-D * KBar) * D))) * Real.exp ((-D * KBar) * D)
        = Real.exp ((-D * KBar) * D) * Real.exp ((-D * KBar) * D) +
            backsteppingR c₀ * (Real.exp (-((-D * KBar) * D)) * Real.exp ((-D * KBar) * D)) := by
          ring
      _ = Real.exp (2 * (-D * KBar) * D) + backsteppingR c₀ := by
          rw [← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          congr 2
          ring
  rw [isAdmissibleBacksteppingParams_iff]
  refine ⟨fun ⟨_, _, _, _, hdenom⟩ heq ↦ hdenom ?_,
    fun hne ↦ ⟨hD, hc₀, hcne, hK, fun hdenom ↦ hne ?_⟩⟩
  · have h2D : 2 * (-D * KBar) * D = Real.log (-backsteppingR c₀) := by
      rw [heq]
      field_simp [hD.ne']
    have hexp2 : Real.exp (2 * (-D * KBar) * D) = -backsteppingR c₀ := by
      rw [h2D, Real.exp_log hnegR]
    have hprod : (Real.exp ((-D * KBar) * D) +
        backsteppingR c₀ * Real.exp (-((-D * KBar) * D))) * Real.exp ((-D * KBar) * D) = 0 := by
      rw [hexp_mul, hexp2, neg_add_cancel]
    exact (mul_eq_zero.mp hprod).resolve_right (Real.exp_ne_zero _)
  · have hprod : Real.exp (2 * (-D * KBar) * D) + backsteppingR c₀ = 0 := by
      rw [← hexp_mul, hdenom, zero_mul]
    have hexp2 : Real.exp (2 * (-D * KBar) * D) = -backsteppingR c₀ := by linarith
    have hlog : 2 * (-D * KBar) * D = Real.log (-backsteppingR c₀) := by
      rw [← hexp2, Real.log_exp]
    rw [← hlog]
    field_simp [hD.ne']

/-- Infinite-dimensional backstepping kernel
$\gamma(x) = \overline{K} \frac{e^{\lambda x} + r e^{-\lambda x}}{e^{\lambda D} + r e^{-\lambda D}}$
with $\lambda = -D\overline{K}$ (`\eqref{eq:54}`). -/
@[expose] def backsteppingGamma (D c₀ KBar x : ℝ) : ℝ :=
  let lam := -D * KBar
  KBar * (Real.exp (lam * x) + backsteppingR c₀ * Real.exp (-lam * x)) /
    (Real.exp (lam * D) + backsteppingR c₀ * Real.exp (-lam * D))

theorem backsteppingGamma_def (D c₀ KBar : ℝ) :
    backsteppingGamma D c₀ KBar = fun x ↦
      KBar * (Real.exp ((-D * KBar) * x) + backsteppingR c₀ * Real.exp (-(-D * KBar) * x)) /
        (Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-(-D * KBar) * D)) := rfl

@[simp, grind =] theorem backsteppingGamma_apply (D c₀ KBar x : ℝ) :
    backsteppingGamma D c₀ KBar x =
      KBar * (Real.exp ((-D * KBar) * x) + backsteppingR c₀ * Real.exp (-(-D * KBar) * x)) /
        (Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-(-D * KBar) * D)) := rfl

/-- First spatial derivative of the backstepping kernel $\gamma(x)$ (`\eqref{eq:54}`). -/
theorem hasDerivAt_backsteppingGamma (D c₀ KBar x : ℝ) :
    HasDerivAt (backsteppingGamma D c₀ KBar)
      (KBar * (-D * KBar) *
          (Real.exp ((-D * KBar) * x) - backsteppingR c₀ * Real.exp (-(-D * KBar) * x)) /
        (Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-(-D * KBar) * D))) x := by
  rw [backsteppingGamma_def]
  have h1 : HasDerivAt (fun ξ : ℝ ↦ Real.exp ((-D * KBar) * ξ))
      (Real.exp ((-D * KBar) * x) * (-D * KBar)) x :=
    (Real.hasDerivAt_exp ((-D * KBar) * x)).comp x (hasDerivAt_const_mul (-D * KBar))
  have h2 : HasDerivAt (fun ξ : ℝ ↦ Real.exp (-(-D * KBar) * ξ))
      (Real.exp (-(-D * KBar) * x) * (-(-D * KBar))) x :=
    (Real.hasDerivAt_exp (-(-D * KBar) * x)).comp x (hasDerivAt_const_mul (-(-D * KBar)))
  have hnum := (h1.add (h2.const_mul (backsteppingR c₀))).const_mul KBar
  exact (hnum.div_const _).congr_deriv (by ring)

theorem deriv_backsteppingGamma (D c₀ KBar x : ℝ) :
    deriv (backsteppingGamma D c₀ KBar) x =
      KBar * (-D * KBar) *
          (Real.exp ((-D * KBar) * x) - backsteppingR c₀ * Real.exp (-(-D * KBar) * x)) /
        (Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-(-D * KBar) * D)) :=
  (hasDerivAt_backsteppingGamma D c₀ KBar x).deriv

/-- Second-order ODE $\gamma''(x) = \lambda^2 \gamma(x)$ with $\lambda = -D\overline{K}$
(`\eqref{eq:51}`). -/
theorem hasDerivAt_deriv_backsteppingGamma (D c₀ KBar x : ℝ) :
    HasDerivAt (deriv (backsteppingGamma D c₀ KBar))
      ((-D * KBar) ^ 2 * backsteppingGamma D c₀ KBar x) x := by
  have hfn : deriv (backsteppingGamma D c₀ KBar) = fun ξ ↦
      KBar * (-D * KBar) *
          (Real.exp ((-D * KBar) * ξ) - backsteppingR c₀ * Real.exp (-(-D * KBar) * ξ)) /
        (Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-(-D * KBar) * D)) :=
    funext (deriv_backsteppingGamma D c₀ KBar)
  rw [hfn]
  have h1 : HasDerivAt (fun ξ : ℝ ↦ Real.exp ((-D * KBar) * ξ))
      (Real.exp ((-D * KBar) * x) * (-D * KBar)) x :=
    (Real.hasDerivAt_exp ((-D * KBar) * x)).comp x (hasDerivAt_const_mul (-D * KBar))
  have h2 : HasDerivAt (fun ξ : ℝ ↦ Real.exp (-(-D * KBar) * ξ))
      (Real.exp (-(-D * KBar) * x) * (-(-D * KBar))) x :=
    (Real.hasDerivAt_exp (-(-D * KBar) * x)).comp x (hasDerivAt_const_mul (-(-D * KBar)))
  have hnum := (h1.sub (h2.const_mul (backsteppingR c₀))).const_mul (KBar * (-D * KBar))
  exact (hnum.div_const _).congr_deriv (by simp only [backsteppingGamma_apply]; ring)

theorem deriv_deriv_backsteppingGamma (D c₀ KBar x : ℝ) :
    deriv (deriv (backsteppingGamma D c₀ KBar)) x =
      (-D * KBar) ^ 2 * backsteppingGamma D c₀ KBar x :=
  (hasDerivAt_deriv_backsteppingGamma D c₀ KBar x).deriv

/-- Robin boundary condition at $x = 0$: $\gamma'(0) = -c_0 \lambda \gamma(0)$ (`\eqref{eq:5}`). -/
theorem deriv_backsteppingGamma_zero {D c₀ KBar : ℝ} (hc₀ : c₀ ≠ 1) :
    deriv (backsteppingGamma D c₀ KBar) 0 =
      -c₀ * (-D * KBar) * backsteppingGamma D c₀ KBar 0 := by
  rw [deriv_backsteppingGamma, backsteppingGamma_apply, backsteppingR_apply]
  simp only [mul_zero, Real.exp_zero]
  have h1 : 1 - c₀ ≠ 0 := sub_ne_zero.mpr hc₀.symm
  field_simp
  ring

/-- Dirichlet boundary condition at $x = D$: $\gamma(D) = \overline{K}$ (`\eqref{eq:53}`). -/
theorem backsteppingGamma_self {D c₀ KBar : ℝ}
    (hDenom : Real.exp ((-D * KBar) * D) +
      backsteppingR c₀ * Real.exp (-(-D * KBar) * D) ≠ 0) :
    backsteppingGamma D c₀ KBar D = KBar := by
  rw [backsteppingGamma_apply]
  exact mul_div_cancel_right₀ KBar hDenom

/-! ### Calculus Helpers for $C^2$ Distributed PDE States -/

private theorem contDiff_dt_of_contDiff2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f (p.1, s)) p.2) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1)) :=
    (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hEq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ f (p.1, s)) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ f p (0, 1) := by
    ext p
    have hp : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hf.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
  rw [hEq]
  exact h1

private theorem contDiff_dx_of_contDiff2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun z ↦ f (z, p.2)) p.1) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0)) :=
    (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hEq : (fun p : ℝ × ℝ ↦ deriv (fun z ↦ f (z, p.2)) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ f p (1, 0) := by
    ext p
    have hp : HasDerivAt (fun z : ℝ ↦ (z, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hf.differentiable (by decide) p).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
  rw [hEq]
  exact h1

private theorem deriv_x_dt_comm_of_contDiff2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x t : ℝ) :
    deriv (fun z ↦ deriv (fun s ↦ f (z, s)) t) x =
      deriv (fun s ↦ deriv (fun z ↦ f (z, s)) x) t := by
  have hsymm : IsSymmSndFDerivAt ℝ f (x, t) :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have hdt : ∀ z, deriv (fun s ↦ f (z, s)) t = fderiv ℝ f (z, t) (0, 1) := by
    intro z
    have hp : HasDerivAt (fun s : ℝ ↦ (z, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    exact ((hf.differentiable (by decide) (z, t)).hasFDerivAt.comp_hasDerivAt t hp).deriv
  have hdx : ∀ s, deriv (fun z ↦ f (z, s)) x = fderiv ℝ f (x, s) (1, 0) := by
    intro s
    have hp : HasDerivAt (fun z : ℝ ↦ (z, s)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x s)
    exact ((hf.differentiable (by decide) (x, s)).hasFDerivAt.comp_hasDerivAt x hp).deriv
  have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
  have h1 : HasDerivAt (fun z ↦ fderiv ℝ f (z, t) (0, 1))
      (fderiv ℝ (fderiv ℝ f) (x, t) (1, 0) (0, 1)) x := by
    have hp : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt x hp
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun s ↦ fderiv ℝ f (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (x, t) (0, 1) (1, 0)) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (x, t) (hd1.differentiable (by decide) (x, t)).hasFDerivAt).comp_hasDerivAt t hp
    simpa [Function.comp_def] using hcomp
  simp_rw [hdt, hdx]
  rw [h1.deriv, h2.deriv, hsymm.eq (1, 0) (0, 1)]

private theorem hasDerivAt_integral_of_contDiff1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (a b t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in a..b, g y s) (∫ y in a..b, deriv (fun s ↦ g y s) t) t := by
  have hgSwap : ContDiff ℝ 1 (Function.uncurry fun s y ↦ g y s) := by
    have hswap : (Function.uncurry fun s y ↦ g y s) =
        fun p : ℝ × ℝ ↦ Function.uncurry g (p.2, p.1) := rfl
    rw [hswap]
    exact hg.comp (contDiff_snd.prodMk contDiff_fst)
  have hIntDeriv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s y ↦ g y s) (x₀ := t) (u := univ) Filter.univ_mem
    (a := a) (b := b) hgSwap.contDiffOn).hasDerivAt
  have hFderivInt : IntervalIntegrable (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) volume a b := by
    have hcont : Continuous fun y ↦ fderiv ℝ (fun s ↦ g y s) t := by
      have heq : (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) =
          fun y ↦ (fderiv ℝ (Function.uncurry g) (y, t)).comp
            (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
        refine funext fun y ↦ ?_
        have hpair : HasFDerivAt (fun s : ℝ ↦ (y, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
          (hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)
        exact ((hg.differentiable (by decide) (y, t)).hasFDerivAt.comp t hpair).fderiv
      rw [heq]
      have hf1 := (hg.fderiv_right (m := 0) (by decide)).continuous.comp
        (continuous_id.prodMk (continuous_const (y := t)))
      exact hf1.clm_comp continuous_const
    exact hcont.intervalIntegrable a b
  have hEval : (∫ y in a..b, fderiv ℝ (fun s ↦ g y s) t) 1 =
      ∫ y in a..b, deriv (fun s ↦ g y s) t := by
    have hpt : ∀ y, (fderiv ℝ (fun s ↦ g y s) t) 1 = deriv (fun s ↦ g y s) t := fun y ↦
      (((hg.differentiable (by decide)).comp
        ((differentiable_const y).prodMk
          differentiable_id)).differentiableAt.hasFDerivAt.hasDerivAt.deriv).symm
    simp only [intervalIntegral, sub_apply,
      ContinuousLinearMap.integral_apply hFderivInt.1,
      ContinuousLinearMap.integral_apply hFderivInt.2, hpt]
  rw [hEval] at hIntDeriv
  exact hIntDeriv

/-! ### Forward Backstepping Transformation $(Z, w)$ and Target System -/

/-- Infinite-dimensional backstepping transformation
$w(x, t) = u(x, t) - \gamma(x) Z(t) + c_0 \int_0^x \partial_t u(y, t)\,dy$ (`\eqref{eq:36}`). -/
@[expose] def backsteppingW (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t +
    c₀ * ∫ y in (0 : ℝ)..x, deriv (fun s ↦ u y s) t

theorem backsteppingW_def (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    backsteppingW D c₀ KBar ϑ u = fun x t ↦
      u x t - backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t +
        c₀ * ∫ y in (0 : ℝ)..x, deriv (fun s ↦ u y s) t := rfl

@[simp, grind =] theorem backsteppingW_apply (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    backsteppingW D c₀ KBar ϑ u x t =
      u x t - backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t +
        c₀ * ∫ y in (0 : ℝ)..x, deriv (fun s ↦ u y s) t := rfl

/-- Open-loop time derivative of $Z(t)$ (`\eqref{eq:41}`–`\eqref{eq:41b}`):
$\dot{Z}(t) = -g'(D) U(t) - g'(D) c_0 \int_0^D \partial_t u(y, t)\,dy$. -/
theorem hasDerivAt_backsteppingZ_of_errorSystem {D c₀ : ℝ} (hD : 0 ≤ D)
    {ϑ U : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u U)
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (backsteppingZ D c₀ ϑ u)
      (-deriv (backsteppingG D) D * U t -
        deriv (backsteppingG D) D * c₀ * ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t) t := by
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD
  have hdt1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) :=
    contDiff_dt_of_contDiff2 hSmooth
  have hdx1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun z ↦ u z p.2) p.1) :=
    contDiff_dx_of_contDiff2 hSmooth
  have hIntU : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..D, u y s)
      (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t) t :=
    hasDerivAt_integral_of_contDiff1 (hSmooth.of_le (by decide)) 0 D t
  have hGdtSmooth : ContDiff ℝ 1
      (Function.uncurry fun y s ↦ backsteppingG D y * deriv (fun r ↦ u y r) s) := by
    have hfun : (Function.uncurry fun y s ↦ backsteppingG D y * deriv (fun r ↦ u y r) s) =
        fun p : ℝ × ℝ ↦ ((D ^ 2 - p.1 ^ 2) / 2) * deriv (fun r ↦ u p.1 r) p.2 := rfl
    rw [hfun]
    exact (by fun_prop : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ (D ^ 2 - p.1 ^ 2) / 2).mul hdt1
  have hIntGdt0 := hasDerivAt_integral_of_contDiff1 hGdtSmooth 0 D t
  have hIntGdtDeriv : (∫ y in (0 : ℝ)..D,
      deriv (fun s ↦ backsteppingG D y * deriv (fun r ↦ u y r) s) t) =
      ∫ y in (0 : ℝ)..D,
        backsteppingG D y * deriv (fun s ↦ deriv (fun r ↦ u y r) s) t := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hdiff : DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u y r) s) t :=
      (((hdt1.differentiable (by decide)).comp
        ((differentiable_const y).prodMk differentiable_id)).differentiableAt)
    exact deriv_const_mul (backsteppingG D y) hdiff
  have hInt1 : IntervalIntegrable (fun y ↦ deriv (fun w ↦ u w t) y) volume 0 D := by
    have hcont : Continuous fun y ↦ deriv (fun w ↦ u w t) y :=
      hdx1.continuous.comp (continuous_id.prodMk continuous_const)
    exact hcont.intervalIntegrable 0 D
  have hInt2 : IntervalIntegrable
      (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u w t) z) y) volume 0 D := by
    have hcont : Continuous fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u w t) z) y := by
      have heq : (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u w t) z) y) =
          fun y ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (fun w ↦ u w p.2) p.1) (y, t) (1, 0) := by
        ext y
        have hp : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
          (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
        exact ((hdx1.differentiable (by decide) (y, t)).hasFDerivAt.comp_hasDerivAt y hp).deriv
      rw [heq]
      exact ((hdx1.fderiv_right (m := 0) le_rfl).continuous.comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    exact hcont.intervalIntegrable 0 D
  have hIntG' : IntervalIntegrable (deriv (backsteppingG D)) volume 0 D := by
    have hfn : deriv (backsteppingG D) = fun y ↦ -y := funext (deriv_backsteppingG D)
    rw [hfn]
    exact (by fun_prop : Continuous fun y : ℝ ↦ -y).intervalIntegrable 0 D
  have hIBP1 : ∫ y in (0 : ℝ)..D,
      backsteppingG D y * deriv (fun z ↦ deriv (fun w ↦ u w t) z) y =
      backsteppingG D D * deriv (fun w ↦ u w t) D -
        backsteppingG D 0 * deriv (fun w ↦ u w t) 0 -
        ∫ y in (0 : ℝ)..D, deriv (backsteppingG D) y * deriv (fun w ↦ u w t) y :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ (hasDerivAt_backsteppingG D y).congr_deriv (deriv_backsteppingG D y).symm)
      (fun y hy ↦ hSys.hasDeriv_xx y (huIcc ▸ hy) t ht) hIntG' hInt2
  have hIBP2 : ∫ y in (0 : ℝ)..D, deriv (backsteppingG D) y * deriv (fun w ↦ u w t) y =
      deriv (backsteppingG D) D * u D t - deriv (backsteppingG D) 0 * u 0 t -
        ∫ y in (0 : ℝ)..D, (-1 : ℝ) * u y t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hasDerivAt_deriv_backsteppingG D y)
      (fun y hy ↦ ((hSmooth.differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const t))).differentiableAt.hasDerivAt)
      intervalIntegrable_const hInt1
  have hNegInt : ∫ y in (0 : ℝ)..D, (-1 : ℝ) * u y t = -∫ y in (0 : ℝ)..D, u y t := by
    simp_rw [neg_one_mul]
    exact intervalIntegral.integral_neg
  have hWaveIBP : ∫ y in (0 : ℝ)..D,
      backsteppingG D y * deriv (fun s ↦ deriv (fun r ↦ u y r) s) t =
      -deriv (backsteppingG D) D * U t - ∫ y in (0 : ℝ)..D, u y t := by
    have hcongr : ∫ y in (0 : ℝ)..D,
        backsteppingG D y * deriv (fun s ↦ deriv (fun r ↦ u y r) s) t =
        ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun z ↦ deriv (fun w ↦ u w t) z) y :=
      intervalIntegral.integral_congr fun y hy ↦ by rw [hSys.wave_eq y (huIcc ▸ hy) t ht]
    rw [hcongr, hIBP1, backsteppingG_self, hSys.neumann_zero t ht, mul_zero, zero_mul, sub_self,
      zero_sub, hIBP2, deriv_backsteppingG_self, deriv_backsteppingG_zero,
      hSys.dirichlet_D t ht, hNegInt]
    ring
  rw [backsteppingZ_def]
  have hcomb := ((hSys.dot_vartheta t ht).sub
    (hIntU.const_mul (deriv (backsteppingG D) D * c₀))).add
    (hIntGdtDeriv ▸ hIntGdt0)
  refine hcomb.congr_deriv ?_
  rw [hWaveIBP]
  ring

/-- Closed-loop ODE for $Z(t)$ (`\eqref{eq:37}`): $\dot{Z}(t) = -\lambda Z(t)$ with
$\lambda = -D\overline{K}$ under the ideal backstepping controller `\eqref{eq:30}`. -/
theorem hasDerivAt_backsteppingZ {D c₀ KBar : ℝ} (hD : 0 ≤ D)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (backsteppingZ D c₀ ϑ u) (-(-D * KBar) * backsteppingZ D c₀ ϑ u t) t := by
  refine (hasDerivAt_backsteppingZ_of_errorSystem hD hSys hSmooth ht).congr_deriv ?_
  rw [idealControlLaw_apply, deriv_backsteppingG_self]
  ring

/-- First temporal derivative of $w(x, t)$ (`\eqref{eq:w_diff_t}`):
$\partial_t w(x, t) =
\partial_t u(x, t) + (-D\overline{K})\gamma(x)Z(t) + c_0\partial_x u(x, t)$. -/
theorem hasDerivAt_backsteppingW_t {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ backsteppingW D c₀ KBar ϑ u x s)
      (deriv (fun s ↦ u x s) t +
        (-D * KBar) * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t +
        c₀ * deriv (fun z ↦ u z t) x) t := by
  have hD : 0 ≤ D := le_trans hx.1 hx.2
  have hdt1 : ContDiff ℝ 1 (Function.uncurry fun y r ↦ deriv (fun s ↦ u y s) r) :=
    contDiff_dt_of_contDiff2 hSmooth
  have hdx1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun z ↦ u z p.2) p.1) :=
    contDiff_dx_of_contDiff2 hSmooth
  have hu_t : HasDerivAt (fun s ↦ u x s) (deriv (fun s ↦ u x s) t) t :=
    (((hSmooth.differentiable (by decide)).comp
      ((differentiable_const x).prodMk differentiable_id)).differentiableAt).hasDerivAt
  have hZ_t := (hasDerivAt_backsteppingZ hD hSys hSmooth ht).const_mul
    (backsteppingGamma D c₀ KBar x)
  have hInt_t := (hasDerivAt_integral_of_contDiff1 hdt1 0 x t).const_mul c₀
  have hInt_eq : (∫ y in (0 : ℝ)..x, deriv (fun s ↦ deriv (fun r ↦ u y r) s) t) =
      deriv (fun z ↦ u z t) x := by
    have huIcc : [[(0 : ℝ), x]] = Icc (0 : ℝ) x := uIcc_of_le hx.1
    have hSubIcc : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) D := Icc_subset_Icc_right hx.2
    have hcongr : ∫ y in (0 : ℝ)..x, deriv (fun s ↦ deriv (fun r ↦ u y r) s) t =
        ∫ y in (0 : ℝ)..x, deriv (fun z ↦ deriv (fun w ↦ u w t) z) y :=
      intervalIntegral.integral_congr fun y hy ↦
        hSys.wave_eq y (hSubIcc (huIcc ▸ hy)) t ht
    have hInt2 : IntervalIntegrable
        (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u w t) z) y) volume 0 x := by
      have hcont : Continuous fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u w t) z) y := by
        have heq : (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ u w t) z) y) =
            fun y ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (fun w ↦ u w p.2) p.1) (y, t) (1, 0) := by
          ext y
          have hp : HasDerivAt (fun z : ℝ ↦ (z, t)) ((1 : ℝ), (0 : ℝ)) y :=
            (hasDerivAt_id y).prodMk (hasDerivAt_const y t)
          exact ((hdx1.differentiable (by decide) (y, t)).hasFDerivAt.comp_hasDerivAt y hp).deriv
        rw [heq]
        exact ((hdx1.fderiv_right (m := 0) le_rfl).continuous.comp
          (continuous_id.prodMk continuous_const)).clm_apply continuous_const
      exact hcont.intervalIntegrable 0 x
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hSys.hasDeriv_xx y (hSubIcc (huIcc ▸ hy)) t ht) hInt2,
      hSys.neumann_zero t ht, sub_zero]
  have hfn : (fun s ↦ backsteppingW D c₀ KBar ϑ u x s) =
      fun s ↦ u x s - backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u s +
        c₀ * ∫ y in (0 : ℝ)..x, deriv (fun r ↦ u y r) s := rfl
  rw [hfn]
  refine ((hu_t.sub hZ_t).add hInt_t).congr_deriv ?_
  rw [hInt_eq]
  ring

theorem deriv_backsteppingW_t {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u x s) t =
      deriv (fun s ↦ u x s) t +
        (-D * KBar) * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t +
        c₀ * deriv (fun z ↦ u z t) x :=
  (hasDerivAt_backsteppingW_t hSys hSmooth hx ht).deriv

/-- First spatial derivative of $w(x, t)$ (`\eqref{eq:w_diff_x}`):
$\partial_x w(x, t) = \partial_x u(x, t) - \gamma'(x) Z(t) + c_0 \partial_t u(x, t)$. -/
theorem hasDerivAt_backsteppingW_x (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ) {u : ℝ → ℝ → ℝ}
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun ξ ↦ backsteppingW D c₀ KBar ϑ u ξ t)
      (deriv (fun z ↦ u z t) x -
        deriv (backsteppingGamma D c₀ KBar) x * backsteppingZ D c₀ ϑ u t +
        c₀ * deriv (fun s ↦ u x s) t) x := by
  have hdt1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) :=
    contDiff_dt_of_contDiff2 hSmooth
  have hu_x : HasDerivAt (fun ξ ↦ u ξ t) (deriv (fun z ↦ u z t) x) x :=
    (((hSmooth.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const t))).differentiableAt).hasDerivAt
  have hGamma_x : HasDerivAt (fun ξ ↦ backsteppingGamma D c₀ KBar ξ * backsteppingZ D c₀ ϑ u t)
      (deriv (backsteppingGamma D c₀ KBar) x * backsteppingZ D c₀ ϑ u t) x :=
    (hasDerivAt_backsteppingGamma D c₀ KBar x).mul_const _ |>.congr_deriv
      (by rw [deriv_backsteppingGamma])
  have hContDt : Continuous fun y ↦ deriv (fun s ↦ u y s) t :=
    hdt1.continuous.comp (continuous_id.prodMk continuous_const)
  have hInt_x : HasDerivAt (fun ξ ↦ c₀ * ∫ y in (0 : ℝ)..ξ, deriv (fun s ↦ u y s) t)
      (c₀ * deriv (fun s ↦ u x s) t) x :=
    (intervalIntegral.integral_hasDerivAt_right (hContDt.intervalIntegrable 0 x)
      (hContDt.stronglyMeasurableAtFilter _ _) hContDt.continuousAt).const_mul c₀
  have hfn : (fun ξ ↦ backsteppingW D c₀ KBar ϑ u ξ t) =
      fun ξ ↦ u ξ t - backsteppingGamma D c₀ KBar ξ * backsteppingZ D c₀ ϑ u t +
        c₀ * ∫ y in (0 : ℝ)..ξ, deriv (fun s ↦ u y s) t := rfl
  rw [hfn]
  exact (hu_x.sub hGamma_x).add hInt_x

theorem deriv_backsteppingW_x (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ) {u : ℝ → ℝ → ℝ}
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    deriv (fun ξ ↦ backsteppingW D c₀ KBar ϑ u ξ t) x =
      deriv (fun z ↦ u z t) x -
        deriv (backsteppingGamma D c₀ KBar) x * backsteppingZ D c₀ ϑ u t +
        c₀ * deriv (fun s ↦ u x s) t :=
  (hasDerivAt_backsteppingW_x D c₀ KBar ϑ hSmooth x t).deriv

/-- Second temporal derivative of $w(x, t)$ (`\eqref{eq:45}`). -/
theorem hasDerivAt_deriv_backsteppingW_t {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u x s) τ)
      (deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
        (-D * KBar) ^ 2 * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t +
        c₀ * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t) t := by
  have hD : 0 ≤ D := le_trans hx.1 hx.2
  have hdx1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun z ↦ u z p.2) p.1) :=
    contDiff_dx_of_contDiff2 hSmooth
  have hEq : (fun τ ↦ deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u x s) τ) =ᶠ[𝓝 t]
      fun τ ↦ deriv (fun s ↦ u x s) τ +
        (-D * KBar) * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u τ +
        c₀ * deriv (fun z ↦ u z τ) x :=
    Filter.Eventually.mono (Ici_mem_nhds ht) fun τ hτ ↦ deriv_backsteppingW_t hSys hSmooth hx hτ
  have h1 := hSys.hasDeriv_tt x hx t ht.le
  have h2 := (hasDerivAt_backsteppingZ hD hSys hSmooth ht.le).const_mul
    ((-D * KBar) * backsteppingGamma D c₀ KBar x)
  have h3 : HasDerivAt (fun τ ↦ c₀ * deriv (fun z ↦ u z τ) x)
      (c₀ * deriv (fun s ↦ deriv (fun z ↦ u z s) x) t) t :=
    (((hdx1.differentiable (by decide)).comp
      ((differentiable_const x).prodMk differentiable_id)).differentiableAt).hasDerivAt.const_mul c₀
  exact ((h1.add h2).add h3).congr_deriv (by ring) |>.congr_of_eventuallyEq hEq

/-- Second spatial derivative of $w(x, t)$ (`\eqref{eq:46}`). -/
theorem hasDerivAt_deriv_backsteppingW_x {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun ξ ↦ deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) ξ)
      (deriv (fun z ↦ deriv (fun w ↦ u w t) z) x -
        (-D * KBar) ^ 2 * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t +
        c₀ * deriv (fun z ↦ deriv (fun s ↦ u z s) t) x) x := by
  have hdt1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) :=
    contDiff_dt_of_contDiff2 hSmooth
  have hfn : (fun ξ ↦ deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) ξ) =
      fun ξ ↦ deriv (fun z ↦ u z t) ξ -
        deriv (backsteppingGamma D c₀ KBar) ξ * backsteppingZ D c₀ ϑ u t +
        c₀ * deriv (fun s ↦ u ξ s) t :=
    funext fun ξ ↦ deriv_backsteppingW_x D c₀ KBar ϑ hSmooth ξ t
  rw [hfn]
  have h1 := hSys.hasDeriv_xx x hx t ht
  have h2 := (hasDerivAt_deriv_backsteppingGamma D c₀ KBar x).mul_const
    (backsteppingZ D c₀ ϑ u t)
  have h3 : HasDerivAt (fun ξ ↦ c₀ * deriv (fun s ↦ u ξ s) t)
      (c₀ * deriv (fun z ↦ deriv (fun s ↦ u z s) t) x) x :=
    (((hdt1.differentiable (by decide)).comp
      (differentiable_id.prodMk (differentiable_const t))).differentiableAt).hasDerivAt.const_mul c₀
  exact (h1.sub h2).add h3

/-- Target 1D wave equation $\partial_{tt} w(x, t) = \partial_{xx} w(x, t)$ (`\eqref{eq:38}`). -/
theorem backsteppingW_wave_eq {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ deriv (fun r ↦ backsteppingW D c₀ KBar ϑ u x r) s) t =
      deriv (fun z ↦ deriv (fun w ↦ backsteppingW D c₀ KBar ϑ u w t) z) x := by
  have hcomm := deriv_x_dt_comm_of_contDiff2 hSmooth x t
  change deriv (fun z ↦ deriv (fun s ↦ u z s) t) x =
    deriv (fun s ↦ deriv (fun z ↦ u z s) x) t at hcomm
  rw [(hasDerivAt_deriv_backsteppingW_t hSys hSmooth hx ht).deriv,
    (hasDerivAt_deriv_backsteppingW_x hSys hSmooth hx ht.le).deriv,
    hSys.wave_eq x hx t ht.le, hcomm]

/-- Left boundary evaluation $w(0, t) = u(0, t) - \gamma(0) Z(t)$ (`\eqref{eq:47}`). -/
theorem backsteppingW_zero (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingW D c₀ KBar ϑ u 0 t =
      u 0 t - backsteppingGamma D c₀ KBar 0 * backsteppingZ D c₀ ϑ u t := by
  rw [backsteppingW_apply, intervalIntegral.integral_same, mul_zero, add_zero]

/-- Left spatial derivative $\partial_x w(0, t) = -\gamma'(0) Z(t) + c_0 \partial_t u(0, t)$
(`\eqref{eq:48}`). -/
theorem deriv_backsteppingW_x_zero {D c₀ KBar : ℝ}
    {ϑ U : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u U)
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) 0 =
      -deriv (backsteppingGamma D c₀ KBar) 0 * backsteppingZ D c₀ ϑ u t +
        c₀ * deriv (fun s ↦ u 0 s) t := by
  rw [deriv_backsteppingW_x D c₀ KBar ϑ hSmooth 0 t, hSys.neumann_zero t ht]
  ring

/-- Left temporal derivative
$\partial_t w(0, t) = \partial_t u(0, t) + (-D\overline{K})\gamma(0)Z(t)$ (`\eqref{eq:49}`). -/
theorem deriv_backsteppingW_t_zero {D c₀ KBar : ℝ} (hD : 0 ≤ D)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u 0 s) t =
      deriv (fun s ↦ u 0 s) t +
        (-D * KBar) * backsteppingGamma D c₀ KBar 0 * backsteppingZ D c₀ ϑ u t := by
  rw [deriv_backsteppingW_t hSys hSmooth ⟨le_rfl, hD⟩ ht, hSys.neumann_zero t ht]
  ring

/-- Target absorbing/Robin boundary condition at $x = 0$:
$\partial_x w(0, t) = c_0 \partial_t w(0, t)$ (`\eqref{eq:39}`). -/
theorem backsteppingW_robin_zero {D c₀ KBar : ℝ} (hD : 0 ≤ D) (hc₀ : c₀ ≠ 1)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) 0 =
      c₀ * deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u 0 s) t := by
  rw [deriv_backsteppingW_x_zero hSys hSmooth ht,
    deriv_backsteppingW_t_zero hD hSys hSmooth ht,
    deriv_backsteppingGamma_zero hc₀]
  ring

/-- Right boundary evaluation $w(D, t) = (\overline{K} - \gamma(D)) Z(t)$ (`\eqref{eq:50}`). -/
theorem backsteppingW_D {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    {t : ℝ} (ht : 0 ≤ t) :
    backsteppingW D c₀ KBar ϑ u D t =
      KBar * backsteppingZ D c₀ ϑ u t -
        backsteppingGamma D c₀ KBar D * backsteppingZ D c₀ ϑ u t := by
  rw [backsteppingW_apply, hSys.dirichlet_D t ht, idealControlLaw_apply]
  ring

/-- Target Dirichlet boundary condition at $x = D$: $w(D, t) = 0$ (`\eqref{eq:40}`). -/
theorem backsteppingW_dirichlet_D {D c₀ KBar : ℝ}
    (hDenom : Real.exp ((-D * KBar) * D) +
      backsteppingR c₀ * Real.exp (-(-D * KBar) * D) ≠ 0)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    {t : ℝ} (ht : 0 ≤ t) :
    backsteppingW D c₀ KBar ϑ u D t = 0 := by
  rw [backsteppingW_D hSys ht, backsteppingGamma_self hDenom, sub_self]

/-! ### Algebraic and Integral Inversion Identities -/

/-- Algebraic inversion for $\partial_t u(x, t)$ in terms of $(\partial_t w, \partial_x w, Z)$:
$(1 - c_0^2)\,\partial_t u(x, t) =
(\partial_t w(x, t) - \lambda\gamma(x)Z(t)) - c_0(\partial_x w(x, t) + \gamma'(x)Z(t))$. -/
theorem deriv_u_t_eq_of_backsteppingW {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 ≤ t) :
    (1 - c₀ ^ 2) * deriv (fun s ↦ u x s) t =
      (deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u x s) t -
        (-D * KBar) * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t) -
      c₀ * (deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) x +
        deriv (backsteppingGamma D c₀ KBar) x * backsteppingZ D c₀ ϑ u t) := by
  rw [deriv_backsteppingW_t hSys hSmooth hx ht, deriv_backsteppingW_x D c₀ KBar ϑ hSmooth x t]
  ring

/-- Divided algebraic inversion for $\partial_t u(x, t)$ when $c_0 \neq \pm 1$. -/
theorem deriv_u_t_eq_div_of_backsteppingW {D c₀ KBar : ℝ} (hc1 : c₀ ≠ 1) (hcm1 : c₀ ≠ -1)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun s ↦ u x s) t =
      ((deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u x s) t -
        (-D * KBar) * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t) -
      c₀ * (deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) x +
        deriv (backsteppingGamma D c₀ KBar) x * backsteppingZ D c₀ ϑ u t)) / (1 - c₀ ^ 2) := by
  have hne : 1 - c₀ ^ 2 ≠ 0 := by
    intro h0
    have hsq : c₀ ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hc1 rfl
    · exact hcm1 rfl
  rw [← deriv_u_t_eq_of_backsteppingW hSys hSmooth hx ht, mul_div_cancel_left₀ _ hne]

/-- Algebraic inversion for $\partial_x u(x, t)$ in terms of $(\partial_x w, \partial_t w, Z)$:
$(1 - c_0^2)\,\partial_x u(x, t) =
(\partial_x w(x, t) + \gamma'(x)Z(t)) - c_0(\partial_t w(x, t) - \lambda\gamma(x)Z(t))$. -/
theorem deriv_u_x_eq_of_backsteppingW {D c₀ KBar : ℝ}
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 ≤ t) :
    (1 - c₀ ^ 2) * deriv (fun z ↦ u z t) x =
      (deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) x +
        deriv (backsteppingGamma D c₀ KBar) x * backsteppingZ D c₀ ϑ u t) -
      c₀ * (deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u x s) t -
        (-D * KBar) * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t) := by
  rw [deriv_backsteppingW_t hSys hSmooth hx ht, deriv_backsteppingW_x D c₀ KBar ϑ hSmooth x t]
  ring

/-- Divided algebraic inversion for $\partial_x u(x, t)$ when $c_0 \neq \pm 1$. -/
theorem deriv_u_x_eq_div_of_backsteppingW {D c₀ KBar : ℝ} (hc1 : c₀ ≠ 1) (hcm1 : c₀ ≠ -1)
    {ϑ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u))
    (hSmooth : ContDiff ℝ 2 (Function.uncurry u))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) {t : ℝ} (ht : 0 ≤ t) :
    deriv (fun z ↦ u z t) x =
      ((deriv (fun z ↦ backsteppingW D c₀ KBar ϑ u z t) x +
        deriv (backsteppingGamma D c₀ KBar) x * backsteppingZ D c₀ ϑ u t) -
      c₀ * (deriv (fun s ↦ backsteppingW D c₀ KBar ϑ u x s) t -
        (-D * KBar) * backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t)) /
      (1 - c₀ ^ 2) := by
  have hne : 1 - c₀ ^ 2 ≠ 0 := by
    intro h0
    have hsq : c₀ ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hc1 rfl
    · exact hcm1 rfl
  rw [← deriv_u_x_eq_of_backsteppingW hSys hSmooth hx ht, mul_div_cancel_left₀ _ hne]

/-- Direct inversion recovering $u(x, t)$ from $w(x, t)$, $Z(t)$, and
$\int_0^x \partial_t u(y, t)\,dy$ (`\eqref{eq:36}`). -/
theorem u_eq_of_backsteppingW (D c₀ KBar : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    u x t = backsteppingW D c₀ KBar ϑ u x t +
      backsteppingGamma D c₀ KBar x * backsteppingZ D c₀ ϑ u t -
      c₀ * ∫ y in (0 : ℝ)..x, deriv (fun s ↦ u y s) t := by
  rw [backsteppingW_apply]
  ring

/-- Direct inversion recovering $\vartheta(t)$ from $Z(t)$, $\int_0^D u(y, t)\,dy$, and
$\int_0^D g(y)\partial_t u(y, t)\,dy$ (`\eqref{eq:31}`). -/
theorem vartheta_eq_of_backsteppingZ (D c₀ : ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    ϑ t = backsteppingZ D c₀ ϑ u t +
      deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u y t) -
      ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t := by
  rw [backsteppingZ_apply]
  ring

end

end Papers.arxiv_2601_02607
