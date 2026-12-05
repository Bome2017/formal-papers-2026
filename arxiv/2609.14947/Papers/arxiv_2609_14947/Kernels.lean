module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "The Heavy Chain PDE:
   Rapid Stabilization by Backstepping", arXiv:2609.14947 (v1),
   https://arxiv.org/abs/2609.14947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_14947.Defs
public import Papers.arxiv_2609_14947.KernelSeries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical Volterra Backstepping Kernels: PDE Verification and Uniqueness

Constructs the physical Volterra kernels $K^{\xi\xi}, K^{\xi\eta}, K^{\eta\xi}, K^{\eta\eta}$
\eqref{eq:Kseries} from the scaled power-series kernels of `KernelSeries`, establishes $C^1$
regularity on $(0, \infty)^2$, the PDE system \eqref{eq:Ksystem}--\eqref{eq:Kdiag}, the
square-root bound \eqref{eq:Kbound}, leading asymptotics \eqref{eq:Kleadb}, diagonal cancellation
and constancy (Lemma~\ref{lem:cancel}, \eqref{eq:diagconst}), and kernel well-posedness with
repaired weighted-energy uniqueness (Theorem~\ref{prop:existence}).

## Main declarations

- `kernelXX`, `kernelXY`, `kernelYX`, `kernelYY`: physical kernels \eqref{eq:Kseries}, symmetries
  \eqref{eq:symmlam}--\eqref{eq:symm}, `C^1` regularity `kernel_contDiffOn`, PDE system
  `kernel_pde_xx`--`kernel_pde_yy` \eqref{eq:Ksystem}, diagonal data \eqref{eq:Kdiag}, bound
  `kernel_abs_le_sqrt` \eqref{eq:Kbound}, and leading behavior `kernel_leading_asymptotics`
  \eqref{eq:Kleadb}.
- `diagonal_rhs_cancel_xx`, `diagonal_rhs_cancel_yy`, `diagonal_const_of_pde`,
  `kernelXX_diag`, `kernelYY_diag`: Lemma~\ref{lem:cancel} (\eqref{eq:cancelcalc},
  \eqref{eq:diagconst}).
- `scaled_kernel_unique`, `physical_kernel_unique`, `kernel_well_posedness`:
  Theorem~\ref{prop:existence} (existence, \eqref{eq:Kbound}, and repaired weighted-energy
  uniqueness in both scaled and physical coordinates for all $\lambda \in \mathbb{R}$).
- `errata_weighted_energy_ode_counterexample`: counterexample $y(z) = z^2$ to the unrescaled
  differential inequality $z y'(z) \le (1 + \cosh 2z) y(z)$ with $y(0) = 0$.

## Source correspondence

- `\label{eq:Kseries}`, `\label{eq:Kleadb}`, `\label{eq:Kbound}`: `kernelXX`--`kernelYY`,
  `kernel_abs_le_sqrt`, `kernel_leading_asymptotics`.
- `\label{eq:Ksystem}` (`\label{eq:Kxx}`--`\label{eq:Kdiag}`): `kernel_pde_xx`--`kernel_pde_yy`,
  `kernelXY_diag`, `kernelYX_diag`.
- `\label{lem:cancel}`, `\label{eq:diagconst}`, `\label{eq:cancelcalc}`:
  `diagonal_rhs_cancel_xx`, `diagonal_rhs_cancel_yy`, `diagonal_const_of_pde`, `kernelXX_diag`,
  `kernelYY_diag`.
- `\label{prop:existence}`, `\label{eq:Edef}`, `\label{eq:Egron}`: `scaled_kernel_unique`,
  `physical_kernel_unique`, `kernel_well_posedness`.
- `\label{eq:symmlam}`, `\label{eq:symm}`: `kernelYY_eq_kernelXX_neg`,
  `kernelYX_eq_kernelXY_neg`, `kernelXY_eq_neg_scaledKXX_neg`.

## Formalization notes

In `arXiv:2609.14947v1` (`chain05.tex`, `\label{eq:Egron}`), the weighted energy inequality
obtained from the scaled PDE has $z E'(z)$ (not $E'(z)$) on the left-hand side, and $z y'(z) \le
(1 + \cosh 2z) y(z)$ with $y(0) = 0$ admits nonzero solutions such as $y(z) = z^2$ (verified in
`errata_weighted_energy_ode_counterexample`). Uniqueness is established here via the rescaled
energy $\tilde{E}(z) = E(z) / z^2$ (and directly on physical kernels via $\tilde{E}(\hat{x})$).
-/

public section

noncomputable section

open Polynomial Real MeasureTheory Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2609_14947

/-! ### Section 1: Physical Kernels, PDE Verification, Bounds, and Leading Behavior -/

/-- Physical Volterra kernel $K^{\xi\xi}_\lambda(\hat{x}, \hat{y}) =
\frac{\sqrt{\hat{y}/\hat{x}}}{\hat{x}} k^{\xi\xi}(\lambda \hat{x}, \hat{y}/\hat{x})$
of \eqref{eq:scaledk} and \eqref{eq:Kseries}. -/
@[expose] def kernelXX (lam xh yh : ℝ) : ℝ :=
  if 0 < xh ∧ 0 ≤ yh then Real.sqrt (yh / xh) / xh * scaledKXX (lam * xh) (yh / xh) else 0
/-- Physical Volterra kernel $K^{\xi\eta}_\lambda(\hat{x}, \hat{y})$. -/
@[expose] def kernelXY (lam xh yh : ℝ) : ℝ :=
  if 0 < xh ∧ 0 ≤ yh then Real.sqrt (yh / xh) / xh * scaledKXY (lam * xh) (yh / xh) else 0
/-- Physical Volterra kernel $K^{\eta\xi}_\lambda(\hat{x}, \hat{y})$. -/
@[expose] def kernelYX (lam xh yh : ℝ) : ℝ :=
  if 0 < xh ∧ 0 ≤ yh then Real.sqrt (yh / xh) / xh * scaledKYX (lam * xh) (yh / xh) else 0
/-- Physical Volterra kernel $K^{\eta\eta}_\lambda(\hat{x}, \hat{y})$. -/
@[expose] def kernelYY (lam xh yh : ℝ) : ℝ :=
  if 0 < xh ∧ 0 ≤ yh then Real.sqrt (yh / xh) / xh * scaledKYY (lam * xh) (yh / xh) else 0

/-- Power-series representation \eqref{eq:Kseries} for $K^{\xi\xi}_\lambda(\hat{x}, \hat{y})$. -/
theorem kernelXX_eq_series (lam : ℝ) {xh yh : ℝ} (hxh : 0 < xh) (hyh : 0 ≤ yh) :
    kernelXX lam xh yh = Real.sqrt (yh / xh) *
      ∑' n : ℕ, lam ^ (n + 1) * xh ^ n * (polyA (n + 1)).eval (yh / xh) := by
  rw [kernelXX, ite_eq_left ⟨hxh, hyh⟩, scaledKXX_def,
    (summable_scaled_terms (lam * xh) (yh / xh)).1.of_norm.tsum_eq_zero_add,
    polyA_zero, Polynomial.eval_zero, mul_zero, zero_add, div_mul_eq_mul_div, mul_div_assoc,
    ← tsum_div_const]
  congr 1; congr 1; ext n; rw [mul_pow, pow_succ]; field_simp [hxh.ne']; ring

/-- Symmetry $K^{\eta\eta}_\lambda = K^{\xi\xi}_{-\lambda}$ of \eqref{eq:symmlam}. -/
theorem kernelYY_eq_kernelXX_neg (lam xh yh : ℝ) :
    kernelYY lam xh yh = kernelXX (-lam) xh yh := by
  simp only [kernelYY, kernelXX, scaledKYY_eq_scaledKXX_neg, neg_mul]

/-- Symmetry $K^{\eta\xi}_\lambda = K^{\xi\eta}_{-\lambda}$ of \eqref{eq:symmlam}. -/
theorem kernelYX_eq_kernelXY_neg (lam xh yh : ℝ) :
    kernelYX lam xh yh = kernelXY (-lam) xh yh := by
  simp only [kernelYX, kernelXY, scaledKYX_eq_scaledKXY_neg, neg_mul]

/-- Scalar reflection formula \eqref{eq:symm}:
$K^{\xi\eta}_\lambda(\hat{x}, \hat{y}) = -\frac{\sqrt{\sigma}}{\hat{x}} a(\lambda\hat{x},
-\sigma)$. -/
theorem kernelXY_eq_neg_scaledKXX_neg (lam : ℝ) {xh yh : ℝ} (hxh : 0 < xh) (hyh : 0 ≤ yh) :
    kernelXY lam xh yh = -(Real.sqrt (yh / xh) / xh * scaledKXX (lam * xh) (-(yh / xh))) := by
  rw [kernelXY, ite_eq_left ⟨hxh, hyh⟩, scaledKXY_eq_neg_scaledKXX, mul_neg]

/-- All four physical kernels vanish identically when $\lambda = 0$. -/
theorem kernel_zero_lam (xh yh : ℝ) : kernelXX 0 xh yh = 0 ∧ kernelXY 0 xh yh = 0 ∧
    kernelYX 0 xh yh = 0 ∧ kernelYY 0 xh yh = 0 := by
  simp [kernelXX, kernelXY, kernelYX, kernelYY, scaledK_zero_left]

/-- All four physical kernels are $C^1$ on the open quadrant $(0, \infty) \times (0, \infty)$
(and hence on the triangle $0 < \hat{y} < \hat{x} < 2$). -/
theorem kernel_contDiffOn (lam : ℝ) :
    let Ω : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
    ContDiffOn ℝ 1 (Function.uncurry (kernelXX lam)) Ω ∧
    ContDiffOn ℝ 1 (Function.uncurry (kernelXY lam)) Ω ∧
    ContDiffOn ℝ 1 (Function.uncurry (kernelYX lam)) Ω ∧
    ContDiffOn ℝ 1 (Function.uncurry (kernelYY lam)) Ω := by
  intro Ω
  have mk : ∀ (sk K : ℝ → ℝ → ℝ), ContDiff ℝ 1 (Function.uncurry sk) →
      (∀ q ∈ Ω, K q.1 q.2 = Real.sqrt (q.2 / q.1) / q.1 * sk (lam * q.1) (q.2 / q.1)) →
      ContDiffOn ℝ 1 (Function.uncurry K) Ω := fun sk K hsk hEq ↦ by
    have hσ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.2 / q.1) Ω :=
      contDiffOn_snd.div contDiffOn_fst fun q hq ↦ hq.1.ne'
    have hpref : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Real.sqrt (q.2 / q.1) / q.1) Ω :=
      (hσ.sqrt fun q hq ↦ (div_pos hq.2 hq.1).ne').div contDiffOn_fst fun q hq ↦ hq.1.ne'
    have harg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (lam * q.1, q.2 / q.1)) Ω :=
      (contDiffOn_const.mul contDiffOn_fst).prodMk hσ
    exact (hpref.mul (hsk.contDiffOn.comp harg (Set.mapsTo_univ _ _))).congr fun q hq ↦ hEq q hq
  exact ⟨mk scaledKXX (kernelXX lam) scaledK_contDiff_one.1
      fun q hq ↦ by rw [kernelXX, ite_eq_left ⟨hq.1, hq.2.le⟩],
    mk scaledKXY (kernelXY lam) scaledK_contDiff_one.2.1
      fun q hq ↦ by rw [kernelXY, ite_eq_left ⟨hq.1, hq.2.le⟩],
    mk scaledKYX (kernelYX lam) scaledK_contDiff_one.2.2.1
      fun q hq ↦ by rw [kernelYX, ite_eq_left ⟨hq.1, hq.2.le⟩],
    mk scaledKYY (kernelYY lam) scaledK_contDiff_one.2.2.2
      fun q hq ↦ by rw [kernelYY, ite_eq_left ⟨hq.1, hq.2.le⟩]⟩

private lemma hasDerivAt_physical_x_y (lam : ℝ) (sk K : ℝ → ℝ → ℝ)
    (hK : ∀ xh yh, 0 < xh → 0 < yh →
      K xh yh = Real.sqrt (yh / xh) / xh * sk (lam * xh) (yh / xh))
    {xh yh kz kσ : ℝ} (hxh : 0 < xh) (hyh : 0 < yh)
    (hkz : HasDerivAt (fun w ↦ sk w (yh / xh)) kz (lam * xh))
    (hkσ : HasDerivAt (fun s ↦ sk (lam * xh) s) kσ (yh / xh))
    (hcd : ContDiff ℝ 1 (Function.uncurry sk)) :
    let σ := yh / xh
    HasDerivAt (fun x ↦ K x yh)
      (Real.sqrt σ / xh ^ 2 * (-3 / 2 * sk (lam * xh) σ + (lam * xh) * kz - σ * kσ)) xh ∧
    HasDerivAt (fun y ↦ K xh y)
      (Real.sqrt σ / xh ^ 2 * (1 / (2 * σ) * sk (lam * xh) σ + kσ)) yh := by
  intro σ
  have hσ_pos : 0 < σ := div_pos hyh hxh
  have hsqrt_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ_pos
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ_pos.le
  have hf_sk : HasFDerivAt (Function.uncurry sk)
      (kz • ContinuousLinearMap.fst ℝ ℝ ℝ + kσ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (lam * xh, σ) := by
    have hfd : HasFDerivAt (fun q : ℝ × ℝ ↦ sk q.1 q.2)
        (fderiv ℝ (Function.uncurry sk) (lam * xh, σ)) (lam * xh, σ) :=
      ((hcd.differentiable (by simp)).differentiableAt (x := (lam * xh, σ))).hasFDerivAt
    have h1 := hfd.comp_hasDerivAt (lam * xh)
      ((hasDerivAt_id' (lam * xh)).prodMk (hasDerivAt_const (lam * xh) σ))
    have h2 := hfd.comp_hasDerivAt σ ((hasDerivAt_const σ (lam * xh)).prodMk (hasDerivAt_id' σ))
    have hz_eq : fderiv ℝ (Function.uncurry sk) (lam * xh, σ) (1, 0) = kz := by
      simpa using h1.unique hkz
    have hσ_eq : fderiv ℝ (Function.uncurry sk) (lam * xh, σ) (0, 1) = kσ := by
      simpa using h2.unique hkσ
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
    have huv : (u, v) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [huv, map_add, map_smul, map_smul, hz_eq, hσ_eq]
    simp; ring
  constructor
  · have hσ_x : HasDerivAt (fun x : ℝ ↦ yh / x) (-(yh / xh ^ 2)) xh :=
      ((hasDerivAt_inv hxh.ne').const_mul yh).congr_deriv (by ring)
    have harg : HasDerivAt (fun x ↦ (lam * x, yh / x)) (lam, -(yh / xh ^ 2)) xh :=
      ((hasDerivAt_id' xh).const_mul lam |>.congr_deriv (by ring)).prodMk hσ_x
    have hcomp_sk : HasDerivAt (fun x ↦ sk (lam * x) (yh / x))
        (lam * kz - (yh / xh ^ 2) * kσ) xh := by
      refine (hf_sk.comp_hasDerivAt xh harg).congr_deriv ?_
      simp [smul_eq_mul]; ring
    have hsqrt_x : HasDerivAt (fun x : ℝ ↦ Real.sqrt (yh / x))
        (-(yh / xh ^ 2) / (2 * Real.sqrt σ)) xh :=
      ((Real.hasDerivAt_sqrt hσ_pos.ne').comp xh hσ_x).congr_deriv (by ring)
    have hpref_x : HasDerivAt (fun x : ℝ ↦ Real.sqrt (yh / x) / x)
        (-3 / 2 * (Real.sqrt σ / xh ^ 2)) xh := by
      refine (hsqrt_x.div (hasDerivAt_id' xh) hxh.ne').congr_deriv ?_
      change (-(yh / xh ^ 2) / (2 * Real.sqrt σ) * xh - Real.sqrt σ * 1) / xh ^ 2 =
        -3 / 2 * (Real.sqrt σ / xh ^ 2)
      field_simp [hxh.ne', hsqrt_pos.ne']; rw [hsq]; dsimp [σ]; field_simp [hxh.ne']; ring
    have hcongr : (fun x ↦ K x yh) =ᶠ[𝓝 xh]
        (fun x ↦ Real.sqrt (yh / x) / x * sk (lam * x) (yh / x)) := by
      filter_upwards [eventually_gt_nhds hxh] with x hx; exact hK x yh hx hyh
    refine ((hpref_x.mul hcomp_sk).congr_of_eventuallyEq hcongr).congr_deriv ?_
    dsimp [σ]; field_simp [hxh.ne']; ring
  · have hσ_y : HasDerivAt (fun y : ℝ ↦ y / xh) (1 / xh) yh :=
      ((hasDerivAt_id' yh).div_const xh).congr_deriv (by ring)
    have hsqrt_y : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y / xh)) (1 / (2 * xh * Real.sqrt σ)) yh :=
      ((Real.hasDerivAt_sqrt hσ_pos.ne').comp yh hσ_y).congr_deriv (by ring)
    have hpref_y : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y / xh) / xh)
        (Real.sqrt σ / xh ^ 2 * (1 / (2 * σ))) yh := by
      refine (hsqrt_y.div_const xh).congr_deriv ?_
      field_simp [hxh.ne', hσ_pos.ne', hsqrt_pos.ne']; rw [hsq]
    have hsk_y : HasDerivAt (fun y : ℝ ↦ sk (lam * xh) (y / xh)) (kσ / xh) yh :=
      (hkσ.comp yh hσ_y).congr_deriv (by ring)
    have hcongr : (fun y ↦ K xh y) =ᶠ[𝓝 yh]
        (fun y ↦ Real.sqrt (y / xh) / xh * sk (lam * xh) (y / xh)) := by
      filter_upwards [eventually_gt_nhds hyh] with y hy; exact hK xh y hxh hy
    refine ((hpref_y.mul hsk_y).congr_of_eventuallyEq hcongr).congr_deriv ?_
    field_simp [hxh.ne', hσ_pos.ne']; ring

/-- First PDE \eqref{eq:Kxx}: $K^{\xi\xi}_{\hat{x}} + K^{\xi\xi}_{\hat{y}} =
-\frac{1}{2\hat{y}} K^{\xi\eta} - \frac{e^{-2\lambda\hat{x}}}{2\hat{x}} K^{\eta\xi}$. -/
theorem kernel_pde_xx (lam : ℝ) {xh yh : ℝ} (hxh : 0 < xh) (hyh : 0 < yh) :
    deriv (fun x ↦ kernelXX lam x yh) xh + deriv (fun y ↦ kernelXX lam xh y) yh =
      -(1 / (2 * yh)) * kernelXY lam xh yh -
        (Real.exp (-2 * lam * xh) / (2 * xh)) * kernelYX lam xh yh := by
  have hσ_pos : 0 < yh / xh := div_pos hyh hxh
  have hd := hasDerivAt_physical_x_y lam scaledKXX (kernelXX lam)
    (fun x y hx hy ↦ by rw [kernelXX, ite_eq_left ⟨hx, hy.le⟩]) hxh hyh
    (hasDerivAt_scaledKXX_z (lam * xh) (yh / xh))
    (hasDerivAt_scaledKXX_sigma (lam * xh) (yh / xh)) scaledK_contDiff_one.1
  rw [hd.1.deriv, hd.2.deriv, kernelXY, kernelYX, ite_eq_left ⟨hxh, hyh.le⟩,
    ite_eq_left ⟨hxh, hyh.le⟩]
  have hpde := (scaledK_pde (lam * xh) (yh / xh) hσ_pos.ne').1
  rw [show -2 * (lam * xh) = -2 * lam * xh by ring] at hpde
  set dz := ∑' n : ℕ, (n : ℝ) * (lam * xh) ^ (n - 1) * (polyA n).eval (yh / xh)
  set ds := ∑' n : ℕ, (lam * xh) ^ n * (polyA n).derivative.eval (yh / xh)
  set sxx := scaledKXX (lam * xh) (yh / xh); set sxy := scaledKXY (lam * xh) (yh / xh)
  set syx := scaledKYX (lam * xh) (yh / xh); set rt := Real.sqrt (yh / xh)
  have hmul : rt * ((1 - yh / xh) * ds + (lam * xh) * dz - (3 / 2 : ℝ) * sxx +
      (sxx + sxy) / (2 * (yh / xh)) + (Real.exp (-2 * lam * xh) / 2) * syx) = 0 := by
    rw [hpde, mul_zero]
  field_simp [hxh.ne', hyh.ne', hσ_pos.ne'] at hmul ⊢; linear_combination hmul

/-- Second PDE \eqref{eq:Kxy}: $K^{\xi\eta}_{\hat{x}} - K^{\xi\eta}_{\hat{y}} =
\frac{1}{2\hat{y}} K^{\xi\xi} - \frac{e^{-2\lambda\hat{x}}}{2\hat{x}} K^{\eta\eta}$. -/
theorem kernel_pde_xy (lam : ℝ) {xh yh : ℝ} (hxh : 0 < xh) (hyh : 0 < yh) :
    deriv (fun x ↦ kernelXY lam x yh) xh - deriv (fun y ↦ kernelXY lam xh y) yh =
      (1 / (2 * yh)) * kernelXX lam xh yh -
        (Real.exp (-2 * lam * xh) / (2 * xh)) * kernelYY lam xh yh := by
  have hσ_pos : 0 < yh / xh := div_pos hyh hxh
  have hd := hasDerivAt_physical_x_y lam scaledKXY (kernelXY lam)
    (fun x y hx hy ↦ by rw [kernelXY, ite_eq_left ⟨hx, hy.le⟩]) hxh hyh
    (hasDerivAt_scaledKXY_z (lam * xh) (yh / xh))
    (hasDerivAt_scaledKXY_sigma (lam * xh) (yh / xh)) scaledK_contDiff_one.2.1
  rw [hd.1.deriv, hd.2.deriv, kernelXX, kernelYY, ite_eq_left ⟨hxh, hyh.le⟩,
    ite_eq_left ⟨hxh, hyh.le⟩]
  have hpde := (scaledK_pde (lam * xh) (yh / xh) hσ_pos.ne').2.1
  rw [show -2 * (lam * xh) = -2 * lam * xh by ring] at hpde
  set dz := ∑' n : ℕ, (n : ℝ) * (lam * xh) ^ (n - 1) * (polyB n).eval (yh / xh)
  set ds := ∑' n : ℕ, (lam * xh) ^ n * (polyB n).derivative.eval (yh / xh)
  set sxx := scaledKXX (lam * xh) (yh / xh); set sxy := scaledKXY (lam * xh) (yh / xh)
  set syy := scaledKYY (lam * xh) (yh / xh); set rt := Real.sqrt (yh / xh)
  have hmul : rt * (-(1 + yh / xh) * ds + (lam * xh) * dz - (3 / 2 : ℝ) * sxy -
      (sxx + sxy) / (2 * (yh / xh)) + (Real.exp (-2 * lam * xh) / 2) * syy) = 0 := by
    rw [hpde, mul_zero]
  field_simp [hxh.ne', hyh.ne', hσ_pos.ne'] at hmul ⊢; linear_combination hmul

/-- Third PDE \eqref{eq:Kyx}: $K^{\eta\xi}_{\hat{x}} - K^{\eta\xi}_{\hat{y}} =
\frac{1}{2\hat{y}} K^{\eta\eta} - \frac{e^{2\lambda\hat{x}}}{2\hat{x}} K^{\xi\xi}$. -/
theorem kernel_pde_yx (lam : ℝ) {xh yh : ℝ} (hxh : 0 < xh) (hyh : 0 < yh) :
    deriv (fun x ↦ kernelYX lam x yh) xh - deriv (fun y ↦ kernelYX lam xh y) yh =
      (1 / (2 * yh)) * kernelYY lam xh yh -
        (Real.exp (2 * lam * xh) / (2 * xh)) * kernelXX lam xh yh := by
  simpa [kernelYX_eq_kernelXY_neg, kernelYY_eq_kernelXX_neg] using kernel_pde_xy (-lam) hxh hyh

/-- Fourth PDE \eqref{eq:Kyy}: $K^{\eta\eta}_{\hat{x}} + K^{\eta\eta}_{\hat{y}} =
-\frac{1}{2\hat{y}} K^{\eta\xi} - \frac{e^{2\lambda\hat{x}}}{2\hat{x}} K^{\xi\eta}$. -/
theorem kernel_pde_yy (lam : ℝ) {xh yh : ℝ} (hxh : 0 < xh) (hyh : 0 < yh) :
    deriv (fun x ↦ kernelYY lam x yh) xh + deriv (fun y ↦ kernelYY lam xh y) yh =
      -(1 / (2 * yh)) * kernelYX lam xh yh -
        (Real.exp (2 * lam * xh) / (2 * xh)) * kernelXY lam xh yh := by
  simpa [kernelYY_eq_kernelXX_neg, kernelYX_eq_kernelXY_neg] using kernel_pde_xx (-lam) hxh hyh

/-- Diagonal data \eqref{eq:Kdiag}: $K^{\xi\eta}_\lambda(\hat{x}, \hat{x}) =
(e^{-2\lambda\hat{x}} - 1) / (4\hat{x})$. -/
theorem kernelXY_diag (lam : ℝ) {xh : ℝ} (hxh : 0 < xh) :
    kernelXY lam xh xh = (Real.exp (-2 * lam * xh) - 1) / (4 * xh) := by
  rw [kernelXY, ite_eq_left ⟨hxh, hxh.le⟩, div_self hxh.ne', Real.sqrt_one,
    (scaledK_eval_one (lam * xh)).2.1, show -2 * (lam * xh) = -2 * lam * xh by ring]; ring

/-- Diagonal data \eqref{eq:Kdiag} for $K^{\eta\xi}$:
$K^{\eta\xi}_\lambda(\hat{x}, \hat{x}) = (e^{2\lambda\hat{x}} - 1) / (4\hat{x})$. -/
theorem kernelYX_diag (lam : ℝ) {xh : ℝ} (hxh : 0 < xh) :
    kernelYX lam xh xh = (Real.exp (2 * lam * xh) - 1) / (4 * xh) := by
  rw [kernelYX_eq_kernelXY_neg, kernelXY_diag (-lam) hxh]; ring_nf

/-- Bound \eqref{eq:Kbound}: for every $\lambda \in \mathbb{R}$, there exists $C_\lambda > 0$
such that on $0 < \hat{x} \le 2$, $0 \le \hat{y} \le \hat{x}$,
$|K^{\xi\xi}| + |K^{\xi\eta}| + |K^{\eta\xi}| + |K^{\eta\eta}| \le C_\lambda
\sqrt{\hat{y}/\hat{x}}$. -/
theorem kernel_abs_le_sqrt (lam : ℝ) :
    ∃ C > 0, ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
      |kernelXX lam xh yh| + |kernelXY lam xh yh| +
        |kernelYX lam xh yh| + |kernelYY lam xh yh| ≤ C * Real.sqrt (yh / xh) := by
  let R : ℝ := 2 * max (2 * |lam|) 1 * Real.exp 1; have hR_pos : 0 < R := by positivity
  obtain ⟨C0, hC0_pos, hC0⟩ := polyABCD_rapid_decay_on_Icc (S := 1) hR_pos
  have hs2 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) :=
    (summable_pow_mul_half_pow 2).comp_injective Nat.succ_injective
  let S2 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)
  have hS2_nonneg : 0 ≤ S2 := tsum_nonneg fun m ↦ by positivity
  refine ⟨8 * C0 * |lam| * (Real.exp 1 / R) * S2 + 1, by positivity,
    fun xh yh hxh _ hyh hyx ↦ ?_⟩
  let σ := yh / xh
  have hσ_le1 : |σ| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hyh hxh.le)]; exact (div_le_one hxh).mpr hyx
  have hratio : |lam * xh| * (Real.exp 1 / R) ≤ 1 / 2 := by
    have hZ : |lam * xh| ≤ max (2 * |lam|) 1 := by
      rw [abs_mul, abs_of_pos hxh]
      exact (by nlinarith [abs_nonneg lam] : |lam| * xh ≤ 2 * |lam|).trans (le_max_left _ _)
    have hmax_pos : 0 < max (2 * |lam|) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc |lam * xh| * (Real.exp 1 / R)
        ≤ max (2 * |lam|) 1 * (Real.exp 1 / R) := mul_le_mul_of_nonneg_right hZ (by positivity)
      _ = 1 / 2 := by dsimp [R]; field_simp [hmax_pos.ne', (Real.exp_pos 1).ne']
  have hcomp : ∀ (p : ℕ → ℝ[X]), p 0 = 0 →
      (∀ n, 1 ≤ n → |(p n).eval σ| ≤ C0 * (n : ℝ) ^ 2 * (Real.exp 1 / R) ^ n) →
      |Real.sqrt σ / xh * (∑' n : ℕ, (lam * xh) ^ n * (p n).eval σ)| ≤
        2 * C0 * |lam| * (Real.exp 1 / R) * S2 * Real.sqrt σ := fun p hp0 hp ↦ by
    have hterm_bnd : ∀ m : ℕ, |(lam * xh) ^ m * (p (m + 1)).eval σ| ≤ 2 * C0 * (Real.exp 1 / R) *
        (((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) := fun m ↦ by
      rw [abs_mul, abs_pow]
      calc |lam * xh| ^ m * |(p (m + 1)).eval σ|
          ≤ |lam * xh| ^ m * (C0 * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.exp 1 / R) ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left (hp (m + 1) (Nat.succ_pos m)) (by positivity)
        _ = C0 * (Real.exp 1 / R) * ((m + 1 : ℕ) : ℝ) ^ 2 *
              (|lam * xh| * (Real.exp 1 / R)) ^ m := by rw [pow_succ', mul_pow]; ring
        _ ≤ C0 * (Real.exp 1 / R) * ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio m) (by positivity)
        _ = 2 * C0 * (Real.exp 1 / R) * (((m + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m + 1)) := by
            rw [pow_succ]; ring
    have hsum_m : Summable (fun m : ℕ ↦ ‖(lam * xh) ^ m * (p (m + 1)).eval σ‖) :=
      Summable.of_norm_bounded (hs2.mul_left (2 * C0 * (Real.exp 1 / R))) fun m ↦ by
        rw [norm_norm, Real.norm_eq_abs]; exact hterm_bnd m
    have hsum_n : Summable (fun n : ℕ ↦ (lam * xh) ^ n * (p n).eval σ) := by
      rw [← summable_nat_add_iff 1]
      exact (hsum_m.of_norm.mul_left (lam * xh)).congr fun m ↦ by rw [pow_succ]; ring
    have hfact : Real.sqrt σ / xh * (∑' n : ℕ, (lam * xh) ^ n * (p n).eval σ) =
        Real.sqrt σ * lam * ∑' m : ℕ, (lam * xh) ^ m * (p (m + 1)).eval σ := by
      rw [hsum_n.tsum_eq_zero_add, hp0, Polynomial.eval_zero, mul_zero, zero_add]
      simp_rw [show ∀ m : ℕ, (lam * xh) ^ (m + 1) * (p (m + 1)).eval σ =
          (lam * xh) * ((lam * xh) ^ m * (p (m + 1)).eval σ) from fun m ↦ by rw [pow_succ]; ring,
        tsum_mul_left]; field_simp [hxh.ne']
    rw [hfact, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have htsum_bnd : |∑' m : ℕ, (lam * xh) ^ m * (p (m + 1)).eval σ| ≤
        2 * C0 * (Real.exp 1 / R) * S2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hsum_m).trans ((hsum_m.tsum_le_tsum
        (fun m ↦ by simpa [Real.norm_eq_abs] using hterm_bnd m)
        (hs2.mul_left _)).trans_eq tsum_mul_left)
    exact (mul_le_mul_of_nonneg_left htsum_bnd (by positivity)).trans_eq (by ring)
  have hA := hcomp polyA polyA_zero fun n hn ↦ (hC0 n hn σ hσ_le1).1
  have hB := hcomp polyB polyB_zero fun n hn ↦ (hC0 n hn σ hσ_le1).2.1
  have hC := hcomp polyC polyC_zero fun n hn ↦ (hC0 n hn σ hσ_le1).2.2.1
  have hD := hcomp polyD polyD_zero fun n hn ↦ (hC0 n hn σ hσ_le1).2.2.2.1
  rw [kernelXX, kernelXY, kernelYX, kernelYY, ite_eq_left ⟨hxh, hyh⟩,
    ite_eq_left ⟨hxh, hyh⟩, ite_eq_left ⟨hxh, hyh⟩, ite_eq_left ⟨hxh, hyh⟩,
    scaledKXX_def, scaledKXY_def, scaledKYX_def, scaledKYY_def]
  dsimp [σ] at hA hB hC hD; linarith [Real.sqrt_nonneg (yh / xh)]

/-! ### Section 2: Lemma 4 (Diagonal Cancellation and Constancy) and Leading Asymptotics -/

/-- Algebraic cancellation \eqref{eq:cancelcalc} on the diagonal $\hat{y} = \hat{x}$ for the
right-hand side of \eqref{eq:Kxx}. -/
theorem diagonal_rhs_cancel_xx (lam : ℝ) {xh : ℝ} (_hxh : xh ≠ 0) :
    -(1 / (2 * xh)) * ((Real.exp (-2 * lam * xh) - 1) / (4 * xh)) -
      (Real.exp (-2 * lam * xh) / (2 * xh)) * ((Real.exp (2 * lam * xh) - 1) / (4 * xh)) = 0 := by
  have hexp : Real.exp (-2 * lam * xh) * Real.exp (2 * lam * xh) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [neg_mul, div_mul_div_comm, div_mul_div_comm,
    show -(1 * (Real.exp (-2 * lam * xh) - 1) / (2 * xh * (4 * xh))) -
        Real.exp (-2 * lam * xh) * (Real.exp (2 * lam * xh) - 1) / (2 * xh * (4 * xh)) =
      (1 - Real.exp (-2 * lam * xh) * Real.exp (2 * lam * xh)) / (2 * xh * (4 * xh)) by ring,
    hexp, sub_self, zero_div]

/-- Algebraic cancellation on the diagonal $\hat{y} = \hat{x}$ for the right-hand side of
\eqref{eq:Kyy}. -/
theorem diagonal_rhs_cancel_yy (lam : ℝ) {xh : ℝ} (hxh : xh ≠ 0) :
    -(1 / (2 * xh)) * ((Real.exp (2 * lam * xh) - 1) / (4 * xh)) -
      (Real.exp (2 * lam * xh) / (2 * xh)) * ((Real.exp (-2 * lam * xh) - 1) / (4 * xh)) = 0 :=
  by simpa using diagonal_rhs_cancel_xx (-lam) hxh

/-- Diagonal constancy \eqref{eq:diagconst}: $K^{\xi\xi}_\lambda(\hat{x}, \hat{x}) = \lambda/2$
for all $\hat{x} > 0$. -/
theorem kernelXX_diag (lam : ℝ) {xh : ℝ} (hxh : 0 < xh) : kernelXX lam xh xh = lam / 2 := by
  rw [kernelXX, ite_eq_left ⟨hxh, hxh.le⟩, div_self hxh.ne', Real.sqrt_one,
    (scaledK_eval_one (lam * xh)).1]; field_simp [hxh.ne']

/-- Diagonal constancy \eqref{eq:diagconst} for $K^{\eta\eta}$:
$K^{\eta\eta}_\lambda(\hat{x}, \hat{x}) = -\lambda/2$ for all $\hat{x} > 0$. -/
theorem kernelYY_diag (lam : ℝ) {xh : ℝ} (hxh : 0 < xh) : kernelYY lam xh xh = -lam / 2 := by
  rw [kernelYY_eq_kernelXX_neg, kernelXX_diag (-lam) hxh]

/-- Lemma~\ref{lem:cancel} (Diagonal cancellation and constancy): if a $C^1$ solution
$(K^{\xi\xi}, K^{\xi\eta}, K^{\eta\xi}, K^{\eta\eta})$ of \eqref{eq:Kxx} and \eqref{eq:Kyy}
on $(0, 2)^2$ satisfies the diagonal data \eqref{eq:Kdiag}, then $x \mapsto K^{\xi\xi}(x, x)$ and
$x \mapsto K^{\eta\eta}(x, x)$ have identically zero derivative along the diagonal and are
therefore constant on $(0, 2)$. -/
theorem diagonal_const_of_pde (lam : ℝ) {Kxx Kxy Kyx Kyy : ℝ → ℝ → ℝ}
    (hKxx_c1 : ContDiffOn ℝ 1 (Function.uncurry Kxx) (Set.Ioo 0 2 ×ˢ Set.Ioo 0 2))
    (hKyy_c1 : ContDiffOn ℝ 1 (Function.uncurry Kyy) (Set.Ioo 0 2 ×ˢ Set.Ioo 0 2))
    (hdiag_xy : ∀ x ∈ Set.Ioo (0 : ℝ) 2, Kxy x x = (Real.exp (-2 * lam * x) - 1) / (4 * x))
    (hdiag_yx : ∀ x ∈ Set.Ioo (0 : ℝ) 2, Kyx x x = (Real.exp (2 * lam * x) - 1) / (4 * x))
    (hpde_xx : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      deriv (fun u ↦ Kxx u x) x + deriv (fun v ↦ Kxx x v) x =
        -(1 / (2 * x)) * Kxy x x - (Real.exp (-2 * lam * x) / (2 * x)) * Kyx x x)
    (hpde_yy : ∀ x ∈ Set.Ioo (0 : ℝ) 2,
      deriv (fun u ↦ Kyy u x) x + deriv (fun v ↦ Kyy x v) x =
        -(1 / (2 * x)) * Kyx x x - (Real.exp (2 * lam * x) / (2 * x)) * Kxy x x) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt (fun u ↦ Kxx u u) 0 x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt (fun u ↦ Kyy u u) 0 x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 2, ∀ y ∈ Set.Ioo (0 : ℝ) 2, Kxx x x = Kxx y y) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 2, ∀ y ∈ Set.Ioo (0 : ℝ) 2, Kyy x x = Kyy y y) := by
  have hdiag_deriv : ∀ (F : ℝ → ℝ → ℝ),
      ContDiffOn ℝ 1 (Function.uncurry F) (Set.Ioo 0 2 ×ˢ Set.Ioo 0 2) →
      ∀ x ∈ Set.Ioo (0 : ℝ) 2,
        HasDerivAt (fun u ↦ F u u) (deriv (fun u ↦ F u x) x + deriv (fun v ↦ F x v) x) x :=
    fun F hF x hx ↦ by
      have hfd : HasFDerivAt (Function.uncurry F)
          (fderiv ℝ (Function.uncurry F) (x, x)) (x, x) :=
        ((hF.differentiableOn (by simp)).differentiableAt (x := (x, x))
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, hx⟩)).hasFDerivAt
      have h1 := hfd.comp_hasDerivAt x (f := fun u ↦ (u, x))
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x x))
      have h2 := hfd.comp_hasDerivAt x (f := fun v ↦ (x, v))
        ((hasDerivAt_const x x).prodMk (hasDerivAt_id' x))
      have hd := hfd.comp_hasDerivAt x (f := fun u ↦ (u, u))
        ((hasDerivAt_id' x).prodMk (hasDerivAt_id' x))
      refine hd.congr_deriv ?_
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add,
        ← h1.deriv, ← h2.deriv]; rfl
  have hd_xx : ∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt (fun u ↦ Kxx u u) 0 x := fun x hx ↦ by
    have h := hdiag_deriv Kxx hKxx_c1 x hx
    rwa [hpde_xx x hx, hdiag_xy x hx, hdiag_yx x hx, diagonal_rhs_cancel_xx lam hx.1.ne'] at h
  have hd_yy : ∀ x ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt (fun u ↦ Kyy u u) 0 x := fun x hx ↦ by
    have h := hdiag_deriv Kyy hKyy_c1 x hx
    rwa [hpde_yy x hx, hdiag_xy x hx, hdiag_yx x hx, diagonal_rhs_cancel_yy lam hx.1.ne'] at h
  have hconst : ∀ {g : ℝ → ℝ}, (∀ u ∈ Set.Ioo (0 : ℝ) 2, HasDerivAt g 0 u) →
      ∀ x ∈ Set.Ioo (0 : ℝ) 2, ∀ y ∈ Set.Ioo (0 : ℝ) 2, g x = g y := fun hg x hx y hy ↦
    (convex_Ioo (0 : ℝ) 2).is_const_of_fderivWithin_eq_zero
      (fun u hu ↦ (hg u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [fderivWithin_of_isOpen isOpen_Ioo hu, (hg u hu).hasFDerivAt.fderiv]; simp)
      hx hy
  exact ⟨hd_xx, hd_yy, hconst hd_xx, hconst hd_yy⟩

/-- Leading asymptotics \eqref{eq:Kleadb}: on $0 < \hat{x} \le 2$, $0 \le \hat{y} \le \hat{x}$,
$|K^{\xi\xi}(\hat{x}, \hat{y}) - \frac{\lambda}{2}\sqrt{\hat{y}/\hat{x}}| \le C \lambda^2 \hat{x}$
and similarly for $K^{\xi\eta}, K^{\eta\xi}, K^{\eta\eta}$. -/
theorem kernel_leading_asymptotics (lam : ℝ) :
    ∃ C > 0, ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
      |kernelXX lam xh yh - (lam / 2) * Real.sqrt (yh / xh)| ≤ C * lam ^ 2 * xh ∧
      |kernelXY lam xh yh - (-lam / 2) * Real.sqrt (yh / xh)| ≤ C * lam ^ 2 * xh ∧
      |kernelYX lam xh yh - (lam / 2) * Real.sqrt (yh / xh)| ≤ C * lam ^ 2 * xh ∧
      |kernelYY lam xh yh - (-lam / 2) * Real.sqrt (yh / xh)| ≤ C * lam ^ 2 * xh := by
  let R : ℝ := 2 * max (2 * |lam|) 1 * Real.exp 1; have hR_pos : 0 < R := by positivity
  obtain ⟨C0, hC0_pos, hC0⟩ := polyABCD_rapid_decay_on_Icc (S := 1) hR_pos
  have hs2 : Summable (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) := by
    have h := (summable_pow_mul_half_pow 2).comp_injective
      (fun a b (hab : a + 2 = b + 2) ↦ Nat.add_right_cancel hab)
    exact (h.mul_right 4).congr fun m ↦ by rw [Function.comp_apply, pow_add]; ring
  let S2 : ℝ := ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m
  have hS2_nonneg : 0 ≤ S2 := tsum_nonneg fun m ↦ by positivity
  refine ⟨C0 * (Real.exp 1 / R) ^ 2 * S2 + 1, by positivity, fun xh yh hxh _ hyh hyx ↦ ?_⟩
  let σ := yh / xh; have hσ_le1 : σ ≤ 1 := (div_le_one hxh).mpr hyx
  have hσ_abs : |σ| ≤ 1 := by rwa [abs_of_nonneg (div_nonneg hyh hxh.le)]
  have hsqrt_le1 : Real.sqrt σ ≤ 1 := by simpa using Real.sqrt_le_sqrt hσ_le1
  have hratio : |lam * xh| * (Real.exp 1 / R) ≤ 1 / 2 := by
    have hZ : |lam * xh| ≤ max (2 * |lam|) 1 := by
      rw [abs_mul, abs_of_pos hxh]
      exact (by nlinarith [abs_nonneg lam] : |lam| * xh ≤ 2 * |lam|).trans (le_max_left _ _)
    have hmax_pos : 0 < max (2 * |lam|) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc |lam * xh| * (Real.exp 1 / R)
        ≤ max (2 * |lam|) 1 * (Real.exp 1 / R) := mul_le_mul_of_nonneg_right hZ (by positivity)
      _ = 1 / 2 := by dsimp [R]; field_simp [hmax_pos.ne', (Real.exp_pos 1).ne']
  have htail : ∀ (p : ℕ → ℝ[X]) (c1 : ℝ), p 0 = 0 → p 1 = C c1 →
      (∀ n, 1 ≤ n → |(p n).eval σ| ≤ C0 * (n : ℝ) ^ 2 * (Real.exp 1 / R) ^ n) →
      |Real.sqrt σ / xh * (∑' n : ℕ, (lam * xh) ^ n * (p n).eval σ) -
          (c1 * lam) * Real.sqrt σ| ≤ (C0 * (Real.exp 1 / R) ^ 2 * S2 + 1) * lam ^ 2 * xh := by
    intro p c1 hp0 hp1 hp
    have hterm_bnd : ∀ m : ℕ, |(lam * xh) ^ m * (p (m + 2)).eval σ| ≤
        C0 * (Real.exp 1 / R) ^ 2 * (((m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) := fun m ↦ by
      rw [abs_mul, abs_pow]
      calc |lam * xh| ^ m * |(p (m + 2)).eval σ|
          ≤ |lam * xh| ^ m * (C0 * ((m + 2 : ℕ) : ℝ) ^ 2 * (Real.exp 1 / R) ^ (m + 2)) :=
            mul_le_mul_of_nonneg_left (hp (m + 2) (by omega)) (by positivity)
        _ = C0 * (Real.exp 1 / R) ^ 2 * ((m + 2 : ℕ) : ℝ) ^ 2 *
              (|lam * xh| * (Real.exp 1 / R)) ^ m := by rw [pow_add, mul_pow]; ring
        _ ≤ C0 * (Real.exp 1 / R) ^ 2 * ((m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio m) (by positivity)
        _ = C0 * (Real.exp 1 / R) ^ 2 * (((m + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m) := by ring
    have hsum_m : Summable (fun m : ℕ ↦ ‖(lam * xh) ^ m * (p (m + 2)).eval σ‖) :=
      Summable.of_norm_bounded (hs2.mul_left (C0 * (Real.exp 1 / R) ^ 2)) fun m ↦ by
        rw [norm_norm, Real.norm_eq_abs]; exact hterm_bnd m
    have hsum_n : Summable (fun n : ℕ ↦ (lam * xh) ^ n * (p n).eval σ) := by
      rw [← summable_nat_add_iff 2]
      exact (hsum_m.of_norm.mul_left ((lam * xh) ^ 2)).congr fun m ↦ by rw [pow_add]; ring
    have hdiff : Real.sqrt σ / xh * (∑' n : ℕ, (lam * xh) ^ n * (p n).eval σ) -
        (c1 * lam) * Real.sqrt σ =
        Real.sqrt σ * lam ^ 2 * xh * ∑' m : ℕ, (lam * xh) ^ m * (p (m + 2)).eval σ := by
      have hsum1 : Summable (fun n : ℕ ↦ (lam * xh) ^ (n + 1) * (p (n + 1)).eval σ) :=
        hsum_n.comp_injective Nat.succ_injective
      rw [hsum_n.tsum_eq_zero_add, hp0, Polynomial.eval_zero, mul_zero, zero_add,
        hsum1.tsum_eq_zero_add, hp1, Polynomial.eval_C, pow_one]
      simp_rw [show ∀ m : ℕ, (lam * xh) ^ (m + 1 + 1) * (p (m + 1 + 1)).eval σ =
          (lam * xh) ^ 2 * ((lam * xh) ^ m * (p (m + 2)).eval σ) from fun m ↦ by
            rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring,
        tsum_mul_left]; field_simp [hxh.ne']; ring
    rw [hdiff, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (sq_nonneg lam), abs_of_pos hxh]
    have htsum_bnd : |∑' m : ℕ, (lam * xh) ^ m * (p (m + 2)).eval σ| ≤
        C0 * (Real.exp 1 / R) ^ 2 * S2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hsum_m).trans ((hsum_m.tsum_le_tsum
        (fun m ↦ by simpa [Real.norm_eq_abs] using hterm_bnd m)
        (hs2.mul_left _)).trans_eq tsum_mul_left)
    calc Real.sqrt σ * lam ^ 2 * xh * |∑' m : ℕ, (lam * xh) ^ m * (p (m + 2)).eval σ|
        ≤ 1 * lam ^ 2 * xh * (C0 * (Real.exp 1 / R) ^ 2 * S2) := mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt_le1 (sq_nonneg lam))
            hxh.le) htsum_bnd (abs_nonneg _) (by positivity)
      _ ≤ (C0 * (Real.exp 1 / R) ^ 2 * S2 + 1) * lam ^ 2 * xh := by
          nlinarith [sq_nonneg lam, hxh.le]
  have hA := htail polyA (1 / 2) polyA_zero polyA_one fun n hn ↦ (hC0 n hn σ hσ_abs).1
  have hB := htail polyB (-1 / 2) polyB_zero polyB_one fun n hn ↦ (hC0 n hn σ hσ_abs).2.1
  have hC := htail polyC (1 / 2) polyC_zero polyC_one fun n hn ↦ (hC0 n hn σ hσ_abs).2.2.1
  have hD := htail polyD (-1 / 2) polyD_zero polyD_one fun n hn ↦ (hC0 n hn σ hσ_abs).2.2.2.1
  refine ⟨by simpa [kernelXX, hxh, hyh, scaledKXX_def, σ, div_eq_mul_inv, mul_comm] using hA,
    by simpa [kernelXY, hxh, hyh, scaledKXY_def, σ, div_eq_mul_inv, mul_comm, neg_mul,
         neg_div] using hB,
    by simpa [kernelYX, hxh, hyh, scaledKYX_def, σ, div_eq_mul_inv, mul_comm] using hC,
    by simpa [kernelYY, hxh, hyh, scaledKYY_def, σ, div_eq_mul_inv, mul_comm, neg_mul,
         neg_div] using hD⟩

/-! ### Section 3: Weighted Energy Uniqueness, Errata Counterexample, and Theorem 2 -/

/-- Counterexample for `README.md#formalization-notes` (`arXiv:2609.14947v1`, `chain05.tex`,
`\label{eq:Egron}`):
the function $y(z) = z^2$ is nonnegative, vanishes at $z = 0$, is not zero on $(0, Z]$,
and satisfies $z y'(z) \le (1 + \cosh(2z)) y(z)$ for all $z \ge 0$ (since $1 + \cosh(2z) \ge 2$).
Hence the singular energy inequality with $z E'(z)$ on the left-hand side does not by itself force
$E \equiv 0$ from $E(0) = 0$; rescaling to $\tilde{E}(z) = E(z) / z^2$ using the order-$1$
homogeneous equation closes uniqueness. -/
theorem errata_weighted_energy_ode_counterexample :
    ∃ y : ℝ → ℝ, ContDiff ℝ (⊤ : WithTop ℕ∞) y ∧ y 0 = 0 ∧ (∀ z, 0 ≤ y z) ∧
      (∀ z > 0, y z ≠ 0) ∧ (∀ z ≥ 0, z * deriv y z ≤ (1 + Real.cosh (2 * z)) * y z) := by
  refine ⟨fun z ↦ z ^ 2, contDiff_id.pow 2, by norm_num, fun z ↦ sq_nonneg z,
    fun z hz ↦ pow_ne_zero 2 hz.ne', fun z _ ↦ ?_⟩
  rw [show deriv (fun u : ℝ ↦ u ^ 2) z = 2 * z by simp]
  have hcosh : 1 ≤ Real.cosh (2 * z) := Real.one_le_cosh (2 * z)
  nlinarith [sq_nonneg z]

private lemma weighted_energy_ibp_on_Icc {a b c d a' b' c' d' : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc 0 1)) (hb : ContinuousOn b (Set.Icc 0 1))
    (hc : ContinuousOn c (Set.Icc 0 1)) (hd : ContinuousOn d (Set.Icc 0 1))
    (ha' : ContinuousOn a' (Set.Icc 0 1)) (hb' : ContinuousOn b' (Set.Icc 0 1))
    (hc' : ContinuousOn c' (Set.Icc 0 1)) (hd' : ContinuousOn d' (Set.Icc 0 1))
    (hda : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' σ) σ)
    (hdb : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt b (b' σ) σ)
    (hdc : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt c (c' σ) σ)
    (hdd : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt d (d' σ) σ)
    (hb1 : b 1 = 0) (hc1 : c 1 = 0) :
    ∫ σ in (0 : ℝ)..1, σ * (a σ * ((1 - σ) * a' σ + (a σ + b σ) / (2 * σ)) +
      b σ * (-(1 + σ) * b' σ - (a σ + b σ) / (2 * σ)) +
      c σ * (-(1 + σ) * c' σ - (c σ + d σ) / (2 * σ)) +
      d σ * ((1 - σ) * d' σ + (c σ + d σ) / (2 * σ))) =
      ∫ σ in (0 : ℝ)..1, σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2) := by
  let F : ℝ → ℝ := fun σ ↦ (1 / 2 : ℝ) * (σ * (1 - σ) * a σ ^ 2 -
    σ * (1 + σ) * b σ ^ 2 - σ * (1 + σ) * c σ ^ 2 + σ * (1 - σ) * d σ ^ 2)
  let G : ℝ → ℝ := fun σ ↦
    σ * (1 - σ) * (a σ * a' σ + d σ * d' σ) - σ * (1 + σ) * (b σ * b' σ + c σ * c' σ) +
      (1 / 2 : ℝ) * (a σ ^ 2 - b σ ^ 2 - c σ ^ 2 + d σ ^ 2) -
      σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2)
  have h1m : ContinuousOn (fun σ : ℝ ↦ σ * (1 - σ)) (Set.Icc 0 1) :=
    continuousOn_id.fun_mul (continuousOn_const.fun_sub continuousOn_id)
  have h1p : ContinuousOn (fun σ : ℝ ↦ σ * (1 + σ)) (Set.Icc 0 1) :=
    continuousOn_id.fun_mul (continuousOn_const.fun_add continuousOn_id)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := continuousOn_const.fun_mul
    ((((h1m.fun_mul (ha.fun_pow 2)).fun_sub (h1p.fun_mul (hb.fun_pow 2))).fun_sub
      (h1p.fun_mul (hc.fun_pow 2))).fun_add (h1m.fun_mul (hd.fun_pow 2)))
  have hsq : ContinuousOn (fun σ : ℝ ↦ a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2) (Set.Icc 0 1) :=
    (((ha.fun_pow 2).fun_add (hb.fun_pow 2)).fun_add (hc.fun_pow 2)).fun_add (hd.fun_pow 2)
  have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
    (((h1m.fun_mul ((ha.fun_mul ha').fun_add (hd.fun_mul hd'))).fun_sub
      (h1p.fun_mul ((hb.fun_mul hb').fun_add (hc.fun_mul hc')))).fun_add
      (continuousOn_const.fun_mul ((((ha.fun_pow 2).fun_sub (hb.fun_pow 2)).fun_sub
        (hc.fun_pow 2)).fun_add (hd.fun_pow 2)))).fun_sub (continuousOn_id.fun_mul hsq)
  have hF_deriv : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (G σ) σ := fun σ hσ ↦ by
    have hd1m : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * σ) σ :=
      ((hasDerivAt_id' σ).fun_mul ((hasDerivAt_const σ (1 : ℝ)).fun_sub
        (hasDerivAt_id' σ))).congr_deriv (by ring)
    have hd1p : HasDerivAt (fun t : ℝ ↦ t * (1 + t)) (1 + 2 * σ) σ :=
      ((hasDerivAt_id' σ).fun_mul ((hasDerivAt_const σ (1 : ℝ)).fun_add
        (hasDerivAt_id' σ))).congr_deriv (by ring)
    have ha2 : HasDerivAt (fun t ↦ a t ^ 2) (2 * a σ * a' σ) σ :=
      ((hda σ hσ).fun_pow 2).congr_deriv (by ring)
    have hb2 : HasDerivAt (fun t ↦ b t ^ 2) (2 * b σ * b' σ) σ :=
      ((hdb σ hσ).fun_pow 2).congr_deriv (by ring)
    have hc2 : HasDerivAt (fun t ↦ c t ^ 2) (2 * c σ * c' σ) σ :=
      ((hdc σ hσ).fun_pow 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ d t ^ 2) (2 * d σ * d' σ) σ :=
      ((hdd σ hσ).fun_pow 2).congr_deriv (by ring)
    exact ((((hd1m.fun_mul ha2).fun_sub (hd1p.fun_mul hb2)).fun_sub
      (hd1p.fun_mul hc2)).fun_add (hd1m.fun_mul hd2)).const_mul (1 / 2 : ℝ) |>.congr_deriv
      (by dsimp [G]; ring)
  have hG_int : IntervalIntegrable G volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hG_cont.integrableOn_Icc
  have hsq_int : IntervalIntegrable
      (fun σ ↦ σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (continuousOn_id.fun_mul hsq).integrableOn_Icc
  have hFTC : ∫ σ in (0 : ℝ)..1, G σ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hG_int]
    simp [F, hb1, hc1]
  have hcongr : ∫ σ in (0 : ℝ)..1,
      σ * (a σ * ((1 - σ) * a' σ + (a σ + b σ) / (2 * σ)) +
        b σ * (-(1 + σ) * b' σ - (a σ + b σ) / (2 * σ)) +
        c σ * (-(1 + σ) * c' σ - (c σ + d σ) / (2 * σ)) +
        d σ * ((1 - σ) * d' σ + (c σ + d σ) / (2 * σ))) =
      ∫ σ in (0 : ℝ)..1, (G σ + σ * (a σ ^ 2 + b σ ^ 2 + c σ ^ 2 + d σ ^ 2)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ σ : ℝ ∂volume, σ ≠ 0 by rw [ae_iff]; simp] with σ hσ0 _
    dsimp [G]; field_simp [hσ0]; ring
  rw [hcongr, intervalIntegral.integral_add hG_int hsq_int, hFTC, zero_add]

private lemma gronwall_zero_of_tendsto_zero {E E' : ℝ → ℝ} {b M : ℝ}
    (hE_nonneg : ∀ t ∈ Set.Ioo 0 b, 0 ≤ E t) (hEd : ∀ t ∈ Set.Ioo 0 b, HasDerivAt E (E' t) t)
    (hE_ineq : ∀ t ∈ Set.Ioo 0 b, E' t ≤ M * E t) (hE_tendsto : Tendsto E (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Set.Ioo 0 b, E t = 0 := by
  intro t ht
  have hbound : ∀ ε ∈ Set.Ioo 0 t, E t ≤ Real.exp (M * (t - ε)) * E ε := fun ε hε ↦ by
    let g : ℝ → ℝ := fun s ↦ Real.exp (-M * s) * E s
    have hg_deriv : ∀ s ∈ Set.Icc ε t,
        HasDerivAt g (Real.exp (-M * s) * (E' s - M * E s)) s := fun s hs ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-M * u)) (Real.exp (-M * s) * (-M)) s :=
        (Real.hasDerivAt_exp (-M * s)).comp s
          (((hasDerivAt_id' s).const_mul (-M)).congr_deriv (by ring))
      exact (h1.fun_mul (hEd s ⟨hε.1.trans_le hs.1, hs.2.trans_lt ht.2⟩)).congr_deriv (by ring)
    have hg_anti : AntitoneOn g (Set.Icc ε t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc ε t)
        (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs_mem : s ∈ Set.Ioo 0 b :=
            ⟨hε.1.trans_le (interior_subset hs).1, (interior_subset hs).2.trans_lt ht.2⟩
          rw [(hg_deriv s (interior_subset hs)).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (hE_ineq s hs_mem)))
    have hmul := mul_le_mul_of_nonneg_left
      (hg_anti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le) (Real.exp_pos (M * t)).le
    have hL : Real.exp (M * t) * g t = E t := by
      dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have hR : Real.exp (M * t) * g ε = Real.exp (M * (t - ε)) * E ε := by
      dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ Real.exp (M * (t - ε)) * E ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.exp (M * (t - ε))) :=
      Real.continuous_exp.comp (continuous_const.fun_mul (continuous_const.fun_sub continuous_id))
    have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (M * (t - ε))) (𝓝[>] 0) (𝓝 (Real.exp (M * t))) := by
      rw [show Real.exp (M * t) = Real.exp (M * (t - 0)) by simp]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [mul_zero] using hexp.mul hE_tendsto
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), E t ≤ Real.exp (M * (t - ε)) * E ε := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht.1)] with ε hε0 hεt
    exact hbound ε ⟨hε0, hεt⟩
  exact le_antisymm (ge_of_tendsto hlim_rhs hev) (hE_nonneg t ht)

private lemma hasDerivAt_weighted_energy_box {X : ℝ} {x : ℝ} (hx : x ∈ Set.Ioo 0 X)
    {uXX uXY uYX uYY uXXx uXYx uYXx uYYx : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry uXX) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uXY) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYX) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYY) (Set.Ioc 0 X ×ˢ Set.Icc 0 1))
    (hux_cont : ContinuousOn (Function.uncurry uXXx) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uXYx) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYXx) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYYx) (Set.Ioc 0 X ×ˢ Set.Icc 0 1))
    (hdx : ∀ t ∈ Set.Ioo 0 X, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ uXX s σ) (uXXx t σ) t ∧ HasDerivAt (fun s ↦ uXY s σ) (uXYx t σ) t ∧
      HasDerivAt (fun s ↦ uYX s σ) (uYXx t σ) t ∧ HasDerivAt (fun s ↦ uYY s σ) (uYYx t σ) t) :
    HasDerivAt (fun t ↦ weightedTupleNormSq (uXX t) (uXY t) (uYX t) (uYY t))
      (∫ σ in (0 : ℝ)..1, σ * (uXX x σ * uXXx x σ + uXY x σ * uXYx x σ +
        uYX x σ * uYXx x σ + uYY x σ * uYYx x σ)) x := by
  let δ : ℝ := min (x / 2) ((X - x) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2))
  let s : Set ℝ := Set.Ioo (x - δ) (x + δ)
  have hs_nhds : s ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hs_sub : Set.Icc (x - δ) (x + δ) ⊆ Set.Ioo 0 X := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (x / 2) ((X - x) / 2), hx.1],
     by linarith [ht.2, min_le_right (x / 2) ((X - x) / 2), hx.2]⟩
  have hK_sub : Set.Icc (x - δ) (x + δ) ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      Set.Ioc 0 X ×ˢ Set.Icc (0 : ℝ) 1 := fun q hq ↦ ⟨⟨(hs_sub hq.1).1, (hs_sub hq.1).2.le⟩, hq.2⟩
  let F : ℝ → ℝ → ℝ := fun t σ ↦
    (1 / 2 : ℝ) * (σ * (uXX t σ ^ 2 + uXY t σ ^ 2 + uYX t σ ^ 2 + uYY t σ ^ 2))
  let F' : ℝ → ℝ → ℝ := fun t σ ↦
    σ * (uXX t σ * uXXx t σ + uXY t σ * uXYx t σ + uYX t σ * uYXx t σ + uYY t σ * uYYx t σ)
  have hF_cont : ContinuousOn F.uncurry (Set.Icc (x - δ) (x + δ) ×ˢ Set.Icc 0 1) :=
    (continuousOn_const.fun_mul (continuousOn_snd.fun_mul
      ((((hu_cont.1.mono hK_sub).fun_pow 2).fun_add ((hu_cont.2.1.mono hK_sub).fun_pow 2)).fun_add
        ((hu_cont.2.2.1.mono hK_sub).fun_pow 2) |>.fun_add
        ((hu_cont.2.2.2.mono hK_sub).fun_pow 2)))).congr fun _ _ ↦ rfl
  have hF'_cont : ContinuousOn F'.uncurry (Set.Icc (x - δ) (x + δ) ×ˢ Set.Icc 0 1) :=
    (continuousOn_snd.fun_mul
      (((((hu_cont.1.mono hK_sub).fun_mul (hux_cont.1.mono hK_sub)).fun_add
        ((hu_cont.2.1.mono hK_sub).fun_mul (hux_cont.2.1.mono hK_sub))).fun_add
        ((hu_cont.2.2.1.mono hK_sub).fun_mul (hux_cont.2.2.1.mono hK_sub))).fun_add
        ((hu_cont.2.2.2.mono hK_sub).fun_mul (hux_cont.2.2.2.mono hK_sub)))).congr
      fun _ _ ↦ rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hF_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) μ := by
    filter_upwards [hs_nhds] with t ht
    exact ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ ↦
      ⟨⟨ht.1.le, ht.2.le⟩, hσ⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hF_int : Integrable (F x) μ :=
    (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ ↦
      ⟨⟨by linarith, by linarith⟩, hσ⟩).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' x) μ :=
    ((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ ↦
      ⟨⟨by linarith, by linarith⟩, hσ⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  have hbound : ∀ᵐ σ ∂μ, ∀ t ∈ s, ‖F' t σ‖ ≤ B := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun σ hσ t ht ↦ hB (t, σ) ⟨⟨ht.1.le, ht.2.le⟩, Set.Ioc_subset_Icc_self hσ⟩
  have hderiv_ae : ∀ᵐ σ ∂μ, ∀ t ∈ s, HasDerivAt (fun u ↦ F u σ) (F' t σ) t := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun σ hσ t ht ↦ ?_
    have hdt := hdx t (hs_sub ⟨ht.1.le, ht.2.le⟩) σ (Set.Ioc_subset_Icc_self hσ)
    have hsum := (((hdt.1.fun_pow 2).fun_add (hdt.2.1.fun_pow 2)).fun_add
      (hdt.2.2.1.fun_pow 2)).fun_add (hdt.2.2.2.fun_pow 2)
    exact ((hsum.const_mul σ).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [F']; ring)
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas hbound (integrableOn_const (by simp)) hderiv_ae).2
  have heq_fn : (fun t ↦ ∫ σ, F t σ ∂μ) =
      fun t ↦ weightedTupleNormSq (uXX t) (uXY t) (uYX t) (uYY t) := by
    ext t; rw [weightedTupleNormSq_def, intervalIntegral.integral_of_le zero_le_one,
      ← integral_const_mul]
  rw [heq_fn] at hhd; rw [intervalIntegral.integral_of_le zero_le_one]; exact hhd

/-- Repaired weighted-energy uniqueness in physical coordinates
(Theorem~\ref{prop:existence}, uniqueness for all $\lambda \in \mathbb{R}$, including
$\lambda = 0$ needed by Lemma~\ref{lem:HS}):
if the regularized tuple $u(\hat{x}, \sigma) = K(\hat{x}, \sigma\hat{x}) / \sqrt{\sigma}$ of a
homogeneous solution of \eqref{eq:Ksystem} on $0 < \hat{y} \le \hat{x} \le X$ ($X > 0$) is $C^1$
on $(0, X] \times [0, 1]$ with vanishing diagonal traces $u^{\xi\eta}(\hat{x}, 1) =
u^{\eta\xi}(\hat{x}, 1) = 0$ and vanishing weighted energy
$\tilde{E}(\hat{x}) = \frac{1}{2}\int_0^1 \sigma |u(\hat{x}, \sigma)|^2\,d\sigma \to 0$ as
$\hat{x} \to 0^+$ (for instance under $|K(\hat{x}, \hat{y})| \le C \hat{x}^\delta
\sqrt{\hat{y}/\hat{x}}$ with $\delta > 0$), then $u \equiv 0$ on $(0, X) \times [0, 1]$. -/
theorem physical_kernel_unique (lam : ℝ) {X : ℝ} (_hX : 0 < X)
    {uXX uXY uYX uYY uXXx uXYx uYXx uYYx uXXs uXYs uYXs uYYs : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry uXX) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uXY) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYX) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYY) (Set.Ioc 0 X ×ˢ Set.Icc 0 1))
    (hux_cont : ContinuousOn (Function.uncurry uXXx) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uXYx) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYXx) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYYx) (Set.Ioc 0 X ×ˢ Set.Icc 0 1))
    (hus_cont : ContinuousOn (Function.uncurry uXXs) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uXYs) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYXs) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry uYYs) (Set.Ioc 0 X ×ˢ Set.Icc 0 1))
    (hdx : ∀ x ∈ Set.Ioo 0 X, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ uXX t σ) (uXXx x σ) x ∧ HasDerivAt (fun t ↦ uXY t σ) (uXYx x σ) x ∧
      HasDerivAt (fun t ↦ uYX t σ) (uYXx x σ) x ∧ HasDerivAt (fun t ↦ uYY t σ) (uYYx x σ) x)
    (hds : ∀ x ∈ Set.Ioo 0 X, ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ uXX x s) (uXXs x σ) σ ∧ HasDerivAt (fun s ↦ uXY x s) (uXYs x σ) σ ∧
      HasDerivAt (fun s ↦ uYX x s) (uYXs x σ) σ ∧ HasDerivAt (fun s ↦ uYY x s) (uYYs x σ) σ)
    (hdiag : ∀ x ∈ Set.Ioo 0 X, uXY x 1 = 0 ∧ uYX x 1 = 0)
    (hpde : ∀ x ∈ Set.Ioo 0 X, ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
      (x * uXXx x σ + (1 - σ) * uXXs x σ - (1 / 2 : ℝ) * uXX x σ +
        (uXX x σ + uXY x σ) / (2 * σ) + (Real.exp (-2 * lam * x) / 2) * uYX x σ = 0) ∧
      (x * uXYx x σ - (1 + σ) * uXYs x σ - (1 / 2 : ℝ) * uXY x σ -
        (uXX x σ + uXY x σ) / (2 * σ) + (Real.exp (-2 * lam * x) / 2) * uYY x σ = 0) ∧
      (x * uYXx x σ - (1 + σ) * uYXs x σ - (1 / 2 : ℝ) * uYX x σ -
        (uYX x σ + uYY x σ) / (2 * σ) + (Real.exp (2 * lam * x) / 2) * uXX x σ = 0) ∧
      (x * uYYx x σ + (1 - σ) * uYYs x σ - (1 / 2 : ℝ) * uYY x σ +
        (uYX x σ + uYY x σ) / (2 * σ) + (Real.exp (2 * lam * x) / 2) * uXY x σ = 0))
    (hvanish : Tendsto (fun x ↦ weightedTupleNormSq (uXX x) (uXY x) (uYX x) (uYY x))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Set.Ioo 0 X, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      uXX x σ = 0 ∧ uXY x σ = 0 ∧ uYX x σ = 0 ∧ uYY x σ = 0 := by
  let E : ℝ → ℝ := fun x ↦ weightedTupleNormSq (uXX x) (uXY x) (uYX x) (uYY x)
  let E' : ℝ → ℝ := fun x ↦ ∫ σ in (0 : ℝ)..1,
    σ * (uXX x σ * uXXx x σ + uXY x σ * uXYx x σ + uYX x σ * uYXx x σ + uYY x σ * uYYx x σ)
  let M : ℝ := 4 * lam ^ 2 * X * Real.exp (2 * |lam| * X) + 1
  have hcosh_bnd : ∀ x ∈ Set.Ioo 0 X, (Real.cosh (2 * lam * x) - 1) / x ≤ M := fun x hx ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t : ℝ ↦ Real.cosh (2 * lam * t) - 1) (fun t : ℝ ↦ 2 * lam * Real.sinh (2 * lam * t))
      hx.1 (Real.continuous_cosh.comp (continuous_const.fun_mul continuous_id) |>.fun_sub
        continuous_const).continuousOn
      fun t _ ↦ ((Real.hasDerivAt_cosh (2 * lam * t)).comp t
        ((hasDerivAt_id' t).const_mul (2 * lam))).sub_const 1 |>.congr_deriv (by ring)
    rw [show (Real.cosh (2 * lam * x) - 1) / x = 2 * lam * Real.sinh (2 * lam * c) by
      simpa using hslope.symm]
    have huc : |2 * lam * c| ≤ 2 * |lam| * X := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc.1]
      nlinarith [abs_nonneg lam, hc.2.le.trans hx.2.le]
    have hsinh_le : |Real.sinh (2 * lam * c)| ≤ |2 * lam * c| * Real.exp (2 * |lam| * X) := by
      rcases eq_or_ne (2 * lam * c) 0 with h0 | hne; · simp [h0]
      have hmv : ∀ u : ℝ, 0 < u → Real.sinh u ≤ u * Real.exp u := fun u hu ↦ by
        obtain ⟨d, hd, hs⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hu
          Real.continuous_sinh.continuousOn fun t _ ↦ Real.hasDerivAt_sinh t
        have hsh : Real.sinh u = u * Real.cosh d := by
          have := hs.symm; simp at this; field_simp [hu.ne'] at this; linarith
        have hcd : Real.cosh d ≤ Real.exp u := by
          rw [Real.cosh_eq]
          have h1 : Real.exp d ≤ Real.exp u := Real.exp_le_exp.mpr hd.2.le
          have h2 : Real.exp (-d) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith [hd.1, hd.2])
          linarith
        rw [hsh]; exact mul_le_mul_of_nonneg_left hcd hu.le
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hp : 0 < -(2 * lam * c) := neg_pos.mpr hneg
        have h1 := hmv (-(2 * lam * c)) hp; rw [Real.sinh_neg] at h1
        rw [abs_of_neg (Real.sinh_neg_iff.mpr hneg), abs_of_neg hneg]
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rwa [abs_of_neg hneg] at huc)) hp.le)
      · rw [abs_of_pos (Real.sinh_pos_iff.mpr hpos), abs_of_pos hpos]
        exact (hmv _ hpos).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rwa [abs_of_pos hpos] at huc)) hpos.le)
    have hsq_lam : 2 * |lam| * (2 * |lam| * X * Real.exp (2 * |lam| * X)) =
        4 * lam ^ 2 * X * Real.exp (2 * |lam| * X) := by
      calc 2 * |lam| * (2 * |lam| * X * Real.exp (2 * |lam| * X))
          = 4 * |lam| ^ 2 * X * Real.exp (2 * |lam| * X) := by ring
        _ = 4 * lam ^ 2 * X * Real.exp (2 * |lam| * X) := by rw [sq_abs]
    calc 2 * lam * Real.sinh (2 * lam * c)
        ≤ |2 * lam * Real.sinh (2 * lam * c)| := le_abs_self _
      _ = 2 * |lam| * |Real.sinh (2 * lam * c)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |lam| * (|2 * lam * c| * Real.exp (2 * |lam| * X)) :=
          mul_le_mul_of_nonneg_left hsinh_le (by positivity)
      _ ≤ 2 * |lam| * (2 * |lam| * X * Real.exp (2 * |lam| * X)) := by gcongr
      _ = 4 * lam ^ 2 * X * Real.exp (2 * |lam| * X) := hsq_lam
      _ ≤ M := by dsimp [M]; linarith
  have hE_ineq : ∀ x ∈ Set.Ioo 0 X, E' x ≤ M * E x := fun x hx ↦ by
    have hslice : ∀ {f : ℝ → ℝ → ℝ},
        ContinuousOn (Function.uncurry f) (Set.Ioc 0 X ×ˢ Set.Icc 0 1) →
        ContinuousOn (f x) (Set.Icc 0 1) := fun hf ↦
      hf.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ ↦ ⟨⟨hx.1, hx.2.le⟩, hσ⟩
    have hibp := weighted_energy_ibp_on_Icc
      (hslice hu_cont.1) (hslice hu_cont.2.1) (hslice hu_cont.2.2.1) (hslice hu_cont.2.2.2)
      (hslice hus_cont.1) (hslice hus_cont.2.1) (hslice hus_cont.2.2.1) (hslice hus_cont.2.2.2)
      (fun σ hσ ↦ (hds x hx σ hσ).1) (fun σ hσ ↦ (hds x hx σ hσ).2.1)
      (fun σ hσ ↦ (hds x hx σ hσ).2.2.1) (fun σ hσ ↦ (hds x hx σ hσ).2.2.2)
      (hdiag x hx).1 (hdiag x hx).2
    let S : ℝ → ℝ := fun σ ↦ uXX x σ ^ 2 + uXY x σ ^ 2 + uYX x σ ^ 2 + uYY x σ ^ 2
    let Cpl : ℝ → ℝ := fun σ ↦
      -(Real.cosh (2 * lam * x)) * (σ * (uXX x σ * uYX x σ + uXY x σ * uYY x σ))
    let T : ℝ → ℝ := fun σ ↦
      σ * (uXX x σ * ((1 - σ) * uXXs x σ + (uXX x σ + uXY x σ) / (2 * σ)) +
        uXY x σ * (-(1 + σ) * uXYs x σ - (uXX x σ + uXY x σ) / (2 * σ)) +
        uYX x σ * (-(1 + σ) * uYXs x σ - (uYX x σ + uYY x σ) / (2 * σ)) +
        uYY x σ * ((1 - σ) * uYYs x σ + (uYX x σ + uYY x σ) / (2 * σ)))
    have hS_cont : ContinuousOn (fun σ ↦ σ * S σ) (Set.Icc 0 1) :=
      ((continuousOn_id : ContinuousOn (fun σ : ℝ ↦ σ) _).fun_mul
        ((((hslice hu_cont.1).fun_pow 2).fun_add ((hslice hu_cont.2.1).fun_pow 2)).fun_add
          ((hslice hu_cont.2.2.1).fun_pow 2) |>.fun_add
          ((hslice hu_cont.2.2.2).fun_pow 2))).congr fun _ _ ↦ rfl
    have hS_int : IntervalIntegrable (fun σ ↦ σ * S σ) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hS_cont.integrableOn_Icc
    have hCpl_int : IntervalIntegrable Cpl volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (continuousOn_const.fun_mul (continuousOn_id.fun_mul
          (((hslice hu_cont.1).fun_mul (hslice hu_cont.2.2.1)).fun_add
            ((hslice hu_cont.2.1).fun_mul (hslice hu_cont.2.2.2))))).integrableOn_Icc
    have hT_int : IntervalIntegrable T volume 0 1 := by
      have hG_int : IntervalIntegrable (fun σ ↦
          σ * (1 - σ) * (uXX x σ * uXXs x σ + uYY x σ * uYYs x σ) -
          σ * (1 + σ) * (uXY x σ * uXYs x σ + uYX x σ * uYXs x σ) +
          (1 / 2 : ℝ) * (uXX x σ ^ 2 - uXY x σ ^ 2 - uYX x σ ^ 2 + uYY x σ ^ 2)) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          ((((continuousOn_id.fun_mul (continuousOn_const.fun_sub continuousOn_id)).fun_mul
              (((hslice hu_cont.1).fun_mul (hslice hus_cont.1)).fun_add
                ((hslice hu_cont.2.2.2).fun_mul (hslice hus_cont.2.2.2)))).fun_sub
            ((continuousOn_id.fun_mul (continuousOn_const.fun_add continuousOn_id)).fun_mul
              (((hslice hu_cont.2.1).fun_mul (hslice hus_cont.2.1)).fun_add
                ((hslice hu_cont.2.2.1).fun_mul (hslice hus_cont.2.2.1))))).fun_add
            (continuousOn_const.fun_mul
              (((((hslice hu_cont.1).fun_pow 2).fun_sub ((hslice hu_cont.2.1).fun_pow 2)).fun_sub
                ((hslice hu_cont.2.2.1).fun_pow 2)).fun_add
                ((hslice hu_cont.2.2.2).fun_pow 2)))).integrableOn_Icc
      refine hG_int.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine ae_of_all _ fun σ hσ ↦ ?_
      have hσ0 : σ ≠ 0 := by rw [Set.uIoc_of_le zero_le_one] at hσ; exact hσ.1.ne'
      dsimp [T]; field_simp [hσ0]; ring
    have hxE'_eq : x * E' x = (-(1 / 2 : ℝ)) * (∫ σ in (0 : ℝ)..1, σ * S σ) +
        ∫ σ in (0 : ℝ)..1, Cpl σ := by
      rw [show x * E' x = ∫ σ in (0 : ℝ)..1,
          x * (σ * (uXX x σ * uXXx x σ + uXY x σ * uXYx x σ +
            uYX x σ * uYXx x σ + uYY x σ * uYYx x σ)) from
        (intervalIntegral.integral_const_mul x _).symm]
      have hcongr : ∫ σ in (0 : ℝ)..1,
          x * (σ * (uXX x σ * uXXx x σ + uXY x σ * uXYx x σ +
            uYX x σ * uYXx x σ + uYY x σ * uYYx x σ)) =
          ∫ σ in (0 : ℝ)..1, ((1 / 2 : ℝ) * (σ * S σ) + Cpl σ - T σ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ σ : ℝ ∂volume, σ ≠ (1 : ℝ) by rw [ae_iff]; simp] with σ hne hσ
        rw [Set.uIoc_of_le zero_le_one] at hσ
        have hp := hpde x hx σ ⟨hσ.1, lt_of_le_of_ne hσ.2 hne⟩
        have hcosh : Real.cosh (2 * lam * x) =
            (Real.exp (2 * lam * x) + Real.exp (-2 * lam * x)) / 2 := by
          rw [Real.cosh_eq]; congr 1; ring_nf
        dsimp [S, Cpl, T]; rw [hcosh]
        linear_combination σ * uXX x σ * hp.1 + σ * uXY x σ * hp.2.1 +
          σ * uYX x σ * hp.2.2.1 + σ * uYY x σ * hp.2.2.2
      rw [hcongr, intervalIntegral.integral_sub ((hS_int.const_mul (1 / 2)).add hCpl_int) hT_int,
        intervalIntegral.integral_add (hS_int.const_mul (1 / 2)) hCpl_int,
        intervalIntegral.integral_const_mul, show ∫ σ in (0 : ℝ)..1, T σ =
          ∫ σ in (0 : ℝ)..1, σ * S σ from hibp]
      ring
    have hCpl_le : ∫ σ in (0 : ℝ)..1, Cpl σ ≤
        (Real.cosh (2 * lam * x) / 2) * ∫ σ in (0 : ℝ)..1, σ * S σ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one hCpl_int (hS_int.const_mul _)
        fun σ hσ ↦ ?_
      have hcpos : 0 ≤ Real.cosh (2 * lam * x) := le_trans zero_le_one (Real.one_le_cosh _)
      have hsq : 0 ≤ (uXX x σ + uYX x σ) ^ 2 + (uXY x σ + uYY x σ) ^ 2 := by positivity
      have hkey : -(uXX x σ * uYX x σ + uXY x σ * uYY x σ) ≤
          (1 / 2 : ℝ) * (uXX x σ ^ 2 + uXY x σ ^ 2 + uYX x σ ^ 2 + uYY x σ ^ 2) := by linarith
      have hm := mul_le_mul_of_nonneg_left hkey (mul_nonneg hcpos hσ.1)
      dsimp [Cpl, S]; linarith
    have hxE'_le : x * E' x ≤ (Real.cosh (2 * lam * x) - 1) * E x := by
      have hE_def : E x = (1 / 2 : ℝ) * ∫ σ in (0 : ℝ)..1, σ * S σ := rfl
      calc x * E' x = (-(1 / 2 : ℝ)) * (∫ σ in (0 : ℝ)..1, σ * S σ) +
            ∫ σ in (0 : ℝ)..1, Cpl σ := hxE'_eq
        _ ≤ (-(1 / 2 : ℝ)) * (∫ σ in (0 : ℝ)..1, σ * S σ) +
            (Real.cosh (2 * lam * x) / 2) * ∫ σ in (0 : ℝ)..1, σ * S σ := by linarith
        _ = (Real.cosh (2 * lam * x) - 1) * E x := by rw [hE_def]; ring
    have hdiv : E' x ≤ ((Real.cosh (2 * lam * x) - 1) / x) * E x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx.1]; linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right (hcosh_bnd x hx) weightedTupleNormSq_nonneg)
  have hE_zero := gronwall_zero_of_tendsto_zero (fun x _ ↦ weightedTupleNormSq_nonneg)
    (fun x hx ↦ hasDerivAt_weighted_energy_box hx hu_cont hux_cont hdx) hE_ineq hvanish
  intro x hx
  have hslice : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f)
      (Set.Ioc 0 X ×ˢ Set.Icc 0 1) → ContinuousOn (f x) (Set.Icc 0 1) := fun hf ↦
    hf.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ ↦ ⟨⟨hx.1, hx.2.le⟩, hσ⟩
  have hsum_cont : ContinuousOn
      (fun σ ↦ σ * (uXX x σ ^ 2 + uXY x σ ^ 2 + uYX x σ ^ 2 + uYY x σ ^ 2)) (Set.Icc 0 1) :=
    (continuousOn_id.fun_mul ((((hslice hu_cont.1).fun_pow 2).fun_add
      ((hslice hu_cont.2.1).fun_pow 2)).fun_add ((hslice hu_cont.2.2.1).fun_pow 2) |>.fun_add
      ((hslice hu_cont.2.2.2).fun_pow 2))).congr fun _ _ ↦ rfl
  have hint0 : ∫ σ in (0 : ℝ)..1,
      σ * (uXX x σ ^ 2 + uXY x σ ^ 2 + uYX x σ ^ 2 + uYY x σ ^ 2) = 0 := by
    have h := hE_zero x hx; rw [weightedTupleNormSq_def] at h; linarith
  have hIoo0 := continuousOn_eq_zero_on_Ioo_of_integral_eq_zero zero_le_one hsum_cont
    (fun σ hσ ↦ mul_nonneg hσ.1 (by positivity)) hint0
  have hIoo_each : ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
      uXX x σ = 0 ∧ uXY x σ = 0 ∧ uYX x σ = 0 ∧ uYY x σ = 0 := fun σ hσ ↦ by
    have hsq : uXX x σ ^ 2 + uXY x σ ^ 2 + uYX x σ ^ 2 + uYY x σ ^ 2 = 0 :=
      (mul_eq_zero.mp (hIoo0 σ hσ)).resolve_left hσ.1.ne'
    have hsq0 : ∀ v : ℝ, v ^ 2 ≤ uXX x σ ^ 2 + uXY x σ ^ 2 + uYX x σ ^ 2 + uYY x σ ^ 2 →
        v = 0 := fun v hv ↦ sq_eq_zero_iff.mp (le_antisymm (hv.trans_eq hsq) (sq_nonneg v))
    exact ⟨hsq0 _ (by linarith [sq_nonneg (uXY x σ), sq_nonneg (uYX x σ), sq_nonneg (uYY x σ)]),
      hsq0 _ (by linarith [sq_nonneg (uXX x σ), sq_nonneg (uYX x σ), sq_nonneg (uYY x σ)]),
      hsq0 _ (by linarith [sq_nonneg (uXX x σ), sq_nonneg (uXY x σ), sq_nonneg (uYY x σ)]),
      hsq0 _ (by linarith [sq_nonneg (uXX x σ), sq_nonneg (uXY x σ), sq_nonneg (uYX x σ)])⟩
  have hclose : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 1) →
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1, f σ = 0) → ∀ σ ∈ Set.Icc (0 : ℝ) 1, f σ = 0 := fun hf h0 σ hσ ↦
    (Set.EqOn.of_subset_closure (fun s hs ↦ h0 s hs) hf continuousOn_const
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])) hσ
  intro σ hσ
  exact ⟨hclose (hslice hu_cont.1) (fun s hs ↦ (hIoo_each s hs).1) σ hσ,
    hclose (hslice hu_cont.2.1) (fun s hs ↦ (hIoo_each s hs).2.1) σ hσ,
    hclose (hslice hu_cont.2.2.1) (fun s hs ↦ (hIoo_each s hs).2.2.1) σ hσ,
    hclose (hslice hu_cont.2.2.2) (fun s hs ↦ (hIoo_each s hs).2.2.2) σ hσ⟩

/-- Repaired weighted-energy uniqueness in scaled coordinates (Theorem~\ref{prop:existence}):
if $k = (k^{\xi\xi}, k^{\xi\eta}, k^{\eta\xi}, k^{\eta\eta})$ is a $C^1$ solution of the
homogeneous scaled PDE on $[0, Z] \times [0, 1]$ ($Z > 0$) with $k(0, \sigma) = 0$,
vanishing diagonal data $k^{\xi\eta}(z, 1) = k^{\eta\xi}(z, 1) = 0$, and $C^1$ order-$1$
coefficient $k_1(\sigma) = \partial_z k(0, \sigma)$ satisfying the order-$1$ homogeneous equation
at $z = 0$ (which automatically holds for any $C^2$ solution with $k(0, \sigma) = 0$), then
$k_1 \equiv 0$, so the rescaled energy $\tilde{E}(z) = E(z)/z^2 \to 0$ as $z \to 0^+$, and
applying `physical_kernel_unique` at $\lambda = 1$ to $u(z, \sigma) = k(z, \sigma)/z$ yields
$k \equiv 0$ on $[0, Z] \times [0, 1]$. -/
theorem scaled_kernel_unique {Z : ℝ} (hZ : 0 < Z)
    {kXX kXY kYX kYY kXXz kXYz kYXz kYYz kXXs kXYs kYXs kYYs : ℝ → ℝ → ℝ}
    (hk_cont : ContinuousOn (Function.uncurry kXX) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kXY) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kYX) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kYY) (Set.Icc 0 Z ×ˢ Set.Icc 0 1))
    (hkz_cont : ContinuousOn (Function.uncurry kXXz) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kXYz) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kYXz) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kYYz) (Set.Icc 0 Z ×ˢ Set.Icc 0 1))
    (hks_cont : ContinuousOn (Function.uncurry kXXs) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kXYs) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kYXs) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) ∧
      ContinuousOn (Function.uncurry kYYs) (Set.Icc 0 Z ×ˢ Set.Icc 0 1))
    (hdz : ∀ z ∈ Set.Icc 0 Z, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ kXX t σ) (kXXz z σ) (Set.Icc 0 Z) z ∧
      HasDerivWithinAt (fun t ↦ kXY t σ) (kXYz z σ) (Set.Icc 0 Z) z ∧
      HasDerivWithinAt (fun t ↦ kYX t σ) (kYXz z σ) (Set.Icc 0 Z) z ∧
      HasDerivWithinAt (fun t ↦ kYY t σ) (kYYz z σ) (Set.Icc 0 Z) z)
    (hds : ∀ z ∈ Set.Ioo 0 Z, ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ kXX z s) (kXXs z σ) σ ∧ HasDerivAt (fun s ↦ kXY z s) (kXYs z σ) σ ∧
      HasDerivAt (fun s ↦ kYX z s) (kYXs z σ) σ ∧ HasDerivAt (fun s ↦ kYY z s) (kYYs z σ) σ)
    (hk0 : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      kXX 0 σ = 0 ∧ kXY 0 σ = 0 ∧ kYX 0 σ = 0 ∧ kYY 0 σ = 0)
    (hdiag : ∀ z ∈ Set.Icc 0 Z, kXY z 1 = 0 ∧ kYX z 1 = 0)
    (hpde : ∀ z ∈ Set.Ioo 0 Z, ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - σ) * kXXs z σ + z * kXXz z σ - (3 / 2 : ℝ) * kXX z σ +
        (kXX z σ + kXY z σ) / (2 * σ) + (Real.exp (-2 * z) / 2) * kYX z σ = 0) ∧
      (-(1 + σ) * kXYs z σ + z * kXYz z σ - (3 / 2 : ℝ) * kXY z σ -
        (kXX z σ + kXY z σ) / (2 * σ) + (Real.exp (-2 * z) / 2) * kYY z σ = 0) ∧
      (-(1 + σ) * kYXs z σ + z * kYXz z σ - (3 / 2 : ℝ) * kYX z σ -
        (kYX z σ + kYY z σ) / (2 * σ) + (Real.exp (2 * z) / 2) * kXX z σ = 0) ∧
      ((1 - σ) * kYYs z σ + z * kYYz z σ - (3 / 2 : ℝ) * kYY z σ +
        (kYX z σ + kYY z σ) / (2 * σ) + (Real.exp (2 * z) / 2) * kXY z σ = 0))
    (hk1_c1 : ∃ a1' b1' c1' d1' : ℝ → ℝ,
      ContinuousOn a1' (Set.Icc 0 1) ∧ ContinuousOn b1' (Set.Icc 0 1) ∧
      ContinuousOn c1' (Set.Icc 0 1) ∧ ContinuousOn d1' (Set.Icc 0 1) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ kXXz 0 s) (a1' σ) σ ∧ HasDerivAt (fun s ↦ kXYz 0 s) (b1' σ) σ ∧
        HasDerivAt (fun s ↦ kYXz 0 s) (c1' σ) σ ∧ HasDerivAt (fun s ↦ kYYz 0 s) (d1' σ) σ) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1,
        ((1 - σ) * a1' σ - (1 / 2 : ℝ) * kXXz 0 σ +
          (kXXz 0 σ + kXYz 0 σ) / (2 * σ) + (1 / 2 : ℝ) * kYXz 0 σ = 0) ∧
        (-(1 + σ) * b1' σ - (1 / 2 : ℝ) * kXYz 0 σ -
          (kXXz 0 σ + kXYz 0 σ) / (2 * σ) + (1 / 2 : ℝ) * kYYz 0 σ = 0) ∧
        (-(1 + σ) * c1' σ - (1 / 2 : ℝ) * kYXz 0 σ -
          (kYXz 0 σ + kYYz 0 σ) / (2 * σ) + (1 / 2 : ℝ) * kXXz 0 σ = 0) ∧
        ((1 - σ) * d1' σ - (1 / 2 : ℝ) * kYYz 0 σ +
          (kYXz 0 σ + kYYz 0 σ) / (2 * σ) + (1 / 2 : ℝ) * kXYz 0 σ = 0))) :
    ∀ z ∈ Set.Icc 0 Z, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      kXX z σ = 0 ∧ kXY z σ = 0 ∧ kYX z σ = 0 ∧ kYY z σ = 0 := by
  obtain ⟨a1', b1', c1', d1', ha1', hb1', hc1', hd1', hd1, hpde1⟩ := hk1_c1
  have hslice0 : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f)
      (Set.Icc 0 Z ×ˢ Set.Icc 0 1) → ContinuousOn (f 0) (Set.Icc 0 1) := fun hf ↦
    hf.comp (continuousOn_const.prodMk continuousOn_id) fun σ hσ ↦ ⟨⟨le_rfl, hZ.le⟩, hσ⟩
  have hb1_zero : kXYz 0 1 = 0 ∧ kYXz 0 1 = 0 := by
    have mk : ∀ (f fz : ℝ → ℝ → ℝ), (∀ t ∈ Set.Icc 0 Z, f t 1 = 0) →
        HasDerivWithinAt (fun t ↦ f t 1) (fz 0 1) (Set.Icc 0 Z) 0 → fz 0 1 = 0 :=
      fun f _ hf0 hdf ↦ ((uniqueDiffOn_Icc hZ) 0 ⟨le_rfl, hZ.le⟩).eq_deriv (Set.Icc 0 Z) hdf
        ((hasDerivWithinAt_const 0 (Set.Icc 0 Z) (0 : ℝ)).congr hf0 (hf0 0 ⟨le_rfl, hZ.le⟩))
    have hd01 := hdz 0 ⟨le_rfl, hZ.le⟩ 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨mk kXY kXYz (fun t ht ↦ (hdiag t ht).1) hd01.2.1,
      mk kYX kYXz (fun t ht ↦ (hdiag t ht).2) hd01.2.2.1⟩
  have hk1_zero : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      kXXz 0 σ = 0 ∧ kXYz 0 σ = 0 ∧ kYXz 0 σ = 0 ∧ kYYz 0 σ = 0 := by
    have hibp1 := weighted_energy_ibp_on_Icc (hslice0 hkz_cont.1) (hslice0 hkz_cont.2.1)
      (hslice0 hkz_cont.2.2.1) (hslice0 hkz_cont.2.2.2) ha1' hb1' hc1' hd1'
      (fun σ hσ ↦ (hd1 σ hσ).1) (fun σ hσ ↦ (hd1 σ hσ).2.1)
      (fun σ hσ ↦ (hd1 σ hσ).2.2.1) (fun σ hσ ↦ (hd1 σ hσ).2.2.2) hb1_zero.1 hb1_zero.2
    have hsum_int : IntervalIntegrable (fun σ ↦
        σ * ((kXXz 0 σ + kYXz 0 σ) ^ 2 + (kXYz 0 σ + kYYz 0 σ) ^ 2)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (continuousOn_id.fun_mul
        ((((hslice0 hkz_cont.1).fun_add (hslice0 hkz_cont.2.2.1)).fun_pow 2).fun_add
        (((hslice0 hkz_cont.2.1).fun_add (hslice0 hkz_cont.2.2.2)).fun_pow 2))).integrableOn_Icc
    have hzero_int : ∫ σ in (0 : ℝ)..1,
        σ * ((kXXz 0 σ + kYXz 0 σ) ^ 2 + (kXYz 0 σ + kYYz 0 σ) ^ 2) = 0 := by
      have hcongr : ∫ σ in (0 : ℝ)..1,
          σ * (kXXz 0 σ * ((1 - σ) * a1' σ + (kXXz 0 σ + kXYz 0 σ) / (2 * σ)) +
            kXYz 0 σ * (-(1 + σ) * b1' σ - (kXXz 0 σ + kXYz 0 σ) / (2 * σ)) +
            kYXz 0 σ * (-(1 + σ) * c1' σ - (kYXz 0 σ + kYYz 0 σ) / (2 * σ)) +
            kYYz 0 σ * ((1 - σ) * d1' σ + (kYXz 0 σ + kYYz 0 σ) / (2 * σ))) =
          ∫ σ in (0 : ℝ)..1, (σ * (kXXz 0 σ ^ 2 + kXYz 0 σ ^ 2 + kYXz 0 σ ^ 2 + kYYz 0 σ ^ 2) -
            (1 / 2 : ℝ) * (σ * ((kXXz 0 σ + kYXz 0 σ) ^ 2 + (kXYz 0 σ + kYYz 0 σ) ^ 2))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ σ : ℝ ∂volume, σ ≠ (1 : ℝ) by rw [ae_iff]; simp] with σ hne hσ
        rw [Set.uIoc_of_le zero_le_one] at hσ
        have hp := hpde1 σ ⟨hσ.1, lt_of_le_of_ne hσ.2 hne⟩
        linear_combination σ * kXXz 0 σ * hp.1 + σ * kXYz 0 σ * hp.2.1 +
          σ * kYXz 0 σ * hp.2.2.1 + σ * kYYz 0 σ * hp.2.2.2
      have hsq_int : IntervalIntegrable
          (fun σ ↦ σ * (kXXz 0 σ ^ 2 + kXYz 0 σ ^ 2 + kYXz 0 σ ^ 2 + kYYz 0 σ ^ 2)) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ((continuousOn_id.fun_mul
          ((((hslice0 hkz_cont.1).fun_pow 2).fun_add ((hslice0 hkz_cont.2.1).fun_pow 2)).fun_add
            ((hslice0 hkz_cont.2.2.1).fun_pow 2) |>.fun_add
            ((hslice0 hkz_cont.2.2.2).fun_pow 2))).congr fun _ _ ↦ rfl).integrableOn_Icc
      rw [hcongr, intervalIntegral.integral_sub hsq_int (hsum_int.const_mul (1 / 2)),
        intervalIntegral.integral_const_mul] at hibp1; linarith
    have hsym_Ioo : ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
        kYXz 0 σ = -kXXz 0 σ ∧ kYYz 0 σ = -kXYz 0 σ := by
      have h0 := continuousOn_eq_zero_on_Ioo_of_integral_eq_zero zero_le_one
        (continuousOn_id.fun_mul
          ((((hslice0 hkz_cont.1).fun_add (hslice0 hkz_cont.2.2.1)).fun_pow 2).fun_add
          (((hslice0 hkz_cont.2.1).fun_add (hslice0 hkz_cont.2.2.2)).fun_pow 2)))
        (fun σ hσ ↦ mul_nonneg hσ.1 (by positivity)) hzero_int
      intro σ hσ
      have hsq : (kXXz 0 σ + kYXz 0 σ) ^ 2 + (kXYz 0 σ + kYYz 0 σ) ^ 2 = 0 :=
        (mul_eq_zero.mp (h0 σ hσ)).resolve_left hσ.1.ne'
      have h1 : kXXz 0 σ + kYXz 0 σ = 0 := sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (kXXz 0 σ + kYXz 0 σ), sq_nonneg (kXYz 0 σ + kYYz 0 σ)])
      have h2 : kXYz 0 σ + kYYz 0 σ = 0 := sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (kXXz 0 σ + kYXz 0 σ), sq_nonneg (kXYz 0 σ + kYYz 0 σ)])
      exact ⟨by linarith, by linarith⟩
    let H : ℝ → ℝ := fun σ ↦ (1 - σ) * kXXz 0 σ - (1 + σ) * kXYz 0 σ
    have hH_cont : ContinuousOn H (Set.Icc 0 1) :=
      ((continuousOn_const.fun_sub continuousOn_id).fun_mul (hslice0 hkz_cont.1)).fun_sub
        ((continuousOn_const.fun_add continuousOn_id).fun_mul (hslice0 hkz_cont.2.1))
    have hH_deriv : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H 0 σ := fun σ hσ ↦ by
      have h1 := ((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ)).fun_mul (hd1 σ hσ).1
      have h2 := ((hasDerivAt_const σ (1 : ℝ)).fun_add (hasDerivAt_id' σ)).fun_mul (hd1 σ hσ).2.1
      refine (h1.fun_sub h2).congr_deriv ?_
      have hp := hpde1 σ hσ; have hs := hsym_Ioo σ hσ
      linear_combination hp.1 + hp.2.1 - (1 / 2 : ℝ) * hs.1 - (1 / 2 : ℝ) * hs.2
    have hH_zero : ∀ σ ∈ Set.Icc (0 : ℝ) 1, H σ = 0 := fun σ hσ ↦ by
      have hconst : H σ = H 1 := by
        rcases eq_or_lt_of_le hσ.2 with rfl | hlt; · rfl
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope H hlt
          (hH_cont.mono fun s hs ↦ ⟨hσ.1.trans hs.1, hs.2⟩) fun s hs ↦
            (hH_deriv s ⟨hσ.1.trans_lt hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
        rw [(hH_deriv c ⟨hσ.1.trans_lt hc.1, hc.2⟩).deriv] at hslope
        linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
      rw [hconst]; simp [H, hb1_zero.1]
    let W : ℝ → ℝ := fun σ ↦ σ * Real.sqrt (1 - σ) / Real.sqrt (1 + σ) * kXXz 0 σ
    have hW_cont : ContinuousOn W (Set.Icc 0 1) :=
      ((continuousOn_id.fun_mul (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.fun_sub continuousOn_id))).div
        (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.fun_add continuousOn_id))
        fun σ hσ ↦ (Real.sqrt_pos.mpr (by dsimp; linarith [hσ.1])).ne').fun_mul
        (hslice0 hkz_cont.1)
    have hW_deriv : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W 0 σ := fun σ hσ ↦ by
      have h1m_pos : 0 < 1 - σ := sub_pos.mpr hσ.2
      have h1p_pos : 0 < 1 + σ := by linarith [hσ.1]
      have hd1m : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t)) (-1 / (2 * Real.sqrt (1 - σ))) σ :=
        ((Real.hasDerivAt_sqrt h1m_pos.ne').comp σ
          ((hasDerivAt_const σ (1 : ℝ)).fun_sub (hasDerivAt_id' σ))).congr_deriv (by ring)
      have hd1p : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t)) (1 / (2 * Real.sqrt (1 + σ))) σ :=
        ((Real.hasDerivAt_sqrt h1p_pos.ne').comp σ
          ((hasDerivAt_const σ (1 : ℝ)).fun_add (hasDerivAt_id' σ))).congr_deriv (by ring)
      have hdw : HasDerivAt (fun t ↦ t * Real.sqrt (1 - t) / Real.sqrt (1 + t))
          ((1 - σ - σ ^ 2) / ((1 + σ) * Real.sqrt (1 - σ) * Real.sqrt (1 + σ))) σ := by
        refine (((hasDerivAt_id' σ).fun_mul hd1m).div hd1p
          (Real.sqrt_pos.mpr h1p_pos).ne').congr_deriv ?_
        field_simp [h1m_pos.ne', h1p_pos.ne', (Real.sqrt_pos.mpr h1m_pos).ne',
          (Real.sqrt_pos.mpr h1p_pos).ne']
        rw [Real.sq_sqrt h1m_pos.le, Real.sq_sqrt h1p_pos.le]; ring
      refine (hdw.fun_mul (hd1 σ hσ).1).congr_deriv ?_
      have hp := (hpde1 σ hσ).1; have hs := (hsym_Ioo σ hσ).1
      have hH := hH_zero σ ⟨hσ.1.le, hσ.2.le⟩; dsimp [H] at hH
      have hode : (1 - σ) * a1' σ - kXXz 0 σ + (kXXz 0 σ + kXYz 0 σ) / (2 * σ) = 0 := by
        linear_combination hp - (1 / 2 : ℝ) * hs
      have hadd : (1 + σ) * (kXXz 0 σ + kXYz 0 σ) = 2 * kXXz 0 σ := by linarith
      have hode2 : (1 - σ) * σ * (1 + σ) * a1' σ + (1 - σ - σ ^ 2) * kXXz 0 σ = 0 := by
        have hmul : (1 + σ) * ((1 - σ) * a1' σ - kXXz 0 σ) +
            (1 + σ) * ((kXXz 0 σ + kXYz 0 σ) / (2 * σ)) = 0 := by
          linear_combination (1 + σ) * hode
        rw [show (1 + σ) * ((kXXz 0 σ + kXYz 0 σ) / (2 * σ)) =
            ((1 + σ) * (kXXz 0 σ + kXYz 0 σ)) / (2 * σ) by ring, hadd] at hmul
        field_simp [hσ.1.ne'] at hmul; linarith
      field_simp [hσ.1.ne', h1m_pos.ne', h1p_pos.ne', (Real.sqrt_pos.mpr h1m_pos).ne',
        (Real.sqrt_pos.mpr h1p_pos).ne']
      rw [Real.sq_sqrt h1m_pos.le]; linear_combination hode2
    have hW_zero : ∀ σ ∈ Set.Icc (0 : ℝ) 1, W σ = 0 := fun σ hσ ↦ by
      rcases eq_or_lt_of_le hσ.1 with rfl | hgt; · simp [W]
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope W hgt
        (hW_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans hσ.2⟩) fun s hs ↦
          (hW_deriv s ⟨hs.1, hs.2.trans_le hσ.2⟩).differentiableAt.differentiableWithinAt
      rw [(hW_deriv c ⟨hc.1, hc.2.trans_le hσ.2⟩).deriv] at hslope
      have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
      simp only [W, zero_mul, zero_div, sub_zero] at hsub; exact hsub
    have hIoo_zero : ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
        kXXz 0 σ = 0 ∧ kXYz 0 σ = 0 ∧ kYXz 0 σ = 0 ∧ kYYz 0 σ = 0 := fun σ hσ ↦ by
      have hW0 := hW_zero σ ⟨hσ.1.le, hσ.2.le⟩; dsimp [W] at hW0
      have ha0 : kXXz 0 σ = 0 := (mul_eq_zero.mp hW0).resolve_left
        (div_pos (mul_pos hσ.1 (Real.sqrt_pos.mpr (sub_pos.mpr hσ.2)))
          (Real.sqrt_pos.mpr (by linarith [hσ.1]))).ne'
      have hH0 := hH_zero σ ⟨hσ.1.le, hσ.2.le⟩; dsimp [H] at hH0
      have hb0 : kXYz 0 σ = 0 := (mul_eq_zero.mp (by
        rw [ha0] at hH0; linarith : (1 + σ) * kXYz 0 σ = 0)).resolve_left (by linarith [hσ.1])
      have hs := hsym_Ioo σ hσ
      exact ⟨ha0, hb0, by rw [hs.1, ha0, neg_zero], by rw [hs.2, hb0, neg_zero]⟩
    have hclose : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 1) →
        (∀ σ ∈ Set.Ioo (0 : ℝ) 1, f σ = 0) → ∀ σ ∈ Set.Icc (0 : ℝ) 1, f σ = 0 := fun hf h0 σ hσ ↦
      (Set.EqOn.of_subset_closure (fun s hs ↦ h0 s hs) hf continuousOn_const
        Set.Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])) hσ
    intro σ hσ
    exact ⟨hclose (hslice0 hkz_cont.1) (fun s hs ↦ (hIoo_zero s hs).1) σ hσ,
      hclose (hslice0 hkz_cont.2.1) (fun s hs ↦ (hIoo_zero s hs).2.1) σ hσ,
      hclose (hslice0 hkz_cont.2.2.1) (fun s hs ↦ (hIoo_zero s hs).2.2.1) σ hσ,
      hclose (hslice0 hkz_cont.2.2.2) (fun s hs ↦ (hIoo_zero s hs).2.2.2) σ hσ⟩
  let uXX : ℝ → ℝ → ℝ := fun z σ ↦ kXX z σ / z; let uXY : ℝ → ℝ → ℝ := fun z σ ↦ kXY z σ / z
  let uYX : ℝ → ℝ → ℝ := fun z σ ↦ kYX z σ / z; let uYY : ℝ → ℝ → ℝ := fun z σ ↦ kYY z σ / z
  have hsub : Set.Ioc 0 Z ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc 0 Z ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun q hq ↦ ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩
  have hdiv_cont : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f)
      (Set.Icc 0 Z ×ˢ Set.Icc 0 1) →
      ContinuousOn (Function.uncurry (fun z σ ↦ f z σ / z)) (Set.Ioc 0 Z ×ˢ Set.Icc 0 1) :=
    fun hf ↦ (hf.mono hsub).div continuousOn_fst fun q hq ↦ hq.1.1.ne'
  have hdz_cont : ∀ {f fz : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f)
      (Set.Icc 0 Z ×ˢ Set.Icc 0 1) → ContinuousOn (Function.uncurry fz)
      (Set.Icc 0 Z ×ˢ Set.Icc 0 1) →
      ContinuousOn (Function.uncurry (fun z σ ↦ (z * fz z σ - f z σ) / z ^ 2))
        (Set.Ioc 0 Z ×ˢ Set.Icc 0 1) := fun hf hfz ↦
    ((continuousOn_fst.fun_mul (hfz.mono hsub)).fun_sub (hf.mono hsub)).div
      (continuousOn_fst.fun_pow 2) fun q hq ↦ pow_ne_zero 2 hq.1.1.ne'
  have hvanish : Tendsto (fun z ↦ weightedTupleNormSq (uXX z) (uXY z) (uYX z) (uYY z))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ0 : ℝ := Real.sqrt (ε / 2)
    have hδ0_pos : 0 < δ0 := Real.sqrt_pos.mpr (half_pos hε)
    have hcomp_uc : ∀ {fz : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry fz)
        (Set.Icc 0 Z ×ˢ Set.Icc 0 1) → (∀ σ ∈ Set.Icc (0 : ℝ) 1, fz 0 σ = 0) →
        ∃ η > 0, ∀ t ∈ Set.Icc 0 Z, t < η → ∀ σ ∈ Set.Icc (0 : ℝ) 1, |fz t σ| < δ0 := by
      intro fz hfz hfz0
      obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hfz) δ0 hδ0_pos
      refine ⟨η, hη_pos, fun t ht htη σ hσ ↦ ?_⟩
      have hdist : dist (t, σ) (0, σ) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        simpa [Real.dist_eq, abs_of_nonneg ht.1] using htη
      simpa [Function.uncurry, Real.dist_eq, hfz0 σ hσ] using
        hη (t, σ) ⟨ht, hσ⟩ (0, σ) ⟨⟨le_rfl, hZ.le⟩, hσ⟩ hdist
    obtain ⟨η1, hη1, hb1⟩ := hcomp_uc hkz_cont.1 (fun σ hσ ↦ (hk1_zero σ hσ).1)
    obtain ⟨η2, hη2, hb2⟩ := hcomp_uc hkz_cont.2.1 (fun σ hσ ↦ (hk1_zero σ hσ).2.1)
    obtain ⟨η3, hη3, hb3⟩ := hcomp_uc hkz_cont.2.2.1 (fun σ hσ ↦ (hk1_zero σ hσ).2.2.1)
    obtain ⟨η4, hη4, hb4⟩ := hcomp_uc hkz_cont.2.2.2 (fun σ hσ ↦ (hk1_zero σ hσ).2.2.2)
    let η : ℝ := min (min η1 η2) (min (min η3 η4) Z)
    have hη_pos : 0 < η := lt_min (lt_min hη1 hη2) (lt_min (lt_min hη3 hη4) hZ)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hη_pos)] with z hz0 hzη
    have hz_mem : z ∈ Set.Ioo 0 Z :=
      ⟨hz0, hzη.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hmvt_bnd : ∀ (f fz : ℝ → ℝ → ℝ) {ηi : ℝ}, η ≤ ηi →
        ContinuousOn (Function.uncurry f) (Set.Icc 0 Z ×ˢ Set.Icc 0 1) →
        (∀ t ∈ Set.Icc 0 Z, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun u ↦ f u σ) (fz t σ) (Set.Icc 0 Z) t) →
        (∀ σ ∈ Set.Icc (0 : ℝ) 1, f 0 σ = 0) →
        (∀ t ∈ Set.Icc 0 Z, t < ηi → ∀ σ ∈ Set.Icc (0 : ℝ) 1, |fz t σ| < δ0) →
        ∀ σ ∈ Set.Icc (0 : ℝ) 1, |f z σ / z| ≤ δ0 := fun f fz {_} hηi hf hdf hf0 hbi σ hσ ↦ by
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ f t σ) (fun t ↦ fz t σ)
        hz0 (hf.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦
          ⟨⟨hu.1, hu.2.trans hz_mem.2.le⟩, hσ⟩) fun u hu ↦
        (hdf u ⟨hu.1.le, hu.2.le.trans hz_mem.2.le⟩ σ hσ).hasDerivAt
          (Icc_mem_nhds hu.1 (hu.2.trans hz_mem.2))
      rw [show f z σ / z = fz c σ by simpa [hf0 σ hσ] using hslope.symm]
      exact (hbi c ⟨hc.1.le, hc.2.le.trans hz_mem.2.le⟩ (hc.2.trans (hzη.trans_le hηi)) σ hσ).le
    have hu1 := hmvt_bnd kXX kXXz ((min_le_left _ _).trans (min_le_left _ _)) hk_cont.1
      (fun t ht σ hσ ↦ (hdz t ht σ hσ).1) (fun σ hσ ↦ (hk0 σ hσ).1) hb1
    have hu2 := hmvt_bnd kXY kXYz ((min_le_left _ _).trans (min_le_right _ _)) hk_cont.2.1
      (fun t ht σ hσ ↦ (hdz t ht σ hσ).2.1) (fun σ hσ ↦ (hk0 σ hσ).2.1) hb2
    have hu3 := hmvt_bnd kYX kYXz ((min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_left _ _))) hk_cont.2.2.1 (fun t ht σ hσ ↦ (hdz t ht σ hσ).2.2.1)
      (fun σ hσ ↦ (hk0 σ hσ).2.2.1) hb3
    have hu4 := hmvt_bnd kYY kYYz ((min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_right _ _))) hk_cont.2.2.2 (fun t ht σ hσ ↦ (hdz t ht σ hσ).2.2.2)
      (fun σ hσ ↦ (hk0 σ hσ).2.2.2) hb4
    rw [Real.dist_eq, sub_zero, abs_of_nonneg weightedTupleNormSq_nonneg, weightedTupleNormSq_def]
    have hslice_c : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f)
        (Set.Icc 0 Z ×ˢ Set.Icc 0 1) → ContinuousOn (fun σ ↦ f z σ / z) (Set.Icc 0 1) := fun hf ↦
      ((hdiv_cont hf).comp (continuousOn_const.prodMk continuousOn_id)
        fun σ hσ ↦ ⟨⟨hz_mem.1, hz_mem.2.le⟩, hσ⟩).congr fun _ _ ↦ rfl
    have hslice_u : ContinuousOn
        (fun σ ↦ σ * (uXX z σ ^ 2 + uXY z σ ^ 2 + uYX z σ ^ 2 + uYY z σ ^ 2)) (Set.Icc 0 1) :=
      (continuousOn_id.fun_mul ((((hslice_c hk_cont.1).fun_pow 2).fun_add
        ((hslice_c hk_cont.2.1).fun_pow 2)).fun_add
        ((hslice_c hk_cont.2.2.1).fun_pow 2) |>.fun_add
        ((hslice_c hk_cont.2.2.2).fun_pow 2))).congr fun _ _ ↦ rfl
    have hint_le : ∫ σ in (0 : ℝ)..1,
        σ * (uXX z σ ^ 2 + uXY z σ ^ 2 + uYX z σ ^ 2 + uYY z σ ^ 2) ≤
        ∫ σ in (0 : ℝ)..1, (4 * δ0 ^ 2 * σ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          hslice_u.integrableOn_Icc)
        ((continuous_const.fun_mul continuous_id).intervalIntegrable 0 1) fun σ hσ ↦ ?_
      have hsq : ∀ {v : ℝ}, |v| ≤ δ0 → v ^ 2 ≤ δ0 ^ 2 := fun hv ↦ by
        simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg hδ0_pos.le])
      nlinarith [hσ.1, hsq (hu1 σ hσ), hsq (hu2 σ hσ), hsq (hu3 σ hσ), hsq (hu4 σ hσ)]
    have hcalc : ∫ σ in (0 : ℝ)..1, (4 * δ0 ^ 2 * σ) = 2 * δ0 ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    linarith [Real.sq_sqrt (half_pos hε).le]
  have hu_zero := physical_kernel_unique 1 hZ
    ⟨hdiv_cont hk_cont.1, hdiv_cont hk_cont.2.1, hdiv_cont hk_cont.2.2.1, hdiv_cont hk_cont.2.2.2⟩
    ⟨hdz_cont hk_cont.1 hkz_cont.1, hdz_cont hk_cont.2.1 hkz_cont.2.1,
     hdz_cont hk_cont.2.2.1 hkz_cont.2.2.1, hdz_cont hk_cont.2.2.2 hkz_cont.2.2.2⟩
    ⟨hdiv_cont hks_cont.1, hdiv_cont hks_cont.2.1,
     hdiv_cont hks_cont.2.2.1, hdiv_cont hks_cont.2.2.2⟩
    (fun z hz σ hσ ↦ by
      have hd := hdz z ⟨hz.1.le, hz.2.le⟩ σ hσ
      have hdiv_d : ∀ {f fz : ℝ → ℝ → ℝ},
          HasDerivWithinAt (fun t ↦ f t σ) (fz z σ) (Set.Icc 0 Z) z →
          HasDerivAt (fun t ↦ f t σ / t) ((z * fz z σ - f z σ) / z ^ 2) z := fun h ↦
        ((h.hasDerivAt (Icc_mem_nhds hz.1 hz.2)).div (hasDerivAt_id' z) hz.1.ne').congr_deriv
          (by ring)
      exact ⟨hdiv_d hd.1, hdiv_d hd.2.1, hdiv_d hd.2.2.1, hdiv_d hd.2.2.2⟩)
    (fun z hz σ hσ ↦ ⟨(hds z hz σ hσ).1.div_const z, (hds z hz σ hσ).2.1.div_const z,
      (hds z hz σ hσ).2.2.1.div_const z, (hds z hz σ hσ).2.2.2.div_const z⟩)
    (fun z hz ↦ ⟨by show kXY z 1 / z = 0; rw [(hdiag z ⟨hz.1.le, hz.2.le⟩).1, zero_div],
      by show kYX z 1 / z = 0; rw [(hdiag z ⟨hz.1.le, hz.2.le⟩).2, zero_div]⟩)
    (fun z hz σ hσ ↦ by
      have hp := hpde z hz σ hσ
      have h1 : z * ((z * kXXz z σ - kXX z σ) / z ^ 2) + (1 - σ) * (kXXs z σ / z) -
          (1 / 2 : ℝ) * (kXX z σ / z) + (kXX z σ / z + kXY z σ / z) / (2 * σ) +
          Real.exp (-2 * (1 : ℝ) * z) / 2 * (kYX z σ / z) = 0 := by
        have := hp.1; rw [show -2 * (1 : ℝ) * z = -2 * z by ring]
        field_simp [hz.1.ne', hσ.1.ne'] at this ⊢; linarith
      have h2 : z * ((z * kXYz z σ - kXY z σ) / z ^ 2) - (1 + σ) * (kXYs z σ / z) -
          (1 / 2 : ℝ) * (kXY z σ / z) - (kXX z σ / z + kXY z σ / z) / (2 * σ) +
          Real.exp (-2 * (1 : ℝ) * z) / 2 * (kYY z σ / z) = 0 := by
        have := hp.2.1; rw [show -2 * (1 : ℝ) * z = -2 * z by ring]
        field_simp [hz.1.ne', hσ.1.ne'] at this ⊢; linarith
      have h3 : z * ((z * kYXz z σ - kYX z σ) / z ^ 2) - (1 + σ) * (kYXs z σ / z) -
          (1 / 2 : ℝ) * (kYX z σ / z) - (kYX z σ / z + kYY z σ / z) / (2 * σ) +
          Real.exp (2 * (1 : ℝ) * z) / 2 * (kXX z σ / z) = 0 := by
        have := hp.2.2.1; rw [show 2 * (1 : ℝ) * z = 2 * z by ring]
        field_simp [hz.1.ne', hσ.1.ne'] at this ⊢; linarith
      have h4 : z * ((z * kYYz z σ - kYY z σ) / z ^ 2) + (1 - σ) * (kYYs z σ / z) -
          (1 / 2 : ℝ) * (kYY z σ / z) + (kYX z σ / z + kYY z σ / z) / (2 * σ) +
          Real.exp (2 * (1 : ℝ) * z) / 2 * (kXY z σ / z) = 0 := by
        have := hp.2.2.2; rw [show 2 * (1 : ℝ) * z = 2 * z by ring]
        field_simp [hz.1.ne', hσ.1.ne'] at this ⊢; linarith
      exact ⟨h1, h2, h3, h4⟩)
    hvanish
  have hIoo_k : ∀ z ∈ Set.Ioo 0 Z, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      kXX z σ = 0 ∧ kXY z σ = 0 ∧ kYX z σ = 0 ∧ kYY z σ = 0 := fun z hz σ hσ ↦ by
    have h := hu_zero z hz σ hσ
    exact ⟨(div_eq_zero_iff.mp h.1).resolve_right hz.1.ne',
      (div_eq_zero_iff.mp h.2.1).resolve_right hz.1.ne',
      (div_eq_zero_iff.mp h.2.2.1).resolve_right hz.1.ne',
      (div_eq_zero_iff.mp h.2.2.2).resolve_right hz.1.ne'⟩
  have hclose_z : ∀ {f : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry f)
      (Set.Icc 0 Z ×ˢ Set.Icc 0 1) → ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      (∀ t ∈ Set.Ioo 0 Z, f t σ = 0) → f Z σ = 0 := fun hf σ hσ h0 ↦
    (Set.EqOn.of_subset_closure (fun t ht ↦ h0 t ht) (hf.comp (continuousOn_id.prodMk
      continuousOn_const) fun t ht ↦ ⟨ht, hσ⟩) continuousOn_const Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo hZ.ne])) ⟨hZ.le, le_rfl⟩
  intro z hz σ hσ
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos; · exact hk0 σ hσ
  rcases eq_or_lt_of_le hz.2 with hZ_eq | hz_lt
  · rw [hZ_eq]
    exact ⟨hclose_z hk_cont.1 σ hσ (fun t ht ↦ (hIoo_k t ht σ hσ).1),
      hclose_z hk_cont.2.1 σ hσ (fun t ht ↦ (hIoo_k t ht σ hσ).2.1),
      hclose_z hk_cont.2.2.1 σ hσ (fun t ht ↦ (hIoo_k t ht σ hσ).2.2.1),
      hclose_z hk_cont.2.2.2 σ hσ (fun t ht ↦ (hIoo_k t ht σ hσ).2.2.2)⟩
  · exact hIoo_k z ⟨hz_pos, hz_lt⟩ σ hσ

/-- Theorem~\ref{prop:existence} (Kernel well-posedness): for every $\lambda \in \mathbb{R}$,
the constructed physical kernels `(kernelXX lam, kernelXY lam, kernelYX lam, kernelYY lam)` are
$C^1$ on $(0, \infty)^2$, solve the PDE system \eqref{eq:Ksystem} (`eq:Kxx`--`eq:Kyy`) on
$0 < \hat{y} < \hat{x} < 2$, satisfy the diagonal data \eqref{eq:Kdiag}, diagonal constancy
\eqref{eq:diagconst}, branch-selection condition \eqref{eq:branchcond}, and the square-root bound
\eqref{eq:Kbound} $|K^{\xi\xi}| + |K^{\xi\eta}| + |K^{\eta\xi}| + |K^{\eta\eta}| \le
C_\lambda \sqrt{\hat{y}/\hat{x}}$. Uniqueness holds in both scaled and physical coordinates via
`scaled_kernel_unique` and `physical_kernel_unique`. -/
theorem kernel_well_posedness (lam : ℝ) :
    let Ω : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0
    (ContDiffOn ℝ 1 (Function.uncurry (kernelXX lam)) Ω ∧
     ContDiffOn ℝ 1 (Function.uncurry (kernelXY lam)) Ω ∧
     ContDiffOn ℝ 1 (Function.uncurry (kernelYX lam)) Ω ∧
     ContDiffOn ℝ 1 (Function.uncurry (kernelYY lam)) Ω) ∧
    (∀ xh yh : ℝ, 0 < yh → yh < xh → xh < 2 →
      deriv (fun x ↦ kernelXX lam x yh) xh + deriv (fun y ↦ kernelXX lam xh y) yh =
        -(1 / (2 * yh)) * kernelXY lam xh yh -
          (Real.exp (-2 * lam * xh) / (2 * xh)) * kernelYX lam xh yh ∧
      deriv (fun x ↦ kernelXY lam x yh) xh - deriv (fun y ↦ kernelXY lam xh y) yh =
        (1 / (2 * yh)) * kernelXX lam xh yh -
          (Real.exp (-2 * lam * xh) / (2 * xh)) * kernelYY lam xh yh ∧
      deriv (fun x ↦ kernelYX lam x yh) xh - deriv (fun y ↦ kernelYX lam xh y) yh =
        (1 / (2 * yh)) * kernelYY lam xh yh -
          (Real.exp (2 * lam * xh) / (2 * xh)) * kernelXX lam xh yh ∧
      deriv (fun x ↦ kernelYY lam x yh) xh + deriv (fun y ↦ kernelYY lam xh y) yh =
        -(1 / (2 * yh)) * kernelYX lam xh yh -
          (Real.exp (2 * lam * xh) / (2 * xh)) * kernelXY lam xh yh) ∧
    (∀ xh : ℝ, 0 < xh → xh < 2 →
      kernelXY lam xh xh = (Real.exp (-2 * lam * xh) - 1) / (4 * xh) ∧
      kernelYX lam xh xh = (Real.exp (2 * lam * xh) - 1) / (4 * xh) ∧
      kernelXX lam xh xh = lam / 2 ∧
      kernelYY lam xh xh = -lam / 2) ∧
    (∀ z : ℝ, scaledKXX z 0 + scaledKXY z 0 = 0 ∧ scaledKYX z 0 + scaledKYY z 0 = 0) ∧
    (∃ C > 0, ∀ xh yh : ℝ, 0 < xh → xh ≤ 2 → 0 ≤ yh → yh ≤ xh →
      |kernelXX lam xh yh| + |kernelXY lam xh yh| +
        |kernelYX lam xh yh| + |kernelYY lam xh yh| ≤ C * Real.sqrt (yh / xh)) :=
  ⟨kernel_contDiffOn lam, fun _ _ hyh hyx _ ↦ ⟨kernel_pde_xx lam (hyh.trans hyx) hyh,
      kernel_pde_xy lam (hyh.trans hyx) hyh, kernel_pde_yx lam (hyh.trans hyx) hyh,
      kernel_pde_yy lam (hyh.trans hyx) hyh⟩,
    fun _ hxh _ ↦ ⟨kernelXY_diag lam hxh, kernelYX_diag lam hxh,
      kernelXX_diag lam hxh, kernelYY_diag lam hxh⟩,
    scaledK_branchcond, kernel_abs_le_sqrt lam⟩

end Papers.arxiv_2609_14947
