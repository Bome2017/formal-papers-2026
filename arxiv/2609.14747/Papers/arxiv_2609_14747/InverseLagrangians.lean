module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Watkins, Gene Chen, "A Canonical
   Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System", arXiv:2609.14747 (v1),
   https://arxiv.org/abs/2609.14747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2609_14747.Hamiltonian
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Previous Inverse-Problem Lotka-Volterra Lagrangians

Formalizes Section 4.1 of Dima Watkins and Gene Chen, *"A Canonical Lagrangian Formulation of the
Two-Dimensional Lotka-Volterra System"* (`arXiv:2609.14747v1`), covering the historical
inverse-problem Lagrangians of Pham (2022), Fernández-Núñez (1998), and Paine (1982) and their
Euler-Lagrange equations with respect to both species coordinates.

## Main declarations

- `Papers.«arxiv-2609.14747».phamLagrangian`: Pham's (2022) second-order inverse-problem
  Lagrangian (Section 4.1, Eq. 14) and its Euler-Lagrange identities
  `eulerLagrange1D_phamLagrangian_fst`, `eulerLagrange1D_phamLagrangian_snd`.
- `Papers.«arxiv-2609.14747».nunezLagrangian`: Fernández-Núñez's (1998) first-order Lagrangian
  (Section 4.1, Eq. 16) and its exact equivalence `eulerLagrange1D_nunezLagrangian_eq_zero_iff`
  with the Lotka-Volterra system (`\beta = \delta = 1`).
- `Papers.«arxiv-2609.14747».paineLagrangian`: Paine's (1982) singular first-order Lagrangian
  (Section 4.1, Eq. 18) and its exact equivalence `eulerLagrange1D_paineLagrangian_eq_zero_iff`
  with the normalized Lotka-Volterra system (`\alpha = \beta = \gamma = \delta = 1`).

## Source correspondence

- `main.tex`, Section 4.1 (`\label{sec:prevous-lagrangian-work}`), Eqs. (13)–(18) (in particular
  $L_{\mathrm{Pham}}$ in Eq. 14, $L_{\mathrm{Nunez}}$ in Eq. 16, and $L_{\mathrm{Paine}}$ in
  Eq. 18).
- Note on Eq. (14): In `main.tex` (`L_{\mathrm{Pham}}`, Eq. 14), the printed Lagrangian omits the
  velocity integrating/coupling factor from Pham (2022), so its Euler-Lagrange expression along a
  positive solution of `\dot{w}_1 = w_1 (a + b w_2), \dot{w}_2 = w_2 (A + B w_1)` evaluates to
  `\dot{w}_1 (A + B w_1) / w_1^2` rather than `0`. See
  `eulerLagrange1D_phamLagrangian_on_lvSolution` and `phamLagrangian_not_vanishes_on_lv_example`.
-/

public section

namespace Papers.arxiv_2609_14747

noncomputable section

/-! ### Section 4.1: Previous Inverse-Problem Lagrangians -/

/-- Second-order inverse-problem Lagrangian of Pham (2022) for the generalized Lotka-Volterra
system `\dot{w}_1 = w_1 (a + b w_2), \dot{w}_2 = w_2 (A + B w_1)`. -/
@[expose] def phamLagrangian (a b A B w₁ w₂ dw₁ dw₂ : ℝ) : ℝ :=
  1 / 2 * (dw₁ / w₁) ^ 2 + 1 / 2 * (dw₂ / w₂) ^ 2 -
    a * (B * w₁ + A * Real.log |w₁|) - A * (b * w₂ + a * Real.log |w₂|)

theorem phamLagrangian_def (a b A B w₁ w₂ dw₁ dw₂ : ℝ) :
    phamLagrangian a b A B w₁ w₂ dw₁ dw₂ =
      1 / 2 * (dw₁ / w₁) ^ 2 + 1 / 2 * (dw₂ / w₂) ^ 2 -
        a * (B * w₁ + A * Real.log |w₁|) - A * (b * w₂ + a * Real.log |w₂|) :=
  rfl

/-- First-order inverse-problem Lagrangian of Fernández-Núñez (1998) for the Lotka-Volterra
system `\dot{x} = x(a - y), \dot{y} = -y(b - x)` (`\beta = \delta = 1`). -/
@[expose] def nunezLagrangian (a b x y dx dy : ℝ) : ℝ :=
  1 / 2 * (Real.log |y| / x) * dx - 1 / 2 * (Real.log |x| / y) * dy -
    (a * Real.log |y| + b * Real.log |x| - x - y)

theorem nunezLagrangian_def (a b x y dx dy : ℝ) :
    nunezLagrangian a b x y dx dy =
      1 / 2 * (Real.log |y| / x) * dx - 1 / 2 * (Real.log |x| / y) * dy -
        (a * Real.log |y| + b * Real.log |x| - x - y) :=
  rfl

/-- Singular first-order Lagrangian of Paine (1982) for the normalized Lotka-Volterra system
`\dot{x}_1 = x_1 - x_1 x_2, \dot{x}_2 = -x_2 + x_1 x_2` (`\alpha = \beta = \gamma = \delta = 1`). -/
@[expose] def paineLagrangian (x₁ x₂ dx₁ dx₂ : ℝ) : ℝ :=
  Real.exp (-(x₁ + x₂)) *
      ((x₁ * dx₂ - x₂ * dx₁) / (x₁ + x₂) +
        (x₁ * dx₂ - x₂ * dx₁) / (x₁ + x₂) ^ 2 - x₁ * x₂) +
    (x₂ * dx₁ - x₁ * dx₂) / (x₁ + x₂) ^ 2

theorem paineLagrangian_def (x₁ x₂ dx₁ dx₂ : ℝ) :
    paineLagrangian x₁ x₂ dx₁ dx₂ =
      Real.exp (-(x₁ + x₂)) *
          ((x₁ * dx₂ - x₂ * dx₁) / (x₁ + x₂) +
            (x₁ * dx₂ - x₂ * dx₁) / (x₁ + x₂) ^ 2 - x₁ * x₂) +
        (x₂ * dx₁ - x₁ * dx₂) / (x₁ + x₂) ^ 2 :=
  rfl

/-- Along positive trajectories `(x, y)`, the Euler-Lagrange expression of `nunezLagrangian` with
respect to `x` is `(\dot{y} + y(b - x)) / (x y)`, recovering `\dot{y} = -y(b - x)`. -/
theorem eulerLagrange1D_nunezLagrangian_fst {a b : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : 0 < x t) (hy : 0 < y t) (hcy : ContinuousAt y t)
    (hdx : DifferentiableAt ℝ x t) (hdy : DifferentiableAt ℝ y t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ nunezLagrangian a b q (y s) v (deriv y s)) x t =
      (deriv y t + y t * (b - x t)) / (x t * y t) := by
  have hx0 : x t ≠ 0 := hx.ne'
  have hy0 : y t ≠ 0 := hy.ne'
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun : TauCeti.lagrangianMomentum
      (fun (v, q, s) ↦ nunezLagrangian a b q (y s) v (deriv y s)) x =
      fun s ↦ 1 / 2 * (Real.log |y s| / x s) := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt
        (fun w ↦ 1 / 2 * (Real.log |y s| / x s) * w -
          1 / 2 * (Real.log |x s| / y s) * deriv y s -
          (a * Real.log |y s| + b * Real.log |x s| - x s - y s))
        (1 / 2 * (Real.log |y s| / x s) * 1 - 0 - 0) (deriv x s) :=
      (((hasDerivAt_id (deriv x s)).const_mul (1 / 2 * (Real.log |y s| / x s))).fun_sub
        (hasDerivAt_const (deriv x s) (1 / 2 * (Real.log |x s| / y s) * deriv y s))).fun_sub
        (hasDerivAt_const (deriv x s) (a * Real.log |y s| + b * Real.log |x s| - x s - y s))
    change deriv (fun w ↦ 1 / 2 * (Real.log |y s| / x s) * w -
      1 / 2 * (Real.log |x s| / y s) * deriv y s -
      (a * Real.log |y s| + b * Real.log |x s| - x s - y s)) (deriv x s) = _
    rw [hd.deriv]
    ring
  rw [hmom_fun]
  have hmom_ev : (fun s ↦ 1 / 2 * (Real.log |y s| / x s)) =ᶠ[nhds t]
      (fun s ↦ 1 / 2 * (Real.log (y s) / x s)) := by
    filter_upwards [hcy.eventually (Ioi_mem_nhds hy)] with s hs
    rw [abs_of_pos hs]
  have hmom_deriv : HasDerivAt (fun s ↦ 1 / 2 * (Real.log (y s) / x s))
      (1 / 2 * ((deriv y t / y t * x t - Real.log (y t) * deriv x t) / x t ^ 2)) t := by
    have hlogy : HasDerivAt (fun s ↦ Real.log (y s)) (deriv y t / y t) t :=
      hdy.hasDerivAt.log hy0
    exact (hlogy.div hdx.hasDerivAt hx0).const_mul (1 / 2)
  have hdt : deriv (fun s ↦ 1 / 2 * (Real.log |y s| / x s)) t =
      1 / 2 * ((deriv y t / y t * x t - Real.log (y t) * deriv x t) / x t ^ 2) := by
    rw [hmom_ev.deriv_eq, hmom_deriv.deriv]
  have hpos_ev : (fun q ↦ nunezLagrangian a b q (y t) (deriv x t) (deriv y t)) =ᶠ[nhds (x t)]
      (fun q ↦ 1 / 2 * (Real.log (y t) / q) * deriv x t -
        1 / 2 * (Real.log q / y t) * deriv y t -
        (a * Real.log (y t) + b * Real.log q - q - y t)) := by
    filter_upwards [Ioi_mem_nhds hx] with q hq
    simp [nunezLagrangian_def, abs_of_pos hq, abs_of_pos hy]
  have hpos_deriv : HasDerivAt
      (fun q ↦ 1 / 2 * (Real.log (y t) / q) * deriv x t -
        1 / 2 * (Real.log q / y t) * deriv y t -
        (a * Real.log (y t) + b * Real.log q - q - y t))
      (1 / 2 * (-Real.log (y t) / x t ^ 2) * deriv x t -
        1 / 2 * ((x t)⁻¹ / y t) * deriv y t -
        (0 + b * (x t)⁻¹ - 1 - 0)) (x t) := by
    have h1 : HasDerivAt (fun q : ℝ ↦ Real.log (y t) / q) (-Real.log (y t) / x t ^ 2) (x t) := by
      convert (hasDerivAt_inv hx0).const_mul (Real.log (y t)) using 1
      · ring_nf
      · field_simp
    have h2 : HasDerivAt (fun q : ℝ ↦ Real.log q / y t) ((x t)⁻¹ / y t) (x t) :=
      (Real.hasDerivAt_log hx0).div_const (y t)
    have h3 : HasDerivAt (fun q ↦ a * Real.log (y t) + b * Real.log q - q - y t)
        (0 + b * (x t)⁻¹ - 1 - 0) (x t) :=
      (((hasDerivAt_const (x t) (a * Real.log (y t))).fun_add
        ((Real.hasDerivAt_log hx0).const_mul b)).fun_sub (hasDerivAt_id (x t))).fun_sub
        (hasDerivAt_const (x t) (y t))
    exact (((h1.const_mul (1 / 2)).mul_const (deriv x t)).fun_sub
      ((h2.const_mul (1 / 2)).mul_const (deriv y t))).fun_sub h3
  have hdq : deriv (fun q ↦ nunezLagrangian a b q (y t) (deriv x t) (deriv y t)) (x t) =
      1 / 2 * (-Real.log (y t) / x t ^ 2) * deriv x t -
        1 / 2 * ((x t)⁻¹ / y t) * deriv y t -
        (0 + b * (x t)⁻¹ - 1 - 0) := by
    rw [hpos_ev.deriv_eq, hpos_deriv.deriv]
  change deriv (fun s ↦ 1 / 2 * (Real.log |y s| / x s)) t -
    deriv (fun q ↦ nunezLagrangian a b q (y t) (deriv x t) (deriv y t)) (x t) = _
  rw [hdt, hdq]
  field_simp
  ring

/-- Along positive trajectories `(w_1, w_2)`, the Euler-Lagrange expression of `phamLagrangian`
with respect to `w_1` equals
`(\ddot{w}_1 - \dot{w}_1^2 / w_1 + a w_1 (A + B w_1)) / w_1^2`. -/
theorem eulerLagrange1D_phamLagrangian_fst {a b A B : ℝ} {w₁ w₂ : ℝ → ℝ} {t : ℝ}
    (hw₁ : 0 < w₁ t)
    (hdw₁ : DifferentiableAt ℝ w₁ t) (hddw₁ : DifferentiableAt ℝ (deriv w₁) t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ phamLagrangian a b A B q (w₂ s) v (deriv w₂ s)) w₁ t =
      (deriv (deriv w₁) t - (deriv w₁ t) ^ 2 / w₁ t + a * w₁ t * (A + B * w₁ t)) / w₁ t ^ 2 := by
  have hw0 : w₁ t ≠ 0 := hw₁.ne'
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun : TauCeti.lagrangianMomentum
      (fun (v, q, s) ↦ phamLagrangian a b A B q (w₂ s) v (deriv w₂ s)) w₁ =
      fun s ↦ deriv w₁ s / w₁ s ^ 2 := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt
        (fun v ↦ 1 / 2 * (v / w₁ s) ^ 2 + 1 / 2 * (deriv w₂ s / w₂ s) ^ 2 -
          a * (B * w₁ s + A * Real.log |w₁ s|) - A * (b * w₂ s + a * Real.log |w₂ s|))
        (1 / 2 * (2 * (deriv w₁ s / w₁ s) ^ 1 * (1 / w₁ s)) + 0 - 0 - 0) (deriv w₁ s) := by
      have hdiv : HasDerivAt (fun v : ℝ ↦ v / w₁ s) (1 / w₁ s) (deriv w₁ s) :=
        (hasDerivAt_id (deriv w₁ s)).div_const (w₁ s)
      exact ((((hdiv.pow 2).const_mul (1 / 2)).fun_add
        (hasDerivAt_const (deriv w₁ s) (1 / 2 * (deriv w₂ s / w₂ s) ^ 2))).fun_sub
        (hasDerivAt_const (deriv w₁ s) (a * (B * w₁ s + A * Real.log |w₁ s|)))).fun_sub
        (hasDerivAt_const (deriv w₁ s) (A * (b * w₂ s + a * Real.log |w₂ s|)))
    change deriv (fun v ↦ 1 / 2 * (v / w₁ s) ^ 2 + 1 / 2 * (deriv w₂ s / w₂ s) ^ 2 -
      a * (B * w₁ s + A * Real.log |w₁ s|) - A * (b * w₂ s + a * Real.log |w₂ s|))
      (deriv w₁ s) = _
    rw [hd.deriv]
    ring
  rw [hmom_fun]
  have hsq : HasDerivAt (fun s ↦ w₁ s ^ 2) (2 * w₁ t ^ 1 * deriv w₁ t) t :=
    hdw₁.hasDerivAt.pow 2
  have hdt : deriv (fun s ↦ deriv w₁ s / w₁ s ^ 2) t =
      (deriv (deriv w₁) t * w₁ t ^ 2 - deriv w₁ t * (2 * w₁ t ^ 1 * deriv w₁ t)) /
        (w₁ t ^ 2) ^ 2 :=
    (hddw₁.hasDerivAt.div hsq (pow_ne_zero 2 hw0)).deriv
  have hpos_ev : (fun q ↦ phamLagrangian a b A B q (w₂ t) (deriv w₁ t) (deriv w₂ t)) =ᶠ[nhds (w₁ t)]
      (fun q ↦ 1 / 2 * (deriv w₁ t / q) ^ 2 + 1 / 2 * (deriv w₂ t / w₂ t) ^ 2 -
        a * (B * q + A * Real.log q) - A * (b * w₂ t + a * Real.log |w₂ t|)) := by
    filter_upwards [Ioi_mem_nhds hw₁] with q hq
    simp [phamLagrangian_def, abs_of_pos hq]
  have hpos_deriv : HasDerivAt
      (fun q ↦ 1 / 2 * (deriv w₁ t / q) ^ 2 + 1 / 2 * (deriv w₂ t / w₂ t) ^ 2 -
        a * (B * q + A * Real.log q) - A * (b * w₂ t + a * Real.log |w₂ t|))
      (1 / 2 * (2 * (deriv w₁ t / w₁ t) ^ 1 * (-deriv w₁ t / w₁ t ^ 2)) + 0 -
        a * (B * 1 + A * (w₁ t)⁻¹) - 0) (w₁ t) := by
    have hdiv : HasDerivAt (fun q : ℝ ↦ deriv w₁ t / q) (-deriv w₁ t / w₁ t ^ 2) (w₁ t) := by
      convert (hasDerivAt_inv hw0).const_mul (deriv w₁ t) using 1
      · ring_nf
      · field_simp
    have hpot : HasDerivAt (fun q ↦ a * (B * q + A * Real.log q))
        (a * (B * 1 + A * (w₁ t)⁻¹)) (w₁ t) :=
      (((hasDerivAt_id (w₁ t)).const_mul B).fun_add
        ((Real.hasDerivAt_log hw0).const_mul A)).const_mul a
    exact ((((hdiv.pow 2).const_mul (1 / 2)).fun_add
      (hasDerivAt_const (w₁ t) (1 / 2 * (deriv w₂ t / w₂ t) ^ 2))).fun_sub hpot).fun_sub
      (hasDerivAt_const (w₁ t) (A * (b * w₂ t + a * Real.log |w₂ t|)))
  have hdq : deriv (fun q ↦ phamLagrangian a b A B q (w₂ t) (deriv w₁ t) (deriv w₂ t)) (w₁ t) =
      1 / 2 * (2 * (deriv w₁ t / w₁ t) ^ 1 * (-deriv w₁ t / w₁ t ^ 2)) + 0 -
        a * (B * 1 + A * (w₁ t)⁻¹) - 0 := by
    rw [hpos_ev.deriv_eq, hpos_deriv.deriv]
  change deriv (fun s ↦ deriv w₁ s / w₁ s ^ 2) t -
    deriv (fun q ↦ phamLagrangian a b A B q (w₂ t) (deriv w₁ t) (deriv w₂ t)) (w₁ t) = _
  rw [hdt, hdq]
  field_simp
  ring

/-- Along trajectories with `x_1 + x_2 \ne 0`, the Euler-Lagrange expression of `paineLagrangian`
with respect to `x_1` equals `e^{-(x_1 + x_2)} (\dot{x}_2 + x_2 - x_1 x_2)`. -/
theorem eulerLagrange1D_paineLagrangian_fst {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (hs : x₁ t + x₂ t ≠ 0)
    (hdx₁ : DifferentiableAt ℝ x₁ t) (hdx₂ : DifferentiableAt ℝ x₂ t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ paineLagrangian q (x₂ s) v (deriv x₂ s)) x₁ t =
      Real.exp (-(x₁ t + x₂ t)) * (deriv x₂ t + x₂ t - x₁ t * x₂ t) := by
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun : TauCeti.lagrangianMomentum
      (fun (v, q, s) ↦ paineLagrangian q (x₂ s) v (deriv x₂ s)) x₁ =
      fun s ↦ Real.exp (-(x₁ s + x₂ s)) *
          (-x₂ s / (x₁ s + x₂ s) + -x₂ s / (x₁ s + x₂ s) ^ 2) +
        x₂ s / (x₁ s + x₂ s) ^ 2 := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt
        (fun v : ℝ ↦ Real.exp (-(x₁ s + x₂ s)) *
            ((x₁ s * deriv x₂ s - x₂ s * v) / (x₁ s + x₂ s) +
              (x₁ s * deriv x₂ s - x₂ s * v) / (x₁ s + x₂ s) ^ 2 - x₁ s * x₂ s) +
          (x₂ s * v - x₁ s * deriv x₂ s) / (x₁ s + x₂ s) ^ 2)
        (Real.exp (-(x₁ s + x₂ s)) *
            ((0 - x₂ s * 1) / (x₁ s + x₂ s) +
              (0 - x₂ s * 1) / (x₁ s + x₂ s) ^ 2 - 0) +
          (x₂ s * 1 - 0) / (x₁ s + x₂ s) ^ 2) (deriv x₁ s) := by
      have ha : HasDerivAt (fun v : ℝ ↦ x₁ s * deriv x₂ s - x₂ s * v)
          (0 - x₂ s * 1) (deriv x₁ s) :=
        (hasDerivAt_const (deriv x₁ s) (x₁ s * deriv x₂ s)).fun_sub
          ((hasDerivAt_id (deriv x₁ s)).const_mul (x₂ s))
      have hb : HasDerivAt (fun v : ℝ ↦ x₂ s * v - x₁ s * deriv x₂ s)
          (x₂ s * 1 - 0) (deriv x₁ s) :=
        ((hasDerivAt_id (deriv x₁ s)).const_mul (x₂ s)).fun_sub
          (hasDerivAt_const (deriv x₁ s) (x₁ s * deriv x₂ s))
      exact (((ha.div_const (x₁ s + x₂ s)).fun_add (ha.div_const ((x₁ s + x₂ s) ^ 2))).fun_sub
        (hasDerivAt_const (deriv x₁ s) (x₁ s * x₂ s))).const_mul
        (Real.exp (-(x₁ s + x₂ s))) |>.fun_add (hb.div_const ((x₁ s + x₂ s) ^ 2))
    change deriv (fun v : ℝ ↦ Real.exp (-(x₁ s + x₂ s)) *
        ((x₁ s * deriv x₂ s - x₂ s * v) / (x₁ s + x₂ s) +
          (x₁ s * deriv x₂ s - x₂ s * v) / (x₁ s + x₂ s) ^ 2 - x₁ s * x₂ s) +
      (x₂ s * v - x₁ s * deriv x₂ s) / (x₁ s + x₂ s) ^ 2) (deriv x₁ s) = _
    rw [hd.deriv]
    ring
  rw [hmom_fun]
  have hsum : HasDerivAt (fun s ↦ x₁ s + x₂ s) (deriv x₁ t + deriv x₂ t) t :=
    hdx₁.hasDerivAt.fun_add hdx₂.hasDerivAt
  have hsum_sq : HasDerivAt (fun s ↦ (x₁ s + x₂ s) ^ 2)
      (2 * (x₁ t + x₂ t) ^ 1 * (deriv x₁ t + deriv x₂ t)) t :=
    hsum.pow 2
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(x₁ s + x₂ s)))
      (Real.exp (-(x₁ t + x₂ t)) * -(deriv x₁ t + deriv x₂ t)) t :=
    hsum.neg.exp
  have hnx : HasDerivAt (fun s ↦ -x₂ s) (-deriv x₂ t) t := hdx₂.hasDerivAt.neg
  have ht1 := hnx.div hsum hs
  have ht2 := hnx.div hsum_sq (pow_ne_zero 2 hs)
  have ht3 := hdx₂.hasDerivAt.div hsum_sq (pow_ne_zero 2 hs)
  have hdt : deriv (fun s ↦ Real.exp (-(x₁ s + x₂ s)) *
        (-x₂ s / (x₁ s + x₂ s) + -x₂ s / (x₁ s + x₂ s) ^ 2) +
      x₂ s / (x₁ s + x₂ s) ^ 2) t =
      (Real.exp (-(x₁ t + x₂ t)) * -(deriv x₁ t + deriv x₂ t)) *
          (-x₂ t / (x₁ t + x₂ t) + -x₂ t / (x₁ t + x₂ t) ^ 2) +
        Real.exp (-(x₁ t + x₂ t)) *
          ((-deriv x₂ t * (x₁ t + x₂ t) - -x₂ t * (deriv x₁ t + deriv x₂ t)) /
              (x₁ t + x₂ t) ^ 2 +
            (-deriv x₂ t * (x₁ t + x₂ t) ^ 2 -
                -x₂ t * (2 * (x₁ t + x₂ t) ^ 1 * (deriv x₁ t + deriv x₂ t))) /
              ((x₁ t + x₂ t) ^ 2) ^ 2) +
        (deriv x₂ t * (x₁ t + x₂ t) ^ 2 -
            x₂ t * (2 * (x₁ t + x₂ t) ^ 1 * (deriv x₁ t + deriv x₂ t))) /
          ((x₁ t + x₂ t) ^ 2) ^ 2 :=
    ((hexp.mul (ht1.fun_add ht2)).fun_add ht3).deriv
  have hqsum : HasDerivAt (fun q : ℝ ↦ q + x₂ t) (1 + 0) (x₁ t) :=
    (hasDerivAt_id (x₁ t)).fun_add (hasDerivAt_const (x₁ t) (x₂ t))
  have hqsum_sq : HasDerivAt (fun q : ℝ ↦ (q + x₂ t) ^ 2)
      (2 * (x₁ t + x₂ t) ^ 1 * (1 + 0)) (x₁ t) :=
    hqsum.pow 2
  have hqexp : HasDerivAt (fun q : ℝ ↦ Real.exp (-(q + x₂ t)))
      (Real.exp (-(x₁ t + x₂ t)) * -(1 + 0)) (x₁ t) :=
    hqsum.neg.exp
  have hqa : HasDerivAt (fun q : ℝ ↦ q * deriv x₂ t - x₂ t * deriv x₁ t)
      (1 * deriv x₂ t - 0) (x₁ t) :=
    ((hasDerivAt_id (x₁ t)).mul_const (deriv x₂ t)).fun_sub
      (hasDerivAt_const (x₁ t) (x₂ t * deriv x₁ t))
  have hqb : HasDerivAt (fun q : ℝ ↦ x₂ t * deriv x₁ t - q * deriv x₂ t)
      (0 - 1 * deriv x₂ t) (x₁ t) :=
    (hasDerivAt_const (x₁ t) (x₂ t * deriv x₁ t)).fun_sub
      ((hasDerivAt_id (x₁ t)).mul_const (deriv x₂ t))
  have hqp : HasDerivAt (fun q : ℝ ↦ q * x₂ t) (1 * x₂ t) (x₁ t) :=
    (hasDerivAt_id (x₁ t)).mul_const (x₂ t)
  have hdq : deriv (fun q ↦ paineLagrangian q (x₂ t) (deriv x₁ t) (deriv x₂ t)) (x₁ t) =
      (Real.exp (-(x₁ t + x₂ t)) * -(1 + 0)) *
          ((x₁ t * deriv x₂ t - x₂ t * deriv x₁ t) / (x₁ t + x₂ t) +
            (x₁ t * deriv x₂ t - x₂ t * deriv x₁ t) / (x₁ t + x₂ t) ^ 2 - x₁ t * x₂ t) +
        Real.exp (-(x₁ t + x₂ t)) *
          (((1 * deriv x₂ t - 0) * (x₁ t + x₂ t) -
                (x₁ t * deriv x₂ t - x₂ t * deriv x₁ t) * (1 + 0)) /
              (x₁ t + x₂ t) ^ 2 +
            ((1 * deriv x₂ t - 0) * (x₁ t + x₂ t) ^ 2 -
                (x₁ t * deriv x₂ t - x₂ t * deriv x₁ t) *
                  (2 * (x₁ t + x₂ t) ^ 1 * (1 + 0))) /
              ((x₁ t + x₂ t) ^ 2) ^ 2 - 1 * x₂ t) +
        ((0 - 1 * deriv x₂ t) * (x₁ t + x₂ t) ^ 2 -
            (x₂ t * deriv x₁ t - x₁ t * deriv x₂ t) *
              (2 * (x₁ t + x₂ t) ^ 1 * (1 + 0))) /
          ((x₁ t + x₂ t) ^ 2) ^ 2 :=
    ((hqexp.mul (((hqa.div hqsum hs).fun_add (hqa.div hqsum_sq (pow_ne_zero 2 hs))).fun_sub
      hqp)).fun_add (hqb.div hqsum_sq (pow_ne_zero 2 hs))).deriv
  change deriv (fun s ↦ Real.exp (-(x₁ s + x₂ s)) *
        (-x₂ s / (x₁ s + x₂ s) + -x₂ s / (x₁ s + x₂ s) ^ 2) +
      x₂ s / (x₁ s + x₂ s) ^ 2) t -
    deriv (fun q ↦ paineLagrangian q (x₂ t) (deriv x₁ t) (deriv x₂ t)) (x₁ t) = _
  rw [hdt, hdq]
  field_simp
  ring

/-- Along positive trajectories `(x, y)`, the Euler-Lagrange expression of `nunezLagrangian` with
respect to `y` is `-(\dot{x} - x(a - y)) / (x y)`, recovering `\dot{x} = x(a - y)`. -/
theorem eulerLagrange1D_nunezLagrangian_snd {a b : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : 0 < x t) (hy : 0 < y t) (hcx : ContinuousAt x t)
    (hdx : DifferentiableAt ℝ x t) (hdy : DifferentiableAt ℝ y t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ nunezLagrangian a b (x s) q (deriv x s) v) y t =
      -(deriv x t - x t * (a - y t)) / (x t * y t) := by
  have hx0 : x t ≠ 0 := hx.ne'
  have hy0 : y t ≠ 0 := hy.ne'
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun : TauCeti.lagrangianMomentum
      (fun (v, q, s) ↦ nunezLagrangian a b (x s) q (deriv x s) v) y =
      fun s ↦ -1 / 2 * (Real.log |x s| / y s) := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt
        (fun w ↦ 1 / 2 * (Real.log |y s| / x s) * deriv x s -
          1 / 2 * (Real.log |x s| / y s) * w -
          (a * Real.log |y s| + b * Real.log |x s| - x s - y s))
        (0 - 1 / 2 * (Real.log |x s| / y s) * 1 - 0) (deriv y s) :=
      ((hasDerivAt_const (deriv y s) (1 / 2 * (Real.log |y s| / x s) * deriv x s)).fun_sub
        ((hasDerivAt_id (deriv y s)).const_mul (1 / 2 * (Real.log |x s| / y s)))).fun_sub
        (hasDerivAt_const (deriv y s) (a * Real.log |y s| + b * Real.log |x s| - x s - y s))
    change deriv (fun w ↦ 1 / 2 * (Real.log |y s| / x s) * deriv x s -
      1 / 2 * (Real.log |x s| / y s) * w -
      (a * Real.log |y s| + b * Real.log |x s| - x s - y s)) (deriv y s) = _
    rw [hd.deriv]
    ring
  rw [hmom_fun]
  have hmom_ev : (fun s ↦ -1 / 2 * (Real.log |x s| / y s)) =ᶠ[nhds t]
      (fun s ↦ -1 / 2 * (Real.log (x s) / y s)) := by
    filter_upwards [hcx.eventually (Ioi_mem_nhds hx)] with s hs
    rw [abs_of_pos hs]
  have hmom_deriv : HasDerivAt (fun s ↦ -1 / 2 * (Real.log (x s) / y s))
      (-1 / 2 * ((deriv x t / x t * y t - Real.log (x t) * deriv y t) / y t ^ 2)) t := by
    have hlogx : HasDerivAt (fun s ↦ Real.log (x s)) (deriv x t / x t) t :=
      hdx.hasDerivAt.log hx0
    exact (hlogx.div hdy.hasDerivAt hy0).const_mul (-1 / 2)
  have hdt : deriv (fun s ↦ -1 / 2 * (Real.log |x s| / y s)) t =
      -1 / 2 * ((deriv x t / x t * y t - Real.log (x t) * deriv y t) / y t ^ 2) := by
    rw [hmom_ev.deriv_eq, hmom_deriv.deriv]
  have hpos_ev : (fun q ↦ nunezLagrangian a b (x t) q (deriv x t) (deriv y t)) =ᶠ[nhds (y t)]
      (fun q ↦ 1 / 2 * (Real.log q / x t) * deriv x t -
        1 / 2 * (Real.log (x t) / q) * deriv y t -
        (a * Real.log q + b * Real.log (x t) - x t - q)) := by
    filter_upwards [Ioi_mem_nhds hy] with q hq
    simp [nunezLagrangian_def, abs_of_pos hq, abs_of_pos hx]
  have hpos_deriv : HasDerivAt
      (fun q ↦ 1 / 2 * (Real.log q / x t) * deriv x t -
        1 / 2 * (Real.log (x t) / q) * deriv y t -
        (a * Real.log q + b * Real.log (x t) - x t - q))
      (1 / 2 * ((y t)⁻¹ / x t) * deriv x t -
        1 / 2 * (-Real.log (x t) / y t ^ 2) * deriv y t -
        (a * (y t)⁻¹ + 0 - 0 - 1)) (y t) := by
    have h1 : HasDerivAt (fun q : ℝ ↦ Real.log q / x t) ((y t)⁻¹ / x t) (y t) :=
      (Real.hasDerivAt_log hy0).div_const (x t)
    have h2 : HasDerivAt (fun q : ℝ ↦ Real.log (x t) / q) (-Real.log (x t) / y t ^ 2) (y t) := by
      convert (hasDerivAt_inv hy0).const_mul (Real.log (x t)) using 1
      · ext u; ring
      · field_simp
    have h3 : HasDerivAt (fun q ↦ a * Real.log q + b * Real.log (x t) - x t - q)
        (a * (y t)⁻¹ + 0 - 0 - 1) (y t) :=
      ((((Real.hasDerivAt_log hy0).const_mul a).fun_add
        (hasDerivAt_const (y t) (b * Real.log (x t)))).fun_sub
        (hasDerivAt_const (y t) (x t))).fun_sub (hasDerivAt_id (y t))
    exact (((h1.const_mul (1 / 2)).mul_const (deriv x t)).fun_sub
      ((h2.const_mul (1 / 2)).mul_const (deriv y t))).fun_sub h3
  have hdq : deriv (fun q ↦ nunezLagrangian a b (x t) q (deriv x t) (deriv y t)) (y t) =
      1 / 2 * ((y t)⁻¹ / x t) * deriv x t -
        1 / 2 * (-Real.log (x t) / y t ^ 2) * deriv y t -
        (a * (y t)⁻¹ + 0 - 0 - 1) := by
    rw [hpos_ev.deriv_eq, hpos_deriv.deriv]
  change deriv (fun s ↦ -1 / 2 * (Real.log |x s| / y s)) t -
    deriv (fun q ↦ nunezLagrangian a b (x t) q (deriv x t) (deriv y t)) (y t) = _
  rw [hdt, hdq]
  field_simp
  ring

/-- Along positive trajectories `(w_1, w_2)`, the Euler-Lagrange expression of `phamLagrangian`
with respect to `w_2` equals
`(\ddot{w}_2 - \dot{w}_2^2 / w_2 + A w_2 (a + b w_2)) / w_2^2`. -/
theorem eulerLagrange1D_phamLagrangian_snd {a b A B : ℝ} {w₁ w₂ : ℝ → ℝ} {t : ℝ}
    (hw₂ : 0 < w₂ t)
    (hdw₂ : DifferentiableAt ℝ w₂ t) (hddw₂ : DifferentiableAt ℝ (deriv w₂) t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ phamLagrangian a b A B (w₁ s) q (deriv w₁ s) v) w₂ t =
      (deriv (deriv w₂) t - (deriv w₂ t) ^ 2 / w₂ t + A * w₂ t * (a + b * w₂ t)) / w₂ t ^ 2 := by
  have hw0 : w₂ t ≠ 0 := hw₂.ne'
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun : TauCeti.lagrangianMomentum
      (fun (v, q, s) ↦ phamLagrangian a b A B (w₁ s) q (deriv w₁ s) v) w₂ =
      fun s ↦ deriv w₂ s / w₂ s ^ 2 := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt
        (fun v ↦ 1 / 2 * (deriv w₁ s / w₁ s) ^ 2 + 1 / 2 * (v / w₂ s) ^ 2 -
          a * (B * w₁ s + A * Real.log |w₁ s|) - A * (b * w₂ s + a * Real.log |w₂ s|))
        (0 + 1 / 2 * (2 * (deriv w₂ s / w₂ s) ^ 1 * (1 / w₂ s)) - 0 - 0) (deriv w₂ s) := by
      have hdiv : HasDerivAt (fun v : ℝ ↦ v / w₂ s) (1 / w₂ s) (deriv w₂ s) :=
        (hasDerivAt_id (deriv w₂ s)).div_const (w₂ s)
      exact ((((hasDerivAt_const (deriv w₂ s) (1 / 2 * (deriv w₁ s / w₁ s) ^ 2)).fun_add
        ((hdiv.pow 2).const_mul (1 / 2)))).fun_sub
        (hasDerivAt_const (deriv w₂ s) (a * (B * w₁ s + A * Real.log |w₁ s|)))).fun_sub
        (hasDerivAt_const (deriv w₂ s) (A * (b * w₂ s + a * Real.log |w₂ s|)))
    change deriv (fun v ↦ 1 / 2 * (deriv w₁ s / w₁ s) ^ 2 + 1 / 2 * (v / w₂ s) ^ 2 -
      a * (B * w₁ s + A * Real.log |w₁ s|) - A * (b * w₂ s + a * Real.log |w₂ s|))
      (deriv w₂ s) = _
    rw [hd.deriv]
    ring
  rw [hmom_fun]
  have hsq : HasDerivAt (fun s ↦ w₂ s ^ 2) (2 * w₂ t ^ 1 * deriv w₂ t) t :=
    hdw₂.hasDerivAt.pow 2
  have hdt : deriv (fun s ↦ deriv w₂ s / w₂ s ^ 2) t =
      (deriv (deriv w₂) t * w₂ t ^ 2 - deriv w₂ t * (2 * w₂ t ^ 1 * deriv w₂ t)) /
        (w₂ t ^ 2) ^ 2 :=
    (hddw₂.hasDerivAt.div hsq (pow_ne_zero 2 hw0)).deriv
  have hpos_ev : (fun q ↦ phamLagrangian a b A B (w₁ t) q (deriv w₁ t) (deriv w₂ t)) =ᶠ[nhds (w₂ t)]
      (fun q ↦ 1 / 2 * (deriv w₁ t / w₁ t) ^ 2 + 1 / 2 * (deriv w₂ t / q) ^ 2 -
        a * (B * w₁ t + A * Real.log |w₁ t|) - A * (b * q + a * Real.log q)) := by
    filter_upwards [Ioi_mem_nhds hw₂] with q hq
    simp [phamLagrangian_def, abs_of_pos hq]
  have hpos_deriv : HasDerivAt
      (fun q ↦ 1 / 2 * (deriv w₁ t / w₁ t) ^ 2 + 1 / 2 * (deriv w₂ t / q) ^ 2 -
        a * (B * w₁ t + A * Real.log |w₁ t|) - A * (b * q + a * Real.log q))
      (0 + 1 / 2 * (2 * (deriv w₂ t / w₂ t) ^ 1 * (-deriv w₂ t / w₂ t ^ 2)) - 0 -
        A * (b * 1 + a * (w₂ t)⁻¹)) (w₂ t) := by
    have hdiv : HasDerivAt (fun q : ℝ ↦ deriv w₂ t / q) (-deriv w₂ t / w₂ t ^ 2) (w₂ t) := by
      convert (hasDerivAt_inv hw0).const_mul (deriv w₂ t) using 1
      · ext u; ring
      · field_simp
    have hpot : HasDerivAt (fun q ↦ A * (b * q + a * Real.log q))
        (A * (b * 1 + a * (w₂ t)⁻¹)) (w₂ t) :=
      (((hasDerivAt_id (w₂ t)).const_mul b).fun_add
        ((Real.hasDerivAt_log hw0).const_mul a)).const_mul A
    exact (((hasDerivAt_const (w₂ t) (1 / 2 * (deriv w₁ t / w₁ t) ^ 2)).fun_add
      ((hdiv.pow 2).const_mul (1 / 2))).fun_sub
      (hasDerivAt_const (w₂ t) (a * (B * w₁ t + A * Real.log |w₁ t|)))).fun_sub hpot
  have hdq : deriv (fun q ↦ phamLagrangian a b A B (w₁ t) q (deriv w₁ t) (deriv w₂ t)) (w₂ t) =
      0 + 1 / 2 * (2 * (deriv w₂ t / w₂ t) ^ 1 * (-deriv w₂ t / w₂ t ^ 2)) - 0 -
        A * (b * 1 + a * (w₂ t)⁻¹) := by
    rw [hpos_ev.deriv_eq, hpos_deriv.deriv]
  change deriv (fun s ↦ deriv w₂ s / w₂ s ^ 2) t -
    deriv (fun q ↦ phamLagrangian a b A B (w₁ t) q (deriv w₁ t) (deriv w₂ t)) (w₂ t) = _
  rw [hdt, hdq]
  field_simp
  ring

/-- Along trajectories with `x_1 + x_2 \ne 0`, the Euler-Lagrange expression of `paineLagrangian`
with respect to `x_2` equals `-e^{-(x_1 + x_2)} (\dot{x}_1 - x_1 + x_1 x_2)`. -/
theorem eulerLagrange1D_paineLagrangian_snd {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (hs : x₁ t + x₂ t ≠ 0)
    (hdx₁ : DifferentiableAt ℝ x₁ t) (hdx₂ : DifferentiableAt ℝ x₂ t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ paineLagrangian (x₁ s) q (deriv x₁ s) v) x₂ t =
      -Real.exp (-(x₁ t + x₂ t)) * (deriv x₁ t - x₁ t + x₁ t * x₂ t) := by
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun : TauCeti.lagrangianMomentum
      (fun (v, q, s) ↦ paineLagrangian (x₁ s) q (deriv x₁ s) v) x₂ =
      fun s ↦ Real.exp (-(x₁ s + x₂ s)) *
          (x₁ s / (x₁ s + x₂ s) + x₁ s / (x₁ s + x₂ s) ^ 2) -
        x₁ s / (x₁ s + x₂ s) ^ 2 := by
    ext s
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt
        (fun v : ℝ ↦ Real.exp (-(x₁ s + x₂ s)) *
            ((x₁ s * v - x₂ s * deriv x₁ s) / (x₁ s + x₂ s) +
              (x₁ s * v - x₂ s * deriv x₁ s) / (x₁ s + x₂ s) ^ 2 - x₁ s * x₂ s) +
          (x₂ s * deriv x₁ s - x₁ s * v) / (x₁ s + x₂ s) ^ 2)
        (Real.exp (-(x₁ s + x₂ s)) *
            ((x₁ s * 1 - 0) / (x₁ s + x₂ s) +
              (x₁ s * 1 - 0) / (x₁ s + x₂ s) ^ 2 - 0) +
          (0 - x₁ s * 1) / (x₁ s + x₂ s) ^ 2) (deriv x₂ s) := by
      have ha : HasDerivAt (fun v : ℝ ↦ x₁ s * v - x₂ s * deriv x₁ s)
          (x₁ s * 1 - 0) (deriv x₂ s) :=
        ((hasDerivAt_id (deriv x₂ s)).const_mul (x₁ s)).fun_sub
          (hasDerivAt_const (deriv x₂ s) (x₂ s * deriv x₁ s))
      have hb : HasDerivAt (fun v : ℝ ↦ x₂ s * deriv x₁ s - x₁ s * v)
          (0 - x₁ s * 1) (deriv x₂ s) :=
        (hasDerivAt_const (deriv x₂ s) (x₂ s * deriv x₁ s)).fun_sub
          ((hasDerivAt_id (deriv x₂ s)).const_mul (x₁ s))
      exact (((ha.div_const (x₁ s + x₂ s)).fun_add (ha.div_const ((x₁ s + x₂ s) ^ 2))).fun_sub
        (hasDerivAt_const (deriv x₂ s) (x₁ s * x₂ s))).const_mul
        (Real.exp (-(x₁ s + x₂ s))) |>.fun_add (hb.div_const ((x₁ s + x₂ s) ^ 2))
    change deriv (fun v : ℝ ↦ Real.exp (-(x₁ s + x₂ s)) *
        ((x₁ s * v - x₂ s * deriv x₁ s) / (x₁ s + x₂ s) +
          (x₁ s * v - x₂ s * deriv x₁ s) / (x₁ s + x₂ s) ^ 2 - x₁ s * x₂ s) +
      (x₂ s * deriv x₁ s - x₁ s * v) / (x₁ s + x₂ s) ^ 2) (deriv x₂ s) = _
    rw [hd.deriv]
    ring
  rw [hmom_fun]
  have hsum : HasDerivAt (fun s ↦ x₁ s + x₂ s) (deriv x₁ t + deriv x₂ t) t :=
    hdx₁.hasDerivAt.fun_add hdx₂.hasDerivAt
  have hsum_sq : HasDerivAt (fun s ↦ (x₁ s + x₂ s) ^ 2)
      (2 * (x₁ t + x₂ t) ^ 1 * (deriv x₁ t + deriv x₂ t)) t :=
    hsum.pow 2
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(x₁ s + x₂ s)))
      (Real.exp (-(x₁ t + x₂ t)) * -(deriv x₁ t + deriv x₂ t)) t :=
    hsum.neg.exp
  have ht1 := hdx₁.hasDerivAt.div hsum hs
  have ht2 := hdx₁.hasDerivAt.div hsum_sq (pow_ne_zero 2 hs)
  have hdt : deriv (fun s ↦ Real.exp (-(x₁ s + x₂ s)) *
        (x₁ s / (x₁ s + x₂ s) + x₁ s / (x₁ s + x₂ s) ^ 2) -
      x₁ s / (x₁ s + x₂ s) ^ 2) t =
      (Real.exp (-(x₁ t + x₂ t)) * -(deriv x₁ t + deriv x₂ t)) *
          (x₁ t / (x₁ t + x₂ t) + x₁ t / (x₁ t + x₂ t) ^ 2) +
        Real.exp (-(x₁ t + x₂ t)) *
          ((deriv x₁ t * (x₁ t + x₂ t) - x₁ t * (deriv x₁ t + deriv x₂ t)) /
              (x₁ t + x₂ t) ^ 2 +
            (deriv x₁ t * (x₁ t + x₂ t) ^ 2 -
                x₁ t * (2 * (x₁ t + x₂ t) ^ 1 * (deriv x₁ t + deriv x₂ t))) /
              ((x₁ t + x₂ t) ^ 2) ^ 2) -
        (deriv x₁ t * (x₁ t + x₂ t) ^ 2 -
            x₁ t * (2 * (x₁ t + x₂ t) ^ 1 * (deriv x₁ t + deriv x₂ t))) /
          ((x₁ t + x₂ t) ^ 2) ^ 2 :=
    ((hexp.mul (ht1.fun_add ht2)).fun_sub ht2).deriv
  have hqsum : HasDerivAt (fun q : ℝ ↦ x₁ t + q) (0 + 1) (x₂ t) :=
    (hasDerivAt_const (x₂ t) (x₁ t)).fun_add (hasDerivAt_id (x₂ t))
  have hqsum_sq : HasDerivAt (fun q : ℝ ↦ (x₁ t + q) ^ 2)
      (2 * (x₁ t + x₂ t) ^ 1 * (0 + 1)) (x₂ t) :=
    hqsum.pow 2
  have hqexp : HasDerivAt (fun q : ℝ ↦ Real.exp (-(x₁ t + q)))
      (Real.exp (-(x₁ t + x₂ t)) * -(0 + 1)) (x₂ t) :=
    hqsum.neg.exp
  have hqa : HasDerivAt (fun q : ℝ ↦ x₁ t * deriv x₂ t - q * deriv x₁ t)
      (0 - 1 * deriv x₁ t) (x₂ t) :=
    (hasDerivAt_const (x₂ t) (x₁ t * deriv x₂ t)).fun_sub
      ((hasDerivAt_id (x₂ t)).mul_const (deriv x₁ t))
  have hqb : HasDerivAt (fun q : ℝ ↦ q * deriv x₁ t - x₁ t * deriv x₂ t)
      (1 * deriv x₁ t - 0) (x₂ t) :=
    ((hasDerivAt_id (x₂ t)).mul_const (deriv x₁ t)).fun_sub
      (hasDerivAt_const (x₂ t) (x₁ t * deriv x₂ t))
  have hqp : HasDerivAt (fun q : ℝ ↦ x₁ t * q) (x₁ t * 1) (x₂ t) :=
    (hasDerivAt_id (x₂ t)).const_mul (x₁ t)
  have hdq : deriv (fun q ↦ paineLagrangian (x₁ t) q (deriv x₁ t) (deriv x₂ t)) (x₂ t) =
      (Real.exp (-(x₁ t + x₂ t)) * -(0 + 1)) *
          ((x₁ t * deriv x₂ t - x₂ t * deriv x₁ t) / (x₁ t + x₂ t) +
            (x₁ t * deriv x₂ t - x₂ t * deriv x₁ t) / (x₁ t + x₂ t) ^ 2 - x₁ t * x₂ t) +
        Real.exp (-(x₁ t + x₂ t)) *
          (((0 - 1 * deriv x₁ t) * (x₁ t + x₂ t) -
                (x₁ t * deriv x₂ t - x₂ t * deriv x₁ t) * (0 + 1)) /
              (x₁ t + x₂ t) ^ 2 +
            ((0 - 1 * deriv x₁ t) * (x₁ t + x₂ t) ^ 2 -
                (x₁ t * deriv x₂ t - x₂ t * deriv x₁ t) *
                  (2 * (x₁ t + x₂ t) ^ 1 * (0 + 1))) /
              ((x₁ t + x₂ t) ^ 2) ^ 2 - x₁ t * 1) +
        ((1 * deriv x₁ t - 0) * (x₁ t + x₂ t) ^ 2 -
            (x₂ t * deriv x₁ t - x₁ t * deriv x₂ t) *
              (2 * (x₁ t + x₂ t) ^ 1 * (0 + 1))) /
          ((x₁ t + x₂ t) ^ 2) ^ 2 :=
    ((hqexp.mul (((hqa.div hqsum hs).fun_add (hqa.div hqsum_sq (pow_ne_zero 2 hs))).fun_sub
      hqp)).fun_add (hqb.div hqsum_sq (pow_ne_zero 2 hs))).deriv
  change deriv (fun s ↦ Real.exp (-(x₁ s + x₂ s)) *
        (x₁ s / (x₁ s + x₂ s) + x₁ s / (x₁ s + x₂ s) ^ 2) -
      x₁ s / (x₁ s + x₂ s) ^ 2) t -
    deriv (fun q ↦ paineLagrangian (x₁ t) q (deriv x₁ t) (deriv x₂ t)) (x₂ t) = _
  rw [hdt, hdq]
  field_simp
  ring

/-- On positive trajectories, the two Euler-Lagrange equations of `nunezLagrangian` vanish
simultaneously if and only if `(x, y)` solves the Lotka-Volterra system
`\dot{x} = x(a - y), \dot{y} = -y(b - x)`. -/
theorem eulerLagrange1D_nunezLagrangian_eq_zero_iff {a b : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : 0 < x t) (hy : 0 < y t) (hcx : ContinuousAt x t) (hcy : ContinuousAt y t)
    (hdx : DifferentiableAt ℝ x t) (hdy : DifferentiableAt ℝ y t) :
    (TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ nunezLagrangian a b q (y s) v (deriv y s)) x t = 0 ∧
      TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ nunezLagrangian a b (x s) q (deriv x s) v) y t = 0) ↔
      IsLVSolution a 1 b 1 x y t := by
  rw [eulerLagrange1D_nunezLagrangian_fst hx hy hcy hdx hdy,
    eulerLagrange1D_nunezLagrangian_snd hx hy hcx hdx hdy, isLVSolution_iff]
  have hxy : x t * y t ≠ 0 := mul_ne_zero hx.ne' hy.ne'
  rw [div_eq_zero_iff, div_eq_zero_iff]
  simp only [hxy, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · convert hdx.hasDerivAt using 1
      linarith
    · convert hdy.hasDerivAt using 1
      linarith
  · rintro ⟨hx', hy'⟩
    rw [hx'.deriv, hy'.deriv]
    constructor <;> linarith

/-- On positive trajectories (`x_1 + x_2 \ne 0`), the two Euler-Lagrange equations of
`paineLagrangian` vanish simultaneously if and only if `(x_1, x_2)` solves the normalized
Lotka-Volterra system `\dot{x}_1 = x_1 - x_1 x_2, \dot{x}_2 = -x_2 + x_1 x_2`. -/
theorem eulerLagrange1D_paineLagrangian_eq_zero_iff {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (hs : x₁ t + x₂ t ≠ 0)
    (hdx₁ : DifferentiableAt ℝ x₁ t) (hdx₂ : DifferentiableAt ℝ x₂ t) :
    (TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ paineLagrangian q (x₂ s) v (deriv x₂ s)) x₁ t = 0 ∧
      TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ paineLagrangian (x₁ s) q (deriv x₁ s) v) x₂ t = 0) ↔
      IsLVSolution 1 1 1 1 x₁ x₂ t := by
  rw [eulerLagrange1D_paineLagrangian_fst hs hdx₁ hdx₂,
    eulerLagrange1D_paineLagrangian_snd hs hdx₁ hdx₂, isLVSolution_iff]
  have hexp0 : Real.exp (-(x₁ t + x₂ t)) ≠ 0 := Real.exp_ne_zero _
  rw [mul_eq_zero, mul_eq_zero]
  simp only [hexp0, neg_eq_zero, false_or]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · convert hdx₁.hasDerivAt using 1
      linarith
    · convert hdx₂.hasDerivAt using 1
      linarith
  · rintro ⟨h1, h2⟩
    rw [h1.deriv, h2.deriv]
    constructor <;> linarith

/-- Along a positive solution of the generalized Lotka-Volterra system
`\dot{w}_1 = w_1 (a + b w_2), \dot{w}_2 = w_2 (A + B w_1)`, the Euler-Lagrange expression of
`phamLagrangian` evaluates to `\dot{w}_1 (A + B w_1) / w_1^2`, which is nonzero whenever
`a + b w_2 \ne 0` and `A + B w_1 \ne 0` (so `L_{\mathrm{Pham}}` as transcribed in
Eq. (14) of `main.tex` does not generate the Lotka-Volterra equations without an
integrating/velocity-coupling term). -/
theorem eulerLagrange1D_phamLagrangian_on_lvSolution {a b A B : ℝ} {w₁ w₂ : ℝ → ℝ} {t : ℝ}
    (hw₁ : 0 < w₁ t)
    (hsol : ∀ᶠ s in nhds t,
      HasDerivAt w₁ (w₁ s * (a + b * w₂ s)) s ∧ HasDerivAt w₂ (w₂ s * (A + B * w₁ s)) s) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ phamLagrangian a b A B q (w₂ s) v (deriv w₂ s)) w₁ t =
      deriv w₁ t * (A + B * w₁ t) / w₁ t ^ 2 := by
  have hsol_t := hsol.self_of_nhds
  have hdw₁ : DifferentiableAt ℝ w₁ t := hsol_t.1.differentiableAt
  have hderiv_ev : deriv w₁ =ᶠ[nhds t] fun s ↦ w₁ s * (a + b * w₂ s) :=
    hsol.mono fun _ h ↦ h.1.deriv
  have hdd_rhs : HasDerivAt (fun s ↦ w₁ s * (a + b * w₂ s))
      (deriv w₁ t * (a + b * w₂ t) + w₁ t * (0 + b * deriv w₂ t)) t :=
    hsol_t.1.differentiableAt.hasDerivAt.mul
      ((hasDerivAt_const t a).fun_add (hsol_t.2.differentiableAt.hasDerivAt.const_mul b))
  have hdd_at : HasDerivAt (deriv w₁)
      (deriv w₁ t * (a + b * w₂ t) + w₁ t * (0 + b * deriv w₂ t)) t :=
    hdd_rhs.congr_of_eventuallyEq hderiv_ev
  rw [eulerLagrange1D_phamLagrangian_fst hw₁ hdw₁ hdd_at.differentiableAt,
    hdd_at.deriv, hsol_t.1.deriv, hsol_t.2.deriv]
  have hw0 : w₁ t ≠ 0 := hw₁.ne'
  field_simp
  ring

theorem phamLagrangian_not_vanishes_on_lv_example :
    ∃ (a b A B : ℝ) (w₁ w₂ : ℝ → ℝ) (t : ℝ),
      0 < w₁ t ∧
      (∀ᶠ s in nhds t,
        HasDerivAt w₁ (w₁ s * (a + b * w₂ s)) s ∧ HasDerivAt w₂ (w₂ s * (A + B * w₁ s)) s) ∧
      TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ phamLagrangian a b A B q (w₂ s) v (deriv w₂ s)) w₁ t ≠ 0 := by
  have hvf : ContDiffAt ℝ 1
      (fun z : ℝ × ℝ ↦ (z.1 * (1 + -1 * z.2), z.2 * (-1 + 1 * z.1))) (2, 3) := by
    have hf : ContDiff ℝ 1
        (fun z : ℝ × ℝ ↦ (z.1 * (1 + -1 * z.2), z.2 * (-1 + 1 * z.1))) :=
      (contDiff_fst.mul (contDiff_const.add (contDiff_const.mul contDiff_snd))).prodMk
        (contDiff_snd.mul (contDiff_const.add (contDiff_const.mul contDiff_fst)))
    exact hf.contDiffAt
  obtain ⟨ε, hε, a₀, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hvf
  obtain ⟨γsol, hγ0, hγode⟩ := (hPL 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  let w₁ : ℝ → ℝ := fun s ↦ (γsol s).1
  let w₂ : ℝ → ℝ := fun s ↦ (γsol s).2
  have hIoo : Set.Ioo (0 - ε) (0 + ε) ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hsol_ev : ∀ᶠ s in nhds (0 : ℝ),
      HasDerivAt w₁ (w₁ s * (1 + -1 * w₂ s)) s ∧ HasDerivAt w₂ (w₂ s * (-1 + 1 * w₁ s)) s := by
    filter_upwards [hIoo] with s hs
    have hd := (hγode s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact ⟨hd.fst, hd.snd⟩
  have hsol_0 := hsol_ev.self_of_nhds
  have hw1_0 : w₁ 0 = 2 := congrArg Prod.fst hγ0
  have hw2_0 : w₂ 0 = 3 := congrArg Prod.snd hγ0
  have hw1_pos : 0 < w₁ 0 := by rw [hw1_0]; norm_num
  refine ⟨1, -1, -1, 1, w₁, w₂, 0, hw1_pos, hsol_ev, ?_⟩
  rw [eulerLagrange1D_phamLagrangian_on_lvSolution hw1_pos hsol_ev,
    hsol_0.1.deriv, hw1_0, hw2_0]
  norm_num

end

end Papers.arxiv_2609_14747
