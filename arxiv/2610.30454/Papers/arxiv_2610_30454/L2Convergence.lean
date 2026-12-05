module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suki Shergill and JF Williams,
   "Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows",
   arXiv:2610.30454 (v1), https://arxiv.org/abs/2610.30454v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_30454.AdaptiveController

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Globally Lipschitz $\ell^2(\mathbb{N}, \mathbb{R})$ SSAV--$\mathrm{vBDF}2$ Convergence Witness

Unconditional non-uniform geometric-mesh ($\rho = 3 / 2 < 1 + \sqrt{2}$) $O(\Delta t_{\max}^2)$
convergence and joint inhabitation witness in the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$, complementing Section 4.3 of
Suki Shergill and JF Williams,
*"Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows"*
(`arXiv:2610.30454v1`):

* **Logarithmic mode-`1` nonlinear energy**: $E_{\mathrm{nl}}(u) = \frac{1}{2}\log(1 + u_1^2)$
  (`l2LogNlEnergy`, `l2LogNlGrad`) is globally bounded-gradient ($\|G(u)\| \le \frac{1}{2}$),
  globally $\frac{1}{2}$-Lipschitz, with globally $1$-Lipschitz gradient and uniform positive shift
  $E_{\mathrm{nl}}(u) + 1 \ge 1$.
* **Exact non-stationary trajectory**: $u(t) = e_0 + s(t) e_1$ (`l2LogExactSol`) with
  $s(t) = \sqrt{\sqrt{1 + 3 e^{-4 t}} - 1}$ (`l2LogAmplitude`) solves $u'(t) =
  \mathcal{M}(\mathcal{L} u(t) + G(u(t)))$ smoothly for all $t \ge 0$ with $s(t) \in (0, 1]$,
  $w(t) = \sqrt{E_{\mathrm{nl}}(u(t)) + 1} \in [1, \sqrt{1 + \frac{1}{2}\log 2}]$.
* **End-to-end global $O(\Delta t_{\max}^2)$ convergence & joint inhabitation**: deterministic
  `sSup`-based derivative bounds (`l2LogSolDerivBound`, `l2LogAuxDerivBound`,
  `l2LogAuxValBound`), full `O(dtMax^2)` convergence theorem
  `exists_l2_log_nonuniform_ssavvBDF2_convergence`, and unconditional joint witness
  `l2_log_nonuniform_ssavvBDF2_inhabited` instantiating concrete `dt₀ > 0`, `N = 2`, `T = 1`
  satisfying every step-size threshold and mesh condition.

## Main declarations

- `Papers.arxiv_2610_30454.l2LogNlEnergy`, `Papers.arxiv_2610_30454.l2LogNlEnergy_nonneg`,
  `Papers.arxiv_2610_30454.l2LogNlGrad`, `Papers.arxiv_2610_30454.l2LogAmplitude`,
  `Papers.arxiv_2610_30454.l2LogExactSol`.
- `Papers.arxiv_2610_30454.l2LogSolDerivBound`, `Papers.arxiv_2610_30454.l2LogAuxValBound`,
  `Papers.arxiv_2610_30454.l2LogAuxDerivBound`, `Papers.arxiv_2610_30454.l2LogGlobalErrConst`.
- `Papers.arxiv_2610_30454.exists_l2_log_nonuniform_ssavvBDF2_convergence`,
  `Papers.arxiv_2610_30454.l2_log_nonuniform_ssavvBDF2_inhabited`.

## Source correspondence

From `main.tex` (`arXiv:2610.30454v1`):

- Section 4.3 (`\label{prop:global-accuracy}`, lines 935--953):
  infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ realization of the full second-order
  variable-step SSAV--$\mathrm{vBDF}2$ convergence theorem
  `norm_ssavvBDF2_global_error_with_starter_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30454

open NumericalAnalysis

/-! ### Logarithmic Mode-1 Gradient Flow and Uniform Bounds on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section L2LogConvergence

/-- Globally bounded-gradient and globally Lipschitz logarithmic mode-`1` nonlinear energy
$E_{\mathrm{nl}}(u) = \frac{1}{2}\log(1 + u_1^2) \ge 0$ on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l2LogNlEnergy (u : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  (1 / 2) * Real.log (1 + (u 1) ^ 2)

lemma l2LogNlEnergy_def (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2LogNlEnergy u = (1 / 2) * Real.log (1 + (u 1) ^ 2) := rfl

/-- Non-negativity of `l2LogNlEnergy` across all `u : lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem l2LogNlEnergy_nonneg (u : lp (fun _ : ℕ ↦ ℝ) 2) : 0 ≤ l2LogNlEnergy u := by
  rw [l2LogNlEnergy_def]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [sq_nonneg (u 1)]))

/-- Variational gradient $G(u) = \frac{u_1}{1 + u_1^2} e_1$ of `l2LogNlEnergy` on
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l2LogNlGrad (u : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (u 1 / (1 + (u 1) ^ 2)) • l2Mode1Vec

lemma l2LogNlGrad_def (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2LogNlGrad u = (u 1 / (1 + (u 1) ^ 2)) • l2Mode1Vec := rfl

/-- Closed-form amplitude `s(t) = √(√(1 + 3 e^{-4 t}) - 1)` for `l2LogExactSol`, solving
`s'(t) = -(s(t) + s(t) / (1 + s(t)^2))` with `s(0) = 1`. -/
noncomputable def l2LogAmplitude (t : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (1 + 3 * Real.exp (-4 * t)) - 1)

lemma l2LogAmplitude_def (t : ℝ) :
    l2LogAmplitude t = Real.sqrt (Real.sqrt (1 + 3 * Real.exp (-4 * t)) - 1) := rfl

/-- Closed-form non-stationary gradient-flow solution `u(t) = e₀ + l2LogAmplitude t • e₁` for the
globally Lipschitz logarithmic energy `l2LogNlEnergy` on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l2LogExactSol (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  l2MassVec + l2LogAmplitude t • l2Mode1Vec

lemma l2LogExactSol_def (t : ℝ) :
    l2LogExactSol t = l2MassVec + l2LogAmplitude t • l2Mode1Vec := rfl

/-- Deterministic `k`-th derivative norm supremum of `l2LogExactSol` over `[0, T]`, depending
solely on `k` and `T` (never on step sizes). -/
noncomputable def l2LogSolDerivBound (k : ℕ) (T : ℝ) : ℝ :=
  sSup ((fun s ↦ ‖Nat.iterate deriv k l2LogExactSol s‖) '' Set.Icc 0 T)

lemma l2LogSolDerivBound_def (k : ℕ) (T : ℝ) :
    l2LogSolDerivBound k T =
      sSup ((fun s ↦ ‖Nat.iterate deriv k l2LogExactSol s‖) '' Set.Icc 0 T) := rfl

/-- Deterministic supremum of `|savAuxVar l2LogNlEnergy 1 (l2LogExactSol s)|` over `[0, T]`,
depending solely on `T`. -/
noncomputable def l2LogAuxValBound (T : ℝ) : ℝ :=
  sSup ((fun s ↦ |savAuxVar l2LogNlEnergy 1 (l2LogExactSol s)|) '' Set.Icc 0 T)

lemma l2LogAuxValBound_def (T : ℝ) :
    l2LogAuxValBound T =
      sSup ((fun s ↦ |savAuxVar l2LogNlEnergy 1 (l2LogExactSol s)|) '' Set.Icc 0 T) := rfl

/-- Deterministic `k`-th derivative absolute supremum of
`savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol` over `[0, T]`, depending solely on `k` and `T`. -/
noncomputable def l2LogAuxDerivBound (k : ℕ) (T : ℝ) : ℝ :=
  sSup ((fun s ↦ |Nat.iterate deriv k (savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol) s|) ''
    Set.Icc 0 T)

lemma l2LogAuxDerivBound_def (k : ℕ) (T : ℝ) :
    l2LogAuxDerivBound k T =
      sSup ((fun s ↦ |Nat.iterate deriv k (savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol) s|) ''
        Set.Icc 0 T) := rfl

/-- Explicit global convergence prefactor `C_global ≥ 0` on `[0, T]` with `ρ = 3 / 2` for
`l2LogExactSol`, depending solely on `T`. -/
noncomputable def l2LogGlobalErrConst (T : ℝ) : ℝ :=
  let M_u1 := l2LogSolDerivBound 1 T
  let M_u2 := l2LogSolDerivBound 2 T
  let M_u3 := l2LogSolDerivBound 3 T
  let M_w0 := l2LogAuxValBound T
  let M_w2 := l2LogAuxDerivBound 2 T
  let M_w3 := l2LogAuxDerivBound 3 T
  let L_err := ssavDefectLip l2MobilityOp l2LinearOp 0 (3 / 2) 1 (1 / 2) (1 / 2) 1 M_u1 M_w0
  let rc₀ : ℝ := Real.sqrt 1
  let L_r : ℝ := max (1 / 2 : ℝ) 0 / (2 * rc₀)
  let K₁_u := (1 / 2) * M_u2 + M_u1 * (‖l2MobilityOp‖ * ((M_w0 * L_r / 1) * (1 / 2) +
    max (1 : ℝ) 0 + |(0 : ℝ)|))
  let K₁_w := (1 / 2) * M_w2 + ((1 / 2) / (2 * rc₀)) * (K₁_u + (1 / 2) * M_u2) +
    M_u1 ^ 2 * (max (1 : ℝ) 0 / (2 * rc₀) + (1 / 2) * L_r / (2 * 1))
  let K_err := ssavDefectTrunc l2MobilityOp 0 (3 / 2) 1 (1 / 2) (1 / 2) 1
    M_u1 M_u2 M_u3 M_w0 M_w3
  vBDF2StabilityConst T (3 / 2) L_err * (2 * max K₁_u K₁_w + K_err * T)

lemma l2LogGlobalErrConst_def (T : ℝ) :
    l2LogGlobalErrConst T =
      let M_u1 := l2LogSolDerivBound 1 T
      let M_u2 := l2LogSolDerivBound 2 T
      let M_u3 := l2LogSolDerivBound 3 T
      let M_w0 := l2LogAuxValBound T
      let M_w2 := l2LogAuxDerivBound 2 T
      let M_w3 := l2LogAuxDerivBound 3 T
      let L_err := ssavDefectLip l2MobilityOp l2LinearOp 0 (3 / 2) 1 (1 / 2) (1 / 2) 1 M_u1 M_w0
      let rc₀ : ℝ := Real.sqrt 1
      let L_r : ℝ := max (1 / 2 : ℝ) 0 / (2 * rc₀)
      let K₁_u := (1 / 2) * M_u2 + M_u1 * (‖l2MobilityOp‖ * ((M_w0 * L_r / 1) * (1 / 2) +
        max (1 : ℝ) 0 + |(0 : ℝ)|))
      let K₁_w := (1 / 2) * M_w2 + ((1 / 2) / (2 * rc₀)) * (K₁_u + (1 / 2) * M_u2) +
        M_u1 ^ 2 * (max (1 : ℝ) 0 / (2 * rc₀) + (1 / 2) * L_r / (2 * 1))
      let K_err := ssavDefectTrunc l2MobilityOp 0 (3 / 2) 1 (1 / 2) (1 / 2) 1
        M_u1 M_u2 M_u3 M_w0 M_w3
      vBDF2StabilityConst T (3 / 2) L_err * (2 * max K₁_u K₁_w + K_err * T) := rfl

private lemma scalar_log_deriv (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + r ^ 2)) (x / (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_add 1 using 1; ring
  have hpos : 1 + x ^ 2 ≠ 0 := by positivity
  exact ((h1.log hpos).const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [hpos])

private lemma scalar_log_grad_deriv (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ r / (1 + r ^ 2)) ((1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have hden : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).const_add 1 using 1; ring
  have hpos : 1 + x ^ 2 ≠ 0 := by positivity
  exact ((hasDerivAt_id x).div hden hpos).congr_deriv
    (by simp only [id_eq]; field_simp [hpos]; ring)

private lemma abs_scalar_log_grad_le_half (x : ℝ) : |x / (1 + x ^ 2)| ≤ 1 / 2 := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma abs_scalar_log_grad_deriv_le_one (x : ℝ) :
    |(1 - x ^ 2) / (1 + x ^ 2) ^ 2| ≤ 1 := by
  have hpos : 0 < (1 + x ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
  constructor <;> nlinarith [sq_nonneg x]

private lemma l2LogNl_global_bounds :
    (∀ u : lp (fun _ : ℕ ↦ ℝ) 2, 1 ≤ l2LogNlEnergy u + 1) ∧
      (∀ u : lp (fun _ : ℕ ↦ ℝ) 2, ‖l2LogNlGrad u‖ ≤ 1 / 2) ∧
      (∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, |l2LogNlEnergy u - l2LogNlEnergy v| ≤ (1 / 2) * ‖u - v‖) ∧
      (∀ u v : lp (fun _ : ℕ ↦ ℝ) 2, ‖l2LogNlGrad u - l2LogNlGrad v‖ ≤ 1 * ‖u - v‖) := by
  have hcoord : ∀ x y : lp (fun _ : ℕ ↦ ℝ) 2, |x 1 - y 1| ≤ ‖x - y‖ := fun x y ↦ by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (x - y) 1
  refine ⟨fun u ↦ by linarith [l2LogNlEnergy_nonneg u], fun u ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · rw [l2LogNlGrad_def, norm_smul, Real.norm_eq_abs, norm_l2Mode1Vec, mul_one]
    exact abs_scalar_log_grad_le_half (u 1)
  · rw [l2LogNlEnergy_def, l2LogNlEnergy_def]
    let f : ℝ → ℝ := fun r ↦ (1 / 2) * Real.log (1 + r ^ 2)
    have hdiff : |f (u 1) - f (v 1)| ≤ (1 / 2) * |u 1 - v 1| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun r _ ↦ (scalar_log_deriv r).differentiableAt)
        (fun r _ ↦ by
          rw [Real.norm_eq_abs, (scalar_log_deriv r).deriv]
          exact abs_scalar_log_grad_le_half r)
        convex_univ (Set.mem_univ (v 1)) (Set.mem_univ (u 1))
    exact hdiff.trans (mul_le_mul_of_nonneg_left (hcoord u v) (by positivity))
  · rw [l2LogNlGrad_def, l2LogNlGrad_def, ← sub_smul, norm_smul, Real.norm_eq_abs,
      norm_l2Mode1Vec, mul_one]
    have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun r : ℝ ↦ r / (1 + r ^ 2))
      (fun r _ ↦ (scalar_log_grad_deriv r).differentiableAt)
      (fun r _ ↦ by
        rw [Real.norm_eq_abs, (scalar_log_grad_deriv r).deriv]
        exact abs_scalar_log_grad_deriv_le_one r)
      convex_univ (Set.mem_univ (v 1)) (Set.mem_univ (u 1))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdiff
    exact hdiff.trans (by simpa only [one_mul] using hcoord u v)

private lemma contDiff_l2LogAmplitude : ContDiff ℝ ⊤ l2LogAmplitude := by
  let g : ℝ → ℝ := fun t ↦ 1 + 3 * Real.exp (-4 * t)
  have hg_cd : ContDiff ℝ ⊤ g :=
    contDiff_const.add (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))
  have hg_pos : ∀ t : ℝ, 1 < g t := fun t ↦ by
    dsimp only [g]; linarith [Real.exp_pos (-4 * t)]
  let h : ℝ → ℝ := fun t ↦ Real.sqrt (g t) - 1
  have hh_cd : ContDiff ℝ ⊤ h :=
    (ContDiff.sqrt hg_cd fun t ↦ (zero_lt_one.trans (hg_pos t)).ne').sub contDiff_const
  have hh_pos : ∀ t : ℝ, 0 < h t := fun t ↦ by
    dsimp only [h]
    have h1lt : (1 : ℝ) < Real.sqrt (g t) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (hg_pos t)
    linarith
  have hfun : l2LogAmplitude = fun t ↦ Real.sqrt (h t) := by
    ext t; rw [l2LogAmplitude_def]
  rw [hfun]
  exact ContDiff.sqrt hh_cd fun t ↦ (hh_pos t).ne'

private lemma contDiff_l2LogExactSol : ContDiff ℝ ⊤ l2LogExactSol := by
  have hfun : l2LogExactSol = fun s ↦ l2MassVec + l2LogAmplitude s • l2Mode1Vec :=
    funext l2LogExactSol_def
  rw [hfun]
  exact contDiff_const.add (contDiff_l2LogAmplitude.smul contDiff_const)

private lemma contDiff_l2LogAux :
    ContDiff ℝ ⊤ (savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol) := by
  have hfun : savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol =
      fun s ↦ Real.sqrt (1 + (1 / 2) * Real.log (1 + (l2LogAmplitude s) ^ 2)) := by
    ext s
    dsimp only [Function.comp_apply]
    rw [savAuxVar_def, l2LogNlEnergy_def, l2LogExactSol_def, l2MassVec_add_smul_apply_one]
    ring_nf
  rw [hfun]
  have harg : ContDiff ℝ ⊤ (fun s ↦ 1 + (1 / 2) * Real.log (1 + (l2LogAmplitude s) ^ 2)) :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_const.add (contDiff_l2LogAmplitude.pow 2)).log
        fun s ↦ by positivity))
  refine ContDiff.sqrt harg fun s ↦ ?_
  have hnn : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + (l2LogAmplitude s) ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [sq_nonneg (l2LogAmplitude s)]))
  linarith

private lemma hasDerivAt_l2LogAmplitude (t : ℝ) :
    HasDerivAt l2LogAmplitude
      (-(l2LogAmplitude t + l2LogAmplitude t / (1 + (l2LogAmplitude t) ^ 2))) t := by
  let g : ℝ → ℝ := fun r ↦ 1 + 3 * Real.exp (-4 * r)
  have hg_gt1 : 1 < g t := by dsimp only [g]; linarith [Real.exp_pos (-4 * t)]
  have hg_pos : 0 < g t := zero_lt_one.trans hg_gt1
  have hg_sq : (Real.sqrt (g t)) ^ 2 = g t := Real.sq_sqrt hg_pos.le
  let h : ℝ → ℝ := fun r ↦ Real.sqrt (g r) - 1
  have hh_pos : 0 < h t := by
    dsimp only [h]
    have h1lt : (1 : ℝ) < Real.sqrt (g t) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hg_gt1
    linarith
  have hs_pos : 0 < l2LogAmplitude t := by
    rw [l2LogAmplitude_def]; exact Real.sqrt_pos.mpr hh_pos
  have hs_sq : (l2LogAmplitude t) ^ 2 = h t := by
    rw [l2LogAmplitude_def, Real.sq_sqrt hh_pos.le]
  have hs_1add : 1 + (l2LogAmplitude t) ^ 2 = Real.sqrt (g t) := by
    rw [hs_sq]; dsimp only [h]; ring
  have hg_deriv : HasDerivAt g (-12 * Real.exp (-4 * t)) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -4 * r) (-4) t :=
      ((hasDerivAt_id t).const_mul (-4 : ℝ)).congr_deriv (by ring)
    have hexp := (Real.hasDerivAt_exp (-4 * t)).comp t hlin
    exact ((hexp.const_mul (3 : ℝ)).const_add 1).congr_deriv (by ring)
  have hh_deriv : HasDerivAt h (-6 * Real.exp (-4 * t) / Real.sqrt (g t)) t := by
    have hs := (HasDerivAt.sqrt hg_deriv hg_pos.ne').sub_const 1
    exact hs.congr_deriv (by field_simp [hg_pos.ne']; ring)
  have hamp_eq : l2LogAmplitude = fun r ↦ Real.sqrt (h r) := by
    ext r; rw [l2LogAmplitude_def]
  rw [hamp_eq]
  refine (HasDerivAt.sqrt hh_deriv hh_pos.ne').congr_deriv ?_
  have h3exp : 3 * Real.exp (-4 * t) = g t - 1 := by dsimp only [g]; ring
  have hprod : g t - 1 = h t * (Real.sqrt (g t) + 1) := by
    dsimp only [h]; nlinarith [hg_sq]
  have hsub : (l2LogAmplitude t) ^ 2 * (Real.sqrt (g t) + 1) = 3 * Real.exp (-4 * t) := by
    rw [hs_sq, ← hprod, h3exp]
  have hnum : (-6 * Real.exp (-4 * t) / Real.sqrt (g t)) / (2 * Real.sqrt (h t)) =
      -(l2LogAmplitude t * ((Real.sqrt (g t) + 1) / Real.sqrt (g t))) := by
    have hst : Real.sqrt (h t) = l2LogAmplitude t := (l2LogAmplitude_def t).symm
    rw [hst]
    have hmul : -6 * Real.exp (-4 * t) =
        -2 * ((l2LogAmplitude t) ^ 2 * (Real.sqrt (g t) + 1)) := by
      linarith [hsub]
    rw [hmul]
    field_simp [hs_pos.ne', hg_pos.ne']
  rw [← hamp_eq, hnum, ← hs_1add]
  have hpos_den : 1 + (l2LogAmplitude t) ^ 2 ≠ 0 := by positivity
  field_simp [hpos_den]

private lemma l2LogExactSol_ode (t : ℝ) :
    HasDerivAt l2LogExactSol
      (l2MobilityOp (chemPotential l2LinearOp l2LogNlGrad (l2LogExactSol t))) t ∧
    HasDerivAt (savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol)
      ((1 / (2 * savAuxVar l2LogNlEnergy 1 (l2LogExactSol t))) *
        inner ℝ (l2LogNlGrad (l2LogExactSol t))
          (l2MobilityOp (chemPotential l2LinearOp l2LogNlGrad (l2LogExactSol t)))) t := by
  have hu_d : HasDerivAt l2LogExactSol
      ((-(l2LogAmplitude t + l2LogAmplitude t / (1 + (l2LogAmplitude t) ^ 2))) • l2Mode1Vec) t := by
    have hfn : l2LogExactSol = fun r ↦ l2MassVec + l2LogAmplitude r • l2Mode1Vec :=
      funext l2LogExactSol_def
    rw [hfn]
    exact ((hasDerivAt_const t l2MassVec).add
      ((hasDerivAt_l2LogAmplitude t).smul_const l2Mode1Vec)).congr_deriv (zero_add _)
  have hu_ode : HasDerivAt l2LogExactSol
      (l2MobilityOp (chemPotential l2LinearOp l2LogNlGrad (l2LogExactSol t))) t := by
    refine hu_d.congr_deriv ?_
    let s := l2LogAmplitude t
    let μ := chemPotential l2LinearOp l2LogNlGrad (l2LogExactSol t)
    have h1 : (l2LogExactSol t) 1 = s := by rw [l2LogExactSol_def, l2MassVec_add_smul_apply_one]
    have hμ0 : μ 1 = s + s / (1 + s ^ 2) := by
      dsimp only [μ]
      rw [chemPotential_def, l2LogNlGrad_def]
      change l2LinearOp (l2LogExactSol t) 1 +
        ((l2LogExactSol t) 1 / (1 + ((l2LogExactSol t) 1) ^ 2)) * l2Mode1Vec 1 = _
      rw [l2LinearOp_apply, h1, l2Mode1Vec_apply_one, mul_one]
    have hμm : ∀ m : ℕ, μ (m + 2) = 0 := fun m ↦ by
      dsimp only [μ]
      rw [chemPotential_def, l2LogNlGrad_def]
      change l2LinearOp (l2LogExactSol t) (m + 2) +
        ((l2LogExactSol t) 1 / (1 + ((l2LogExactSol t) 1) ^ 2)) * l2Mode1Vec (m + 2) = 0
      rw [l2LinearOp_apply, l2LogExactSol_def, l2MassVec_add_smul_apply_succ_succ,
        l2Mode1Vec_apply_succ_succ, mul_zero, add_zero]
    ext k
    cases k with
    | zero =>
      change (-(s + s / (1 + s ^ 2))) * l2Mode1Vec 0 = (l2MobilityOp μ) 0
      rw [l2Mode1Vec_apply_zero, l2MobilityOp_apply_zero, mul_zero]
    | succ n =>
      cases n with
      | zero =>
        change (-(s + s / (1 + s ^ 2))) * l2Mode1Vec 1 = (l2MobilityOp μ) (0 + 1)
        rw [l2Mode1Vec_apply_one, l2MobilityOp_apply_succ μ 0]
        change (-(s + s / (1 + s ^ 2))) * 1 = -μ 1
        rw [hμ0]; ring
      | succ m =>
        change (-(s + s / (1 + s ^ 2))) * l2Mode1Vec (m + 2) = (l2MobilityOp μ) ((m + 1) + 1)
        rw [l2Mode1Vec_apply_succ_succ m, l2MobilityOp_apply_succ μ (m + 1)]
        change (-(s + s / (1 + s ^ 2))) * 0 = -μ (m + 2)
        rw [hμm m]; ring
  have hEnl_fderiv : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
      HasFDerivAt l2LogNlEnergy (innerSL ℝ (l2LogNlGrad u)) u := fun u ↦ by
    have hcoord : HasFDerivAt (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 1) (innerSL ℝ l2Mode1Vec) u := by
      have heq : (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 1) = fun v ↦ inner ℝ l2Mode1Vec v := by
        ext v; rw [inner_l2Mode1Vec_eq]
      rw [heq]; exact (innerSL ℝ l2Mode1Vec).hasFDerivAt
    have hcomp := (scalar_log_deriv (u 1)).comp_hasFDerivAt u hcoord
    refine (hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ (l2LogNlEnergy_def v).symm)).congr_fderiv ?_
    ext h
    rw [l2LogNlGrad_def, smul_apply, smul_eq_mul,
      innerSL_apply_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
      inner_l2Mode1Vec_eq]
  have hpos : 0 < l2LogNlEnergy (l2LogExactSol t) + 1 :=
    lt_of_lt_of_le zero_lt_one (l2LogNl_global_bounds.1 (l2LogExactSol t))
  exact ⟨hu_ode, hasDerivAt_savAuxVar_comp hpos (hEnl_fderiv (l2LogExactSol t)) hu_ode⟩

private lemma norm_iterate_deriv_l2LogExactSol_le (k : ℕ) {T s : ℝ}
    (hs : s ∈ Set.Icc 0 T) :
    ‖Nat.iterate deriv k l2LogExactSol s‖ ≤ l2LogSolDerivBound k T := by
  have hcd : ContDiff ℝ ⊤ (Nat.iterate deriv k l2LogExactSol) := by
    induction k with
    | zero => simpa using contDiff_l2LogExactSol
    | succ k ih =>
      rw [Function.iterate_succ']
      exact ih.deriv'
  have hbdd : BddAbove ((fun r ↦ ‖Nat.iterate deriv k l2LogExactSol r‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcd.continuous.norm.continuousOn).bddAbove
  rw [l2LogSolDerivBound_def]
  exact le_csSup hbdd ⟨s, hs, rfl⟩

private lemma abs_l2LogAux_le {T s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    |savAuxVar l2LogNlEnergy 1 (l2LogExactSol s)| ≤ l2LogAuxValBound T := by
  have hbdd : BddAbove ((fun r ↦ |savAuxVar l2LogNlEnergy 1 (l2LogExactSol r)|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn contDiff_l2LogAux.continuous.abs.continuousOn).bddAbove
  rw [l2LogAuxValBound_def]
  exact le_csSup hbdd ⟨s, hs, rfl⟩

private lemma abs_iterate_deriv_l2LogAux_le (k : ℕ) {T s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    |Nat.iterate deriv k (savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol) s| ≤
      l2LogAuxDerivBound k T := by
  have hcd : ContDiff ℝ ⊤ (Nat.iterate deriv k (savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol)) := by
    induction k with
    | zero => simpa using contDiff_l2LogAux
    | succ k ih =>
      rw [Function.iterate_succ']
      exact ih.deriv'
  have hbdd : BddAbove
      ((fun r ↦ |Nat.iterate deriv k (savAuxVar l2LogNlEnergy 1 ∘ l2LogExactSol) r|) ''
        Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcd.continuous.abs.continuousOn).bddAbove
  rw [l2LogAuxDerivBound_def]
  exact le_csSup hbdd ⟨s, hs, rfl⟩

/-- Non-negativity of `l2LogSolDerivBound`. -/
theorem l2LogSolDerivBound_nonneg (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ l2LogSolDerivBound k T :=
  (norm_nonneg _).trans (norm_iterate_deriv_l2LogExactSol_le k ⟨le_rfl, hT⟩)

/-- Non-negativity of `l2LogAuxValBound`. -/
theorem l2LogAuxValBound_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ l2LogAuxValBound T :=
  (abs_nonneg _).trans (abs_l2LogAux_le ⟨le_rfl, hT⟩)

/-- Non-negativity of `l2LogAuxDerivBound`. -/
theorem l2LogAuxDerivBound_nonneg (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ l2LogAuxDerivBound k T :=
  (abs_nonneg _).trans (abs_iterate_deriv_l2LogAux_le k ⟨le_rfl, hT⟩)

private lemma three_halves_lt_vBDF2ZeroStabBound : (3 / 2 : ℝ) < vBDF2ZeroStabBound := by
  rw [vBDF2ZeroStabBound_def]
  have h1 : (1 / 2 : ℝ) < Real.sqrt 2 := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Non-negativity of `l2LogGlobalErrConst`. -/
theorem l2LogGlobalErrConst_nonneg {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ l2LogGlobalErrConst T := by
  rw [l2LogGlobalErrConst_def]
  dsimp only
  have hstab := three_halves_lt_vBDF2ZeroStabBound
  have hCstab_pos : 0 < vBDF2StabilityConst T (3 / 2)
      (ssavDefectLip l2MobilityOp l2LinearOp 0 (3 / 2) 1 (1 / 2) (1 / 2) 1
        (l2LogSolDerivBound 1 T) (l2LogAuxValBound T)) :=
    vBDF2StabilityConst_pos T (by norm_num) hstab _
  have hMu1 := l2LogSolDerivBound_nonneg 1 hT
  have hMu2 := l2LogSolDerivBound_nonneg 2 hT
  have hKerr := ssavDefectTrunc_nonneg l2MobilityOp 0 (3 / 2) 1 (1 / 2) (1 / 2) 1
    (l2LogSolDerivBound 1 T) (l2LogSolDerivBound 2 T) (l2LogSolDerivBound 3 T)
    (l2LogAuxValBound T) (l2LogAuxDerivBound 3 T)
  have hK1u : 0 ≤ (1 / 2) * l2LogSolDerivBound 2 T +
      l2LogSolDerivBound 1 T * (‖l2MobilityOp‖ * ((l2LogAuxValBound T *
        (max (1 / 2 : ℝ) 0 / (2 * Real.sqrt 1)) / 1) * (1 / 2) + max (1 : ℝ) 0 + |(0 : ℝ)|)) := by
    have hMw0 := l2LogAuxValBound_nonneg hT
    positivity
  refine mul_nonneg hCstab_pos.le (add_nonneg ?_ (mul_nonneg hKerr hT))
  exact mul_nonneg (by positivity) ((le_max_left _ _).trans' hK1u)

/-- **End-to-End Global $O(\Delta t_{\max}^2)$ SSAV--$\mathrm{vBDF}2$ Convergence in
$\ell^2(\mathbb{N}, \mathbb{R})$**: for the smooth non-stationary logarithmic gradient flow
`l2LogExactSol` in `lp (fun _ : ℕ ↦ ℝ) 2`, on ANY non-uniform geometric grid
`t k = ∑ j ∈ Finset.range k, dt₀ * (3 / 2)^j` (`N ≥ 2`, `ρ = 3 / 2`) with `t N ≤ T` and
`dtMax = dt₀ * (3 / 2)^(N - 1) ≤ vBDF2StepThreshold (3 / 2) L_err` (where `L_err` depends only
on `T`), there exists a discrete SSAV--$\mathrm{vBDF}2$ trajectory `(U, W)` (initialized with exact
`(u 0, w 0)` and `IsSSAVBDF1Step` starter at `dt₀`) satisfying
`‖U k - l2LogExactSol (t k)‖ ≤ l2LogGlobalErrConst T * dtMax ^ 2`,
`|W k - savAuxVar l2LogNlEnergy 1 (l2LogExactSol (t k))| ≤ l2LogGlobalErrConst T * dtMax ^ 2`, and
exact mode-`0` mass conservation `inner ℝ l2MassVec (U k) = 1` for every `k ≤ N`. -/
theorem exists_l2_log_nonuniform_ssavvBDF2_convergence
    {N : ℕ} {dt₀ T : ℝ} (hN : 2 ≤ N) (hdt₀ : 0 < dt₀)
    (htN : (∑ j ∈ Finset.range N, dt₀ * (3 / 2 : ℝ) ^ j) ≤ T)
    (hdtThresh :
      dt₀ * (3 / 2 : ℝ) ^ (N - 1) ≤
        vBDF2StepThreshold (3 / 2)
          (ssavDefectLip l2MobilityOp l2LinearOp 0 (3 / 2) 1 (1 / 2) (1 / 2) 1
            (l2LogSolDerivBound 1 T) (l2LogAuxValBound T))) :
    let H2 := lp (fun _ : ℕ ↦ ℝ) 2
    let u := l2LogExactSol
    let w : ℝ → ℝ := savAuxVar l2LogNlEnergy 1 ∘ u
    let t : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, dt₀ * (3 / 2 : ℝ) ^ j
    let dtMax : ℝ := dt₀ * (3 / 2 : ℝ) ^ (N - 1)
    (∀ n, 1 ≤ n → (t (n + 1) - t n) / (t n - t (n - 1)) = 3 / 2) ∧
      (3 / 2 : ℝ) < vBDF2ZeroStabBound ∧
      ∃ U : ℕ → H2, ∃ W : ℕ → ℝ,
        U 0 = u 0 ∧ W 0 = w 0 ∧
        IsSSAVBDF1Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0 dt₀
          (U 0) (W 0) (U 1) (W 1) ∧
        (∀ n, 1 ≤ n → n < N →
          IsSSAVvBDF2Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0
            (t (n + 1) - t n) (3 / 2) (U n) (U (n - 1)) (W n) (W (n - 1))
            (U (n + 1)) (W (n + 1))) ∧
        (∀ k ≤ N, inner ℝ l2MassVec (U k) = 1) ∧
        ∀ k ≤ N,
          ‖U k - u (t k)‖ ≤ l2LogGlobalErrConst T * dtMax ^ 2 ∧
            |W k - w (t k)| ≤ l2LogGlobalErrConst T * dtMax ^ 2 := by
  intro H2 u w t dtMax
  have hT_nn : 0 ≤ T :=
    (Finset.sum_nonneg fun j _ ↦ by positivity :
      (0 : ℝ) ≤ ∑ j ∈ Finset.range N, dt₀ * (3 / 2 : ℝ) ^ j).trans htN
  have hstab := three_halves_lt_vBDF2ZeroStabBound
  obtain ⟨hEnl_lb, hG_bd, hEnl_lip, hG_lip⟩ := l2LogNl_global_bounds
  obtain ⟨hMsym, hMnonpos, hm₀, hcomm⟩ := l2MobilityOp_properties
  have hLSsym : (l2LinearOp + (0 : ℝ) • ContinuousLinearMap.id ℝ H2).IsSymmetric := fun x y ↦ by
    change inner ℝ (x + (0 : ℝ) • x) y = inner ℝ x (y + (0 : ℝ) • y)
    simp only [zero_smul, add_zero]
  have hLSnonneg : ∀ x : H2,
      0 ≤ inner ℝ x ((l2LinearOp + (0 : ℝ) • ContinuousLinearMap.id ℝ H2) x) := fun x ↦ by
    change 0 ≤ inner ℝ x (x + (0 : ℝ) • x)
    simp only [zero_smul, add_zero, real_inner_self_eq_norm_sq]
    positivity
  have hpos_bdf1 : 0 < l2LogNlEnergy (vBDF2Extrap 0 (u 0) (u 0)) + 1 :=
    lt_of_lt_of_le zero_lt_one (hEnl_lb _)
  have hex_bdf1 : ∃ p1 : H2 × ℝ,
      IsSSAVBDF1Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0 dt₀
        (u 0) (w 0) p1.1 p1.2 := by
    obtain ⟨p1, hp1, -⟩ := (existsUnique_isSSAVvBDF2Step_of_commuting hdt₀ le_rfl hpos_bdf1
      hMsym hMnonpos hLSsym hLSnonneg hcomm (G := l2LogNlGrad) (wCurr := w 0) (wPrev := w 0)).1
    exact ⟨p1, (isSSAVBDF1Step_iff_zero_ratio _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hp1⟩
  let p1 := Classical.choose hex_bdf1
  have hp1_spec : IsSSAVBDF1Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0 dt₀
      (u 0) (w 0) p1.1 p1.2 := Classical.choose_spec hex_bdf1
  have ht_diff : ∀ m : ℕ, t (m + 1) - t m = dt₀ * (3 / 2 : ℝ) ^ m := fun m ↦ by
    dsimp only [t]; rw [Finset.sum_range_succ, add_sub_cancel_left]
  let stepFn : ℕ → (H2 × ℝ) × (H2 × ℝ) → (H2 × ℝ) × (H2 × ℝ) := fun m state ↦
    let next := ssavvBDF2Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0
      (t (m + 2) - t (m + 1)) (3 / 2) state.1.1 state.2.1 state.1.2 state.2.2
    (next, state.1)
  let P : ℕ → (H2 × ℝ) × (H2 × ℝ) := fun m ↦ Nat.rec (p1, (u 0, w 0)) stepFn m
  let U : ℕ → H2 := fun k ↦ match k with
    | 0 => u 0
    | m + 1 => (P m).1.1
  let W : ℕ → ℝ := fun k ↦ match k with
    | 0 => w 0
    | m + 1 => (P m).1.2
  have hP_prev : ∀ m : ℕ, (P m).2 = (U m, W m) := fun m ↦ by cases m <;> rfl
  have hsteps : ∀ n, 1 ≤ n → n < N →
      IsSSAVvBDF2Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0
        (t (n + 1) - t n) (3 / 2) (U n) (U (n - 1)) (W n) (W (n - 1))
        (U (n + 1)) (W (n + 1)) := by
    intro n hn1 _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    have hdt_step : 0 < t (m + 2) - t (m + 1) := by rw [ht_diff (m + 1)]; positivity
    have hpos_bar : 0 < l2LogNlEnergy (vBDF2Extrap (3 / 2) (U (m + 1)) (U m)) + 1 :=
      lt_of_lt_of_le zero_lt_one (hEnl_lb _)
    obtain ⟨-, -, hstep_valid⟩ := existsUnique_isSSAVvBDF2Step_of_commuting
      (G := l2LogNlGrad) hdt_step (by norm_num : (0 : ℝ) ≤ 3 / 2) hpos_bar hMsym hMnonpos
      hLSsym hLSnonneg hcomm (wCurr := W (m + 1)) (wPrev := W m)
    rw [show 1 + m = m + 1 by omega, show m + 1 + 1 = m + 2 by omega, Nat.add_sub_cancel]
    have hU_next : U (m + 2) =
        (ssavvBDF2Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0
          (t (m + 2) - t (m + 1)) (3 / 2) (U (m + 1)) (U m) (W (m + 1)) (W m)).1 := by
      change (P (m + 1)).1.1 = _; dsimp only [P, stepFn]; rw [hP_prev m]
    have hW_next : W (m + 2) =
        (ssavvBDF2Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0
          (t (m + 2) - t (m + 1)) (3 / 2) (U (m + 1)) (U m) (W (m + 1)) (W m)).2 := by
      change (P (m + 1)).1.2 = _; dsimp only [P, stepFn]; rw [hP_prev m]
    rwa [hU_next, hW_next]
  have hdtMax_pos : 0 < dtMax := by dsimp only [dtMax]; positivity
  have hgrid : ∀ n < N, 0 < t (n + 1) - t n ∧ t (n + 1) - t n ≤ dtMax := fun n hn ↦ by
    rw [ht_diff n]
    refine ⟨by positivity, ?_⟩
    dsimp only [dtMax]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega)) hdt₀.le
  have hratio_all : ∀ n, 1 ≤ n → (t (n + 1) - t n) / (t n - t (n - 1)) = 3 / 2 := by
    intro n hn1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [show 1 + m = m + 1 by omega, Nat.add_sub_cancel, ht_diff (m + 1), ht_diff m, pow_succ]
    have hm_pos : (0 : ℝ) < dt₀ * (3 / 2 : ℝ) ^ m := by positivity
    field_simp [hm_pos.ne']
  have hratio : ∀ n, 1 ≤ n → n < N →
      (t (n + 1) - t n) / (t n - t (n - 1)) ∈ Set.Icc (3 / 2 : ℝ) (3 / 2) := fun n hn1 _ ↦ by
    rw [hratio_all n hn1]
    exact ⟨le_rfl, le_rfl⟩
  have hmass0 : inner ℝ l2MassVec (U 0) = 1 := by
    change inner ℝ l2MassVec (u 0) = 1
    rw [inner_l2MassVec_eq]
    exact l2MassVec_add_smul_apply_zero _
  have hmass_all : ∀ k ≤ N, inner ℝ l2MassVec (U k) = 1 := by
    intro k hkN
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | m
      · exact hmass0
      · exact ssavBDF1_mass_conservation hMsym hm₀ hdt₀.ne' hp1_spec hmass0
      · have hdt_m : t (m + 2) - t (m + 1) ≠ 0 := by rw [ht_diff (m + 1)]; positivity
        exact ssavvBDF2_mass_conservation hMsym hm₀ hdt_m (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (hsteps (m + 1) (by omega) (by omega))
          (ih (m + 1) (by omega) (by omega)) (ih m (by omega) (by omega))
  let u1 := deriv u
  let u2 := deriv u1
  let u3 := deriv u2
  let w1 := deriv w
  let w2 := deriv w1
  let w3 := deriv w2
  have hu_cd : ContDiff ℝ ⊤ u := contDiff_l2LogExactSol
  have hu1_cd : ContDiff ℝ ⊤ u1 := hu_cd.deriv'
  have hu2_cd : ContDiff ℝ ⊤ u2 := hu1_cd.deriv'
  have hw_cd : ContDiff ℝ ⊤ w := contDiff_l2LogAux
  have hw1_cd : ContDiff ℝ ⊤ w1 := hw_cd.deriv'
  have hw2_cd : ContDiff ℝ ⊤ w2 := hw1_cd.deriv'
  have hglob := norm_ssavvBDF2_global_error_with_starter_le
    (M := l2MobilityOp) (L := l2LinearOp) (Enl := l2LogNlEnergy) (G := l2LogNlGrad)
    (u := u) (u' := u1) (u'' := u2) (u''' := u3)
    (w := w) (w' := w1) (w'' := w2) (w''' := w3)
    (C := 1) (S := 0) (T := T) (ρMin := 3 / 2) (ρMax := 3 / 2) (c₀ := 1)
    (M_G := 1 / 2) (L_Enl := 1 / 2) (L_G := 1)
    (M_u1 := l2LogSolDerivBound 1 T) (M_u2 := l2LogSolDerivBound 2 T)
    (M_u3 := l2LogSolDerivBound 3 T) (M_w0 := l2LogAuxValBound T)
    (M_w2 := l2LogAuxDerivBound 2 T) (M_w3 := l2LogAuxDerivBound 3 T)
    (dtMax := dtMax) (N := N) (t := t) (U := U) (W := W)
    hT_nn (by norm_num) le_rfl hstab zero_lt_one
    hEnl_lb hG_bd hEnl_lip hG_lip
    (fun s _ ↦ (hu_cd.differentiable (by simp) s).hasDerivAt.congr_deriv rfl)
    (fun s _ ↦ (hu1_cd.differentiable (by simp) s).hasDerivAt.congr_deriv rfl)
    (fun s _ ↦ (hu2_cd.differentiable (by simp) s).hasDerivAt.congr_deriv rfl)
    (fun s _ ↦ (l2LogExactSol_ode s).1.deriv)
    (fun _ _ ↦ rfl)
    (fun s _ ↦ (hw_cd.differentiable (by simp) s).hasDerivAt.congr_deriv rfl)
    (fun s _ ↦ (hw1_cd.differentiable (by simp) s).hasDerivAt.congr_deriv rfl)
    (fun s _ ↦ (hw2_cd.differentiable (by simp) s).hasDerivAt.congr_deriv rfl)
    (fun s _ ↦ (l2LogExactSol_ode s).2.deriv.trans (by
      dsimp only [u1, u]; rw [(l2LogExactSol_ode s).1.deriv]))
    (fun s hs ↦ norm_iterate_deriv_l2LogExactSol_le 1 hs)
    (fun s hs ↦ norm_iterate_deriv_l2LogExactSol_le 2 hs)
    (fun s hs ↦ norm_iterate_deriv_l2LogExactSol_le 3 hs)
    (fun s hs ↦ abs_l2LogAux_le hs)
    (fun s hs ↦ abs_iterate_deriv_l2LogAux_le 2 hs)
    (fun s hs ↦ abs_iterate_deriv_l2LogAux_le 3 hs)
    hdtMax_pos hdtThresh (by omega) (by simp [t]) htN hgrid hratio rfl rfl
    (by
      have ht1 : t 1 - t 0 = dt₀ := by rw [ht_diff 0, pow_zero, mul_one]
      rwa [ht1])
    (fun n hn1 hnN ↦ by
      dsimp only
      rw [hratio_all n hn1]
      exact hsteps n hn1 hnN)
  have hglob' : ∀ k ≤ N,
      ‖U k - u (t k)‖ ≤ l2LogGlobalErrConst T * dtMax ^ 2 ∧
        |W k - w (t k)| ≤ l2LogGlobalErrConst T * dtMax ^ 2 := by
    simpa only [← l2LogGlobalErrConst_def] using hglob
  exact ⟨hratio_all, hstab, U, W, rfl, rfl, hp1_spec, hsteps, hmass_all, hglob'⟩

/-- **Unconditional Joint Inhabitation Witness**: at `N = 2` and `T = 1`, there explicitly exists
`dt₀ > 0` satisfying `∑ j ∈ range 2, dt₀ * (3 / 2)^j ≤ 1` and the `vBDF2StepThreshold` step-size
condition, yielding an unconditional non-uniform $\ell^2(\mathbb{N}, \mathbb{R})$ convergence
sequence `(U, W)` with zero unverified threshold assumptions. -/
theorem l2_log_nonuniform_ssavvBDF2_inhabited :
    ∃ dt₀ : ℝ, 0 < dt₀ ∧
      (∑ j ∈ Finset.range 2, dt₀ * (3 / 2 : ℝ) ^ j) ≤ 1 ∧
      ∃ U : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, ∃ W : ℕ → ℝ,
        U 0 = l2LogExactSol 0 ∧
        W 0 = savAuxVar l2LogNlEnergy 1 (l2LogExactSol 0) ∧
        IsSSAVBDF1Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0 dt₀
          (U 0) (W 0) (U 1) (W 1) ∧
        IsSSAVvBDF2Step l2MobilityOp l2LinearOp l2LogNlEnergy l2LogNlGrad 1 0
          (dt₀ * (3 / 2 : ℝ)) (3 / 2) (U 1) (U 0) (W 1) (W 0) (U 2) (W 2) ∧
        (∀ k ≤ 2, inner ℝ l2MassVec (U k) = 1) ∧
        ∀ k ≤ 2,
          ‖U k - l2LogExactSol (∑ j ∈ Finset.range k, dt₀ * (3 / 2 : ℝ) ^ j)‖ ≤
            l2LogGlobalErrConst 1 * (dt₀ * (3 / 2 : ℝ)) ^ 2 ∧
          |W k - savAuxVar l2LogNlEnergy 1
              (l2LogExactSol (∑ j ∈ Finset.range k, dt₀ * (3 / 2 : ℝ) ^ j))| ≤
            l2LogGlobalErrConst 1 * (dt₀ * (3 / 2 : ℝ)) ^ 2 := by
  let L_err := ssavDefectLip l2MobilityOp l2LinearOp 0 (3 / 2) 1 (1 / 2) (1 / 2) 1
    (l2LogSolDerivBound 1 1) (l2LogAuxValBound 1)
  have hstab := three_halves_lt_vBDF2ZeroStabBound
  have hthresh_pos : 0 < vBDF2StepThreshold (3 / 2) L_err :=
    vBDF2StepThreshold_pos (by norm_num) hstab (ssavDefectLip_nonneg _ _ _ _ _ _ _ _ _ _)
  let dt₀ := min (1 / 4 : ℝ) ((2 / 3 : ℝ) * vBDF2StepThreshold (3 / 2) L_err)
  have hdt₀_pos : 0 < dt₀ := lt_min (by norm_num) (mul_pos (by norm_num) hthresh_pos)
  have hdt₀_le14 : dt₀ ≤ 1 / 4 := min_le_left _ _
  have hsum_le : (∑ j ∈ Finset.range 2, dt₀ * (3 / 2 : ℝ) ^ j) ≤ 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    linarith
  have hthresh_le : dt₀ * (3 / 2 : ℝ) ^ (2 - 1) ≤ vBDF2StepThreshold (3 / 2) L_err := by
    rw [show 2 - 1 = 1 from rfl, pow_one]
    calc dt₀ * (3 / 2 : ℝ) ≤ ((2 / 3 : ℝ) * vBDF2StepThreshold (3 / 2) L_err) * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = vBDF2StepThreshold (3 / 2) L_err := by ring
  obtain ⟨-, -, U, W, hu0, hw0, hbdf1, hsteps, hmass, hconv⟩ :=
    exists_l2_log_nonuniform_ssavvBDF2_convergence (N := 2) (dt₀ := dt₀) (T := 1)
      le_rfl hdt₀_pos hsum_le hthresh_le
  have hstep1 := hsteps 1 le_rfl (by omega)
  have ht_diff1 :
      (∑ j ∈ Finset.range (1 + 1), dt₀ * (3 / 2 : ℝ) ^ j) -
        (∑ j ∈ Finset.range 1, dt₀ * (3 / 2 : ℝ) ^ j) = dt₀ * (3 / 2 : ℝ) := by
    rw [Finset.sum_range_succ, add_sub_cancel_left, pow_one]
  rw [ht_diff1, Nat.sub_self] at hstep1
  refine ⟨dt₀, hdt₀_pos, hsum_le, U, W, hu0, hw0, hbdf1, hstep1, hmass, ?_⟩
  simpa only [show 2 - 1 = 1 from rfl, pow_one, Function.comp_apply] using hconv

end L2LogConvergence

end Papers.arxiv_2610_30454
