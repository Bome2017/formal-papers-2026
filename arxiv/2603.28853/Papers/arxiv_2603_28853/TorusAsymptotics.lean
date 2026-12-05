module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.MomentBounds
public import Papers.arxiv_2603_28853.SelfDualMoments

import PaperLib.Probability.FreeConvolution.Greenstein
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Analytic Continuation Along the Self-Dual Torus Fiber and Crossing Error Bounds

This module establishes the complex-analytic continuation of the crossing symmetry equation
from the causal diamond around the self-dual point $\boldsymbol{\rho}_* = (3 - 2\sqrt{2},
3 - 2\sqrt{2})$ onto the bidisc $B(0, 3/16)^2$ covering the self-dual torus fiber, proves
second-order Taylor bounds for the complex crossing factors $\chi(\rho_* e^{i\theta})$ and
$\hat{\rho}(\rho_* e^{i\theta}) / \rho_*$, and derives the quantitative $O(1/\Delta)$ estimate
comparing `charFunRescaled` with its $\mathcal{R}\mathcal{C}$-pushforward in Section 3.2.1
(`\label{thm:maxheavy}`) of Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean
axioms.

## Main declarations

- `torusAnalyticRadius`, `chiTorus`, `qTorus`: analytic continuations of
  $\chi(\rho_* e^w)$ and $\hat{\rho}(\rho_* e^w) / \rho_*$ on $B(0, 3/16)$.
- `chiTorus_mem_slitPlane`, `qTorus_mem_slitPlane`, `re_log_qTorus_lt_sStar`: slit-plane and
  growth bounds on $B(0, 3/16)$.
- `CrossingCorrelator.evalRho_torus_crossing`: exact complex crossing identity on
  $B(0, 3/16) \times B(0, 3/16)$.
- `norm_log_chiTorus_sub_le`, `norm_log_qTorus_add_le`: second-order Taylor bounds on the
  imaginary axis $| \theta | \le 1/8$.
- `CrossingCorrelator.norm_charFunRescaled_sub_reflChiral_le`,
  `HeavyingSequence.charFunRescaled_sub_reflChiral_isBigO`,
  `HeavyingSequence.charFunRescaled_sub_reflChiral_tendsto_zero`: quantitative $O(1/\Delta)$ bound
  and convergence to zero for the crossing error on the self-dual torus fiber.

## Source correspondence

- `\label{thm:maxheavy}` (`main.tex:755-762`): analytic continuation of crossing to the self-dual
  torus fiber and quantitative $\phi_{\nu_n}(\tilde{\boldsymbol{t}}) -
  \phi_{(\mathcal{R}\mathcal{C})_\sharp \nu_n}(\tilde{\boldsymbol{t}}) = O(1/\Delta_n)$ error
  estimate.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_28853

open Asymptotics Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace

/-! ### 1. Analytic torus crossing factors and slit-plane bounds on B(0, 3/16) -/

/-- Radius $3/16$ of the complex disc around $w = 0$ on which the self-dual torus crossing factors
$\chi(\rho_* e^w)$ and $\hat{\rho}(\rho_* e^w)/\rho_*$ remain holomorphic in `Complex.slitPlane`
with convergent crossed-channel OPE integrals. -/
noncomputable def torusAnalyticRadius : ℝ := 3 / 16

theorem torusAnalyticRadius_def : torusAnalyticRadius = 3 / 16 := by rfl

private lemma one_lt_sqrt_two_aux : 1 < Real.sqrt 2 :=
  Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_lt_three_halves : Real.sqrt 2 < 3 / 2 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma one_lt_sStar_aux : 1 < sStar := by
  rw [sStar_def, ← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ?_
  rw [rhoStar_inv]
  linarith [one_lt_sqrt_two_aux, Real.exp_one_lt_d9]

/-- Complexified $\chi(\rho_* e^w) = \sinh((s_* - w)/2)^{-2}$ on the torus cover $w \in \mathbb{C}$.
-/
noncomputable def chiTorus (w : ℂ) : ℂ :=
  (Complex.sinh (((sStar : ℂ) - w) / 2) ^ 2)⁻¹

theorem chiTorus_def (w : ℂ) :
    chiTorus w = (Complex.sinh (((sStar : ℂ) - w) / 2) ^ 2)⁻¹ := by rfl

@[simp] theorem chiTorus_zero : chiTorus 0 = 1 := by
  rw [chiTorus_def, sub_zero]
  have h : Complex.sinh ((sStar : ℂ) / 2) = ((Real.sinh (sStar / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sinh]
  rw [h, sinh_sStar_div_two]; simp

private noncomputable def qTorusHalf (w : ℂ) : ℂ :=
  ((Real.exp (sStar / 2) : ℝ) : ℂ) *
    ((1 - Complex.exp ((w - (sStar : ℂ)) / 2)) / (1 + Complex.exp ((w - (sStar : ℂ)) / 2)))

/-- Complexified crossed-channel radial ratio $\hat{\rho}(\rho_* e^w) / \rho_*$. -/
noncomputable def qTorus (w : ℂ) : ℂ := qTorusHalf w ^ 2

theorem qTorus_def (w : ℂ) :
    qTorus w = (((Real.exp (sStar / 2) : ℝ) : ℂ) *
      ((1 - Complex.exp ((w - (sStar : ℂ)) / 2)) /
        (1 + Complex.exp ((w - (sStar : ℂ)) / 2)))) ^ 2 := by rfl

@[simp] theorem qTorus_zero : qTorus 0 = 1 := by
  rw [qTorus_def, zero_sub, neg_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hval : Real.exp (sStar / 2) *
      ((1 - Real.exp (-(sStar / 2))) / (1 + Real.exp (-(sStar / 2)))) = 1 := by
    rw [exp_sStar_div_two, exp_neg_sStar_div_two]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : 1 + (Real.sqrt 2 - 1) ≠ 0 := by linarith [one_lt_sqrt_two_aux]
    field_simp [hne]; nlinarith
  norm_cast; rw [hval, one_pow]

/-- Real agreement $\chi_{\mathrm{torus}}(u) = \chi(\rho_* e^u)$ for real $u < s_*$. -/
theorem chiTorus_ofReal {u : ℝ} (hu : u < sStar) :
    chiTorus (u : ℂ) = ((chiOfRho (rhoStar * Real.exp u) : ℝ) : ℂ) := by
  have hr : rhoStar * Real.exp u = Real.exp (u - sStar) := by
    rw [← exp_neg_sStar, ← Real.exp_add]; ring_nf
  have hsh : Complex.sinh (((sStar : ℂ) - (u : ℂ)) / 2) =
      ((Real.sinh ((sStar - u) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sinh]
  have hsh_pos : 0 < Real.sinh ((sStar - u) / 2) :=
    Real.sinh_pos_iff.mpr (by linarith)
  have h1m : 1 - Real.exp (u - sStar) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
  have he1 : Real.exp ((sStar - u) / 2) ^ 2 = Real.exp (sStar - u) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have he2 : Real.exp (-((sStar - u) / 2)) ^ 2 = Real.exp (u - sStar) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have he3 : Real.exp ((sStar - u) / 2) * Real.exp (-((sStar - u) / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he4 : Real.exp (sStar - u) * Real.exp (u - sStar) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hreal : (Real.sinh ((sStar - u) / 2) ^ 2)⁻¹ = chiOfRho (rhoStar * Real.exp u) := by
    rw [hr, chiOfRho_apply, Real.sinh_eq]
    have h1 : (Real.exp ((sStar - u) / 2) - Real.exp (-((sStar - u) / 2))) ^ 2 *
        Real.exp (u - sStar) = (1 - Real.exp (u - sStar)) ^ 2 := by
      calc (Real.exp ((sStar - u) / 2) - Real.exp (-((sStar - u) / 2))) ^ 2 *
            Real.exp (u - sStar)
          = (Real.exp (sStar - u) + Real.exp (u - sStar) - 2) * Real.exp (u - sStar) := by
              rw [sub_sq, he1, he2, mul_assoc, he3, mul_one]; ring
        _ = Real.exp (sStar - u) * Real.exp (u - sStar) + Real.exp (u - sStar) ^ 2 -
              2 * Real.exp (u - sStar) := by ring
        _ = (1 - Real.exp (u - sStar)) ^ 2 := by rw [he4]; ring
    have hsub_ne : Real.exp ((sStar - u) / 2) - Real.exp (-((sStar - u) / 2)) ≠ 0 := by
      rw [Real.sinh_eq] at hsh_pos; linarith
    rw [div_pow, inv_div, ← h1]
    field_simp [(Real.exp_pos (u - sStar)).ne', pow_ne_zero 2 hsub_ne]; ring
  rw [chiTorus_def, hsh, ← hreal]; push_cast; rfl

/-- Real agreement $q_{\mathrm{torus}}(u) = \hat{\rho}(\rho_* e^u) / \rho_*$ for all real
$u \in \mathbb{R}$. -/
theorem qTorus_ofReal (u : ℝ) :
    qTorus (u : ℂ) = ((rhoHat (rhoStar * Real.exp u) / rhoStar : ℝ) : ℂ) := by
  have hr : rhoStar * Real.exp u = Real.exp ((u - sStar) / 2) ^ 2 := by
    rw [← exp_neg_sStar, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
  have hsqrt : Real.sqrt (rhoStar * Real.exp u) = Real.exp ((u - sStar) / 2) := by
    rw [hr, Real.sqrt_sq (Real.exp_pos _).le]
  have hreal : (Real.exp (sStar / 2) *
      ((1 - Real.exp ((u - sStar) / 2)) / (1 + Real.exp ((u - sStar) / 2)))) ^ 2 =
      rhoHat (rhoStar * Real.exp u) / rhoStar := by
    rw [rhoHat_apply, hsqrt, ← exp_neg_sStar]
    have hsq : Real.exp (sStar / 2) ^ 2 = (Real.exp (-sStar))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
    rw [mul_pow, hsq, div_eq_inv_mul, mul_comm (Real.exp (-sStar))⁻¹]
    exact (div_eq_mul_inv _ _).symm
  rw [qTorus_def, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp]
  norm_cast

private lemma norm_exp_half_sub_one_lt {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    ‖Complex.exp (w / 2) - 1‖ < 3 / 16 := by
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hhalf : ‖w / 2‖ < 3 / 32 := by rw [norm_div, Complex.norm_ofNat]; linarith
  have hle := Complex.norm_exp_sub_one_le (by linarith : ‖w / 2‖ ≤ 1)
  have hnorm : 2 * ‖w / 2‖ = ‖w‖ := by rw [norm_div, Complex.norm_ofNat]; ring
  linarith

private lemma norm_exp_neg_half_sub_one_lt {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    ‖Complex.exp (-w / 2) - 1‖ < 3 / 16 := by
  rw [show -w / 2 = (-w) / 2 by ring]
  exact norm_exp_half_sub_one_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)

private lemma sinh_sStar_sub_eq (w : ℂ) :
    Complex.sinh (((sStar : ℂ) - w) / 2) =
      Complex.cosh (w / 2) - (Real.sqrt 2 : ℂ) * Complex.sinh (w / 2) := by
  rw [sub_div, Complex.sinh_sub]
  have hsh : Complex.sinh ((sStar : ℂ) / 2) = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sinh, sinh_sStar_div_two]
    exact Complex.ofReal_one
  have hch : Complex.cosh ((sStar : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cosh, cosh_sStar_div_two]
  rw [hsh, hch, one_mul]

private lemma norm_sinh_sStar_sub_sub_one_lt {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    ‖Complex.sinh (((sStar : ℂ) - w) / 2) - 1‖ < 9 / 32 := by
  have he1 : ‖Complex.exp (w / 2) - 1‖ < 3 / 16 := norm_exp_half_sub_one_lt hw
  have he2 : ‖Complex.exp (-w / 2) - 1‖ < 3 / 16 := norm_exp_neg_half_sub_one_lt hw
  have hdiff : Complex.sinh (((sStar : ℂ) - w) / 2) - 1 =
      (((Real.sqrt 2 + 1 : ℝ) : ℂ) * (Complex.exp (-w / 2) - 1) -
        ((Real.sqrt 2 - 1 : ℝ) : ℂ) * (Complex.exp (w / 2) - 1)) / 2 := by
    rw [sinh_sStar_sub_eq, Complex.cosh, Complex.sinh]
    have hneg : -(w / 2) = -w / 2 := by ring
    rw [hneg]; push_cast; ring
  rw [hdiff, norm_div, Complex.norm_ofNat]
  have h1 : ‖((Real.sqrt 2 + 1 : ℝ) : ℂ)‖ = Real.sqrt 2 + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖((Real.sqrt 2 - 1 : ℝ) : ℂ)‖ = Real.sqrt 2 - 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr one_lt_sqrt_two_aux.le)]
  calc ‖((Real.sqrt 2 + 1 : ℝ) : ℂ) * (Complex.exp (-w / 2) - 1) -
          ((Real.sqrt 2 - 1 : ℝ) : ℂ) * (Complex.exp (w / 2) - 1)‖ / 2
      ≤ (‖((Real.sqrt 2 + 1 : ℝ) : ℂ)‖ * ‖Complex.exp (-w / 2) - 1‖ +
          ‖((Real.sqrt 2 - 1 : ℝ) : ℂ)‖ * ‖Complex.exp (w / 2) - 1‖) / 2 := by
        gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
    _ < ((Real.sqrt 2 + 1) * (3 / 16) + (Real.sqrt 2 - 1) * (3 / 16)) / 2 := by
        rw [h1, h2]
        have hpos1 : 0 < Real.sqrt 2 + 1 := by positivity
        have hpos2 : 0 < Real.sqrt 2 - 1 := sub_pos.mpr one_lt_sqrt_two_aux
        nlinarith
    _ = Real.sqrt 2 * (3 / 16) := by ring
    _ < (3 / 2) * (3 / 16) := by nlinarith [sqrt_two_lt_three_halves]
    _ = 9 / 32 := by norm_num

private lemma norm_sinh_sStar_sub_gt {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    23 / 32 < ‖Complex.sinh (((sStar : ℂ) - w) / 2)‖ := by
  have h := norm_sinh_sStar_sub_sub_one_lt hw
  have htri : (1 : ℝ) - ‖Complex.sinh (((sStar : ℂ) - w) / 2)‖ ≤
      ‖Complex.sinh (((sStar : ℂ) - w) / 2) - 1‖ := by
    rw [← norm_one (α := ℂ)]; exact (norm_sub_norm_le (1 : ℂ) _).trans_eq (norm_sub_rev _ _)
  linarith

/-- On `Metric.ball (0 : ℂ) (3 / 16)`, `chiTorus w` lies in `Complex.slitPlane`. -/
theorem chiTorus_mem_slitPlane {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    chiTorus w ∈ Complex.slitPlane := by
  set z := Complex.sinh (((sStar : ℂ) - w) / 2)
  have hz_sub : ‖z - 1‖ < 9 / 32 := norm_sinh_sStar_sub_sub_one_lt hw
  have hre : 23 / 32 < z.re := by
    have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
      simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (z - 1)
    linarith [(abs_lt.mp (h1.trans_lt hz_sub)).1]
  have him : |z.im| < 9 / 32 := by
    have h1 : |z.im| ≤ ‖z - 1‖ := by
      simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (z - 1)
    exact h1.trans_lt hz_sub
  have hz2_re : 0 < (z ^ 2).re := by
    rw [sq, Complex.mul_re]
    have him2 := abs_lt.mp him
    nlinarith
  have hz2_ne : z ^ 2 ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz2_re; exact lt_irrefl 0 hz2_re
  rw [chiTorus_def, Complex.mem_slitPlane_iff]
  left
  rw [Complex.inv_re]
  exact div_pos hz2_re (Complex.normSq_pos.mpr hz2_ne)

private lemma exp_sub_sStar_half_eq (w : ℂ) :
    Complex.exp ((w - (sStar : ℂ)) / 2) =
      ((Real.sqrt 2 - 1 : ℝ) : ℂ) * Complex.exp (w / 2) := by
  rw [sub_div, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, exp_neg_sStar_div_two, mul_comm]

private lemma one_add_exp_sub_sStar_norm_gt {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    (13 / 16 : ℝ) * Real.sqrt 2 < ‖1 + Complex.exp ((w - (sStar : ℂ)) / 2)‖ := by
  have he : ‖Complex.exp (w / 2) - 1‖ < 3 / 16 := norm_exp_half_sub_one_lt hw
  have hdecomp : 1 + Complex.exp ((w - (sStar : ℂ)) / 2) =
      (Real.sqrt 2 : ℂ) + ((Real.sqrt 2 - 1 : ℝ) : ℂ) * (Complex.exp (w / 2) - 1) := by
    rw [exp_sub_sStar_half_eq]; push_cast; ring
  have h1 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have h2 : ‖((Real.sqrt 2 - 1 : ℝ) : ℂ) * (Complex.exp (w / 2) - 1)‖ ≤
      (Real.sqrt 2 - 1) * ‖Complex.exp (w / 2) - 1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr one_lt_sqrt_two_aux.le)]
  have htri : ‖(Real.sqrt 2 : ℂ)‖ - ‖((Real.sqrt 2 - 1 : ℝ) : ℂ) * (Complex.exp (w / 2) - 1)‖ ≤
      ‖1 + Complex.exp ((w - (sStar : ℂ)) / 2)‖ := by
    rw [hdecomp]; simpa [add_comm] using norm_sub_norm_le (Real.sqrt 2 : ℂ)
      (-(((Real.sqrt 2 - 1 : ℝ) : ℂ) * (Complex.exp (w / 2) - 1)))
  have hpos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr one_lt_sqrt_two_aux
  nlinarith

private lemma norm_qTorusHalf_sub_one_lt {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    ‖qTorusHalf w - 1‖ < 1 / 4 := by
  have he : ‖Complex.exp (w / 2) - 1‖ < 3 / 16 := norm_exp_half_sub_one_lt hw
  have hden_norm := one_add_exp_sub_sStar_norm_gt hw
  have hden_ne : 1 + Complex.exp ((w - (sStar : ℂ)) / 2) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden_norm
    nlinarith [one_lt_sqrt_two_aux]
  have hprod_id : ((Real.exp (sStar / 2) : ℝ) : ℂ) * ((Real.sqrt 2 - 1 : ℝ) : ℂ) = 1 := by
    rw [exp_sStar_div_two]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    norm_cast; nlinarith
  have hsub : qTorusHalf w - 1 =
      (Real.sqrt 2 : ℂ) * (1 - Complex.exp (w / 2)) /
        (1 + Complex.exp ((w - (sStar : ℂ)) / 2)) := by
    rw [qTorusHalf, ← mul_div_assoc, div_sub_one hden_ne, exp_sub_sStar_half_eq]
    congr 1
    calc ((Real.exp (sStar / 2) : ℝ) : ℂ) *
            (1 - ((Real.sqrt 2 - 1 : ℝ) : ℂ) * Complex.exp (w / 2)) -
          (1 + ((Real.sqrt 2 - 1 : ℝ) : ℂ) * Complex.exp (w / 2))
        = ((Real.exp (sStar / 2) : ℝ) : ℂ) - 1 -
            (((Real.exp (sStar / 2) : ℝ) : ℂ) * ((Real.sqrt 2 - 1 : ℝ) : ℂ) +
              ((Real.sqrt 2 - 1 : ℝ) : ℂ)) * Complex.exp (w / 2) := by ring
      _ = (Real.sqrt 2 : ℂ) - (1 + ((Real.sqrt 2 - 1 : ℝ) : ℂ)) * Complex.exp (w / 2) := by
          rw [hprod_id, exp_sStar_div_two]; push_cast; ring
      _ = (Real.sqrt 2 : ℂ) * (1 - Complex.exp (w / 2)) := by push_cast; ring
  rw [hsub, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    norm_sub_rev]
  have hden_pos : 0 < (13 / 16 : ℝ) * Real.sqrt 2 := by positivity
  calc Real.sqrt 2 * ‖Complex.exp (w / 2) - 1‖ / ‖1 + Complex.exp ((w - (sStar : ℂ)) / 2)‖
      ≤ Real.sqrt 2 * ‖Complex.exp (w / 2) - 1‖ / ((13 / 16 : ℝ) * Real.sqrt 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_norm.le
    _ < Real.sqrt 2 * (3 / 16) / ((13 / 16 : ℝ) * Real.sqrt 2) := by
        gcongr
    _ = 3 / 13 := by
        have h2ne : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [h2ne]
    _ < 1 / 4 := by norm_num

/-- On `Metric.ball (0 : ℂ) (3 / 16)`, `qTorus w` lies in `Complex.slitPlane`. -/
theorem qTorus_mem_slitPlane {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    qTorus w ∈ Complex.slitPlane := by
  have hq := norm_qTorusHalf_sub_one_lt hw
  have hre : 3 / 4 < (qTorusHalf w).re := by
    have h1 : |(qTorusHalf w).re - 1| ≤ ‖qTorusHalf w - 1‖ := by
      simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (qTorusHalf w - 1)
    linarith [(abs_lt.mp (h1.trans_lt hq)).1]
  have him : |(qTorusHalf w).im| < 1 / 4 := by
    have h1 : |(qTorusHalf w).im| ≤ ‖qTorusHalf w - 1‖ := by
      simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (qTorusHalf w - 1)
    exact h1.trans_lt hq
  rw [qTorus, Complex.mem_slitPlane_iff]
  left
  rw [sq, Complex.mul_re]
  have him2 := abs_lt.mp him
  nlinarith

/-- On `Metric.ball (0 : ℂ) (3 / 16)`, `‖qTorus w‖ < 2` and hence
`(Complex.log (qTorus w)).re < Real.log 2 < 1 < sStar`. -/
theorem re_log_qTorus_lt_sStar {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    (Complex.log (qTorus w)).re < Real.log 2 ∧ Real.log 2 < sStar := by
  have hq := norm_qTorusHalf_sub_one_lt hw
  have hnorm_half : ‖qTorusHalf w‖ < 5 / 4 := by
    have htri : ‖qTorusHalf w‖ ≤ ‖qTorusHalf w - 1‖ + ‖(1 : ℂ)‖ := norm_le_norm_sub_add _ _
    rw [norm_one] at htri; linarith
  have hnorm_pos : 0 < ‖qTorus w‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (qTorus_mem_slitPlane hw))
  have hnorm_lt : ‖qTorus w‖ < 2 := by
    rw [qTorus, norm_pow]
    calc ‖qTorusHalf w‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by gcongr
      _ < 2 := by norm_num
  have hlog_lt : (Complex.log (qTorus w)).re < Real.log 2 := by
    rw [Complex.log_re]
    exact Real.log_lt_log hnorm_pos hnorm_lt
  have hlog2_sStar : Real.log 2 < sStar := by
    rw [sStar_def, rhoStar_inv]
    exact Real.log_lt_log two_pos (by linarith [one_lt_sqrt_two_aux])
  exact ⟨hlog_lt, hlog2_sStar⟩

private lemma hasDerivAt_chiTorus {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    HasDerivAt chiTorus
      (chiTorus w * (Complex.cosh (((sStar : ℂ) - w) / 2) /
        Complex.sinh (((sStar : ℂ) - w) / 2))) w := by
  set S : ℂ → ℂ := fun z ↦ Complex.sinh (((sStar : ℂ) - z) / 2)
  have hS_ne : S w ≠ 0 := by
    have h := norm_sinh_sStar_sub_gt hw
    intro heq; dsimp [S] at heq; rw [heq, norm_zero] at h; linarith
  have hlin : HasDerivAt (fun z : ℂ ↦ ((sStar : ℂ) - z) / 2) (-1 / 2 : ℂ) w :=
    (((hasDerivAt_const w (sStar : ℂ)).sub (hasDerivAt_id' w)).div_const 2).congr_deriv
      (by ring)
  have hS_d : HasDerivAt S (-Complex.cosh (((sStar : ℂ) - w) / 2) / 2) w :=
    ((Complex.hasDerivAt_sinh _).comp w hlin).congr_deriv (by ring)
  have hS2_d := ((hS_d.pow 2).inv (pow_ne_zero 2 hS_ne))
  refine hS2_d.congr_deriv ?_
  rw [chiTorus_def]
  change -(2 * S w ^ 1 * (-Complex.cosh (((sStar : ℂ) - w) / 2) / 2)) / (S w ^ 2) ^ 2 =
    (S w ^ 2)⁻¹ * (Complex.cosh (((sStar : ℂ) - w) / 2) / S w)
  field_simp [hS_ne]

private lemma hasDerivAt_log_qTorus {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    HasDerivAt (fun z : ℂ ↦ Complex.log (qTorus z))
      (-(Complex.sinh (((sStar : ℂ) - w) / 2))⁻¹) w := by
  set u : ℂ → ℂ := fun z ↦ Complex.exp ((z - (sStar : ℂ)) / 2)
  have h_arg : HasDerivAt (fun z : ℂ ↦ (z - (sStar : ℂ)) / 2) (1 / 2 : ℂ) w :=
    (((hasDerivAt_id' w).sub_const (sStar : ℂ)).div_const 2).congr_deriv (by ring)
  have hu_d : HasDerivAt u (u w / 2) w :=
    ((Complex.hasDerivAt_exp _).comp w h_arg).congr_deriv (by dsimp [u]; ring)
  have h1pu_ne : 1 + u w ≠ 0 := by
    have h := one_add_exp_sub_sStar_norm_gt hw
    intro heq; change 1 + u w = 0 at heq; rw [heq, norm_zero] at h
    nlinarith [one_lt_sqrt_two_aux]
  have h1mu_ne : 1 - u w ≠ 0 := by
    have hq := qTorus_mem_slitPlane hw
    have hne : qTorusHalf w ≠ 0 := fun heq ↦
      Complex.slitPlane_ne_zero hq (by rw [qTorus, heq]; simp)
    intro heq; apply hne; rw [qTorusHalf, heq, zero_div, mul_zero]
  have hdiv_d : HasDerivAt (fun z : ℂ ↦ (1 - u z) / (1 + u z))
      (-u w / (1 + u w) ^ 2) w := by
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 - u z) (-(u w / 2)) w :=
      ((hasDerivAt_const w (1 : ℂ)).sub hu_d).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 + u z) (u w / 2) w :=
      ((hasDerivAt_const w (1 : ℂ)).add hu_d).congr_deriv (by ring)
    refine (HasDerivAt.div h1 h2 h1pu_ne).congr_deriv ?_
    field_simp [h1pu_ne]; ring
  have hhalf_d : HasDerivAt qTorusHalf
      (((Real.exp (sStar / 2) : ℝ) : ℂ) * (-u w / (1 + u w) ^ 2)) w :=
    hdiv_d.const_mul _
  have hq_d : HasDerivAt qTorus
      (2 * qTorusHalf w * (((Real.exp (sStar / 2) : ℝ) : ℂ) * (-u w / (1 + u w) ^ 2))) w :=
    (hhalf_d.pow 2).congr_deriv (by ring)
  have hlog_d := (Complex.hasDerivAt_log (qTorus_mem_slitPlane hw)).comp w hq_d
  refine hlog_d.congr_deriv ?_
  have hsinh_eq : Complex.sinh (((sStar : ℂ) - w) / 2) = (1 - u w ^ 2) / (2 * u w) := by
    have hinv : Complex.exp (((sStar : ℂ) - w) / 2) = (u w)⁻¹ := by
      change Complex.exp (((sStar : ℂ) - w) / 2) = (Complex.exp ((w - (sStar : ℂ)) / 2))⁻¹
      rw [← Complex.exp_neg]; congr 1; ring
    have hinv2 : Complex.exp (-(((sStar : ℂ) - w) / 2)) = u w := by
      change Complex.exp (-(((sStar : ℂ) - w) / 2)) = Complex.exp ((w - (sStar : ℂ)) / 2)
      congr 1; ring
    rw [Complex.sinh, hinv, hinv2]; field_simp [Complex.exp_ne_zero _]
  dsimp only [u] at hsinh_eq ⊢
  rw [qTorus, qTorusHalf, hsinh_eq]
  have hexp_ne : ((Real.exp (sStar / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hu_ne : Complex.exp ((w - (sStar : ℂ)) / 2) ≠ 0 := Complex.exp_ne_zero _
  have h1mu2_ne : 1 - Complex.exp ((w - (sStar : ℂ)) / 2) ^ 2 ≠ 0 := by
    rw [show 1 - Complex.exp ((w - (sStar : ℂ)) / 2) ^ 2 = (1 - u w) * (1 + u w) by
      dsimp [u]; ring]
    exact mul_ne_zero h1mu_ne h1pu_ne
  dsimp only [u] at h1mu_ne h1pu_ne
  field_simp [hexp_ne, hu_ne, h1mu_ne, h1pu_ne, h1mu2_ne]
  ring

/-! ### 2. Complex crossing identity on B(0, 3/16)^2 -/

private lemma analyticOnNhd_direct_torus {Δ : ℝ} (G : CrossingCorrelator Δ) (w₁ : ℂ)
    (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    AnalyticOnNhd ℂ (fun w₀ : ℂ ↦
      ∫ h : R2, Complex.exp (w₀ * (h 0 : ℂ) + w₁ * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2))
      (Metric.ball (0 : ℂ) (3 / 16)) := by
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro w₀ hw₀
  rw [Metric.mem_ball, dist_zero_right] at hw₀ hw₁
  set b₀ : ℝ := (‖w₀‖ + 3 / 16) / 2
  set r : ℝ := (3 / 16 - ‖w₀‖) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hb₀_lt : b₀ < sStar := by
    have : b₀ < 3 / 16 := by dsimp [b₀]; linarith
    linarith [one_lt_sStar_aux]
  have hb₁_lt : (3 / 16 : ℝ) < sStar := by linarith [one_lt_sStar_aux]
  let F : ℂ → R2 → ℂ := fun z h ↦ Complex.exp (z * (h 0 : ℂ) + w₁ * (h 1 : ℂ))
  let F' : ℂ → R2 → ℂ := fun z h ↦ (h 0 : ℂ) * Complex.exp (z * (h 0 : ℂ) + w₁ * (h 1 : ℂ))
  let bound : R2 → ℝ := fun h ↦ h 0 * Real.exp ⟪vec2 b₀ (3 / 16), h⟫_ℝ
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (G.baseMeasure : Measure R2) := fun z ↦
    (by fun_prop : Continuous (F z)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' w₀) (G.baseMeasure : Measure R2) :=
    (by fun_prop : Continuous (F' w₀)).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (G.baseMeasure : Measure R2) := by
    refine (G.integrable_shiftedMoment 0 0 (u := vec2 b₀ (3 / 16))
      (by simpa using hb₀_lt) (by simpa using hb₁_lt)).mono' (hF_meas w₀) ?_
    filter_upwards [G.ae_nonneg] with h hh
    simp only [F, pow_zero, one_mul, Complex.norm_exp, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, r2_inner_eq, vec2_zero, vec2_one]
    apply Real.exp_le_exp.mpr
    have hre0 : w₀.re ≤ b₀ :=
      ((le_abs_self w₀.re).trans (Complex.abs_re_le_norm w₀)).trans (by dsimp [b₀]; linarith)
    have hre1 : w₁.re ≤ 3 / 16 :=
      ((le_abs_self w₁.re).trans (Complex.abs_re_le_norm w₁)).trans hw₁.le
    nlinarith [hh.1, hh.2]
  have hbound_int : Integrable bound (G.baseMeasure : Measure R2) := by
    simpa [bound] using G.integrable_shiftedMoment 1 0 (u := vec2 b₀ (3 / 16))
      (by simpa using hb₀_lt) (by simpa using hb₁_lt)
  have hdom : ∀ᵐ h : R2 ∂(G.baseMeasure : Measure R2), ∀ z ∈ Metric.ball w₀ r,
      ‖F' z h‖ ≤ bound h := by
    filter_upwards [G.ae_nonneg] with h hh z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hz_norm : ‖z‖ ≤ b₀ := by
      calc ‖z‖ ≤ ‖z - w₀‖ + ‖w₀‖ := norm_le_norm_sub_add z w₀
        _ ≤ r + ‖w₀‖ := by linarith
        _ = b₀ := by dsimp [r, b₀]; ring
    have hre0 : z.re ≤ b₀ :=
      ((le_abs_self z.re).trans (Complex.abs_re_le_norm z)).trans hz_norm
    have hre1 : w₁.re ≤ 3 / 16 :=
      ((le_abs_self w₁.re).trans (Complex.abs_re_le_norm w₁)).trans hw₁.le
    simp only [F', bound, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.1, Complex.norm_exp,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      r2_inner_eq, vec2_zero, vec2_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hh.1, hh.2])) hh.1
  have hderiv : ∀ᵐ h : R2 ∂(G.baseMeasure : Measure R2), ∀ z ∈ Metric.ball w₀ r,
      HasDerivAt (fun x ↦ F x h) (F' z h) z := by
    refine Filter.Eventually.of_forall fun h z _ ↦ ?_
    have hd : HasDerivAt (fun x : ℂ ↦ x * (h 0 : ℂ) + w₁ * (h 1 : ℂ)) (h 0 : ℂ) z :=
      (((hasDerivAt_id' z).mul_const (h 0 : ℂ)).add_const _).congr_deriv (by ring)
    exact ((Complex.hasDerivAt_exp _).comp z hd).congr_deriv (by dsimp [F']; ring)
  have hda := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hdom hbound_int hderiv).2
  exact hda.differentiableAt.differentiableWithinAt

private lemma analyticOnNhd_crossed_integral_torus {Δ : ℝ} (G : CrossingCorrelator Δ) (w₁ : ℂ)
    (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    AnalyticOnNhd ℂ (fun w₀ : ℂ ↦
      ∫ h : R2, Complex.exp (Complex.log (qTorus w₀) * (h 0 : ℂ) +
        Complex.log (qTorus w₁) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2))
      (Metric.ball (0 : ℂ) (3 / 16)) := by
  refine DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball
  intro w₀ hw₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw₀)
  obtain ⟨_, hlog2_sStar⟩ := re_log_qTorus_lt_sStar hw₀
  let F : ℂ → R2 → ℂ := fun z h ↦
    Complex.exp (Complex.log (qTorus z) * (h 0 : ℂ) + Complex.log (qTorus w₁) * (h 1 : ℂ))
  let F' : ℂ → R2 → ℂ := fun z h ↦
    (-(Complex.sinh (((sStar : ℂ) - z) / 2))⁻¹ * (h 0 : ℂ)) * F z h
  let bound : R2 → ℝ := fun h ↦ 2 * h 0 * Real.exp ⟪vec2 (Real.log 2) (Real.log 2), h⟫_ℝ
  have hmF : ∀ z : ℂ, Measurable (F z) := fun z ↦
    ((measurable_const.mul (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ 0)).measurable).add
      (measurable_const.mul (Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 _ 1)).measurable)).cexp
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (G.baseMeasure : Measure R2) :=
    fun z ↦ (hmF z).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' w₀) (G.baseMeasure : Measure R2) :=
    ((measurable_const.mul (Complex.continuous_ofReal.comp
      (PiLp.continuous_apply 2 _ 0)).measurable).mul (hmF w₀)).aestronglyMeasurable
  have hF_int : Integrable (F w₀) (G.baseMeasure : Measure R2) := by
    refine (G.integrable_shiftedMoment 0 0 (u := vec2 (Real.log 2) (Real.log 2))
      (by simpa using hlog2_sStar) (by simpa using hlog2_sStar)).mono' (hF_meas w₀) ?_
    filter_upwards [G.ae_nonneg] with h hh
    simp only [F, pow_zero, one_mul, Complex.norm_exp, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, r2_inner_eq, vec2_zero, vec2_one]
    exact Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_right (re_log_qTorus_lt_sStar hw₀).1.le hh.1)
      (mul_le_mul_of_nonneg_right (re_log_qTorus_lt_sStar hw₁).1.le hh.2))
  have hbound_int : Integrable bound (G.baseMeasure : Measure R2) := by
    have h1 := (G.integrable_shiftedMoment 1 0 (u := vec2 (Real.log 2) (Real.log 2))
      (by simpa using hlog2_sStar) (by simpa using hlog2_sStar)).const_mul 2
    simpa [bound, mul_assoc] using h1
  have hdom : ∀ᵐ h : R2 ∂(G.baseMeasure : Measure R2), ∀ z ∈ Metric.ball w₀ r,
      ‖F' z h‖ ≤ bound h := by
    filter_upwards [G.ae_nonneg] with h hh z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (3 / 16) := hr_sub hz
    have hsh_gt := norm_sinh_sStar_sub_gt hz_ball
    have hinv_le : ‖-(Complex.sinh (((sStar : ℂ) - z) / 2))⁻¹‖ ≤ 2 := by
      rw [norm_neg, norm_inv]
      exact inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2) (by linarith)
    simp only [F', F, bound, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.1,
      Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, r2_inner_eq, vec2_zero, vec2_one]
    calc ‖-(Complex.sinh (((sStar : ℂ) - z) / 2))⁻¹‖ * h 0 *
          Real.exp ((Complex.log (qTorus z)).re * h 0 + (Complex.log (qTorus w₁)).re * h 1)
        ≤ 2 * h 0 * Real.exp (Real.log 2 * h 0 + Real.log 2 * h 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hinv_le hh.1)
            (Real.exp_le_exp.mpr (add_le_add
              (mul_le_mul_of_nonneg_right (re_log_qTorus_lt_sStar hz_ball).1.le hh.1)
              (mul_le_mul_of_nonneg_right (re_log_qTorus_lt_sStar hw₁).1.le hh.2)))
            (Real.exp_pos _).le (mul_nonneg (by norm_num) hh.1)
      _ = 2 * h 0 * Real.exp (Real.log 2 * h 0 + Real.log 2 * h 1) := rfl
  have hderiv : ∀ᵐ h : R2 ∂(G.baseMeasure : Measure R2), ∀ z ∈ Metric.ball w₀ r,
      HasDerivAt (fun x ↦ F x h) (F' z h) z := by
    refine Filter.Eventually.of_forall fun h z hz ↦ ?_
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (3 / 16) := hr_sub hz
    have hd_arg : HasDerivAt
        (fun x : ℂ ↦ Complex.log (qTorus x) * (h 0 : ℂ) + Complex.log (qTorus w₁) * (h 1 : ℂ))
        (-(Complex.sinh (((sStar : ℂ) - z) / 2))⁻¹ * (h 0 : ℂ)) z :=
      (((hasDerivAt_log_qTorus hz_ball).mul_const (h 0 : ℂ)).add_const _).congr_deriv
        (by ring)
    exact ((Complex.hasDerivAt_exp _).comp z hd_arg).congr_deriv (by dsimp [F', F]; ring)
  have hda := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hdom hbound_int hderiv).2
  exact hda.differentiableAt.differentiableWithinAt

private lemma analyticOnNhd_crossed_torus {Δ : ℝ} (G : CrossingCorrelator Δ) (w₁ : ℂ)
    (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    AnalyticOnNhd ℂ (fun w₀ : ℂ ↦
      chiTorus w₀ ^ (Δ : ℂ) * chiTorus w₁ ^ (Δ : ℂ) *
        ∫ h : R2, Complex.exp (Complex.log (qTorus w₀) * (h 0 : ℂ) +
          Complex.log (qTorus w₁) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2))
      (Metric.ball (0 : ℂ) (3 / 16)) := by
  have hchi : AnalyticOnNhd ℂ (fun w₀ : ℂ ↦ chiTorus w₀ ^ (Δ : ℂ))
      (Metric.ball (0 : ℂ) (3 / 16)) := by
    refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) Metric.isOpen_ball
    exact ((hasDerivAt_chiTorus hw₀).cpow_const
      (chiTorus_mem_slitPlane hw₀) (c := (Δ : ℂ))).differentiableAt.differentiableWithinAt
  exact (hchi.mul analyticOnNhd_const).mul (analyticOnNhd_crossed_integral_torus G w₁ hw₁)

/-- Complexified crossing equation on the bidisc $B(0, 3/16)^2$ covering the self-dual torus
fiber:
$\int \exp(w_0 h_0 + w_1 h_1)\, d\mu_{\mathrm{base}}(\boldsymbol{h}) =
\chi_{\mathrm{torus}}(w_0)^\Delta \chi_{\mathrm{torus}}(w_1)^\Delta
\int \exp(\log q_{\mathrm{torus}}(w_0) h_0 + \log q_{\mathrm{torus}}(w_1) h_1)\,
d\mu_{\mathrm{base}}(\boldsymbol{h})$. -/
theorem CrossingCorrelator.evalRho_torus_crossing {Δ : ℝ} (G : CrossingCorrelator Δ)
    {w₀ w₁ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) (3 / 16))
    (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) (3 / 16)) :
    (∫ h : R2, Complex.exp (w₀ * (h 0 : ℂ) + w₁ * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2)) =
      chiTorus w₀ ^ (Δ : ℂ) * chiTorus w₁ ^ (Δ : ℂ) *
        ∫ h : R2, Complex.exp (Complex.log (qTorus w₀) * (h 0 : ℂ) +
          Complex.log (qTorus w₁) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2) := by
  have hreal_eq : ∀ u₀ ∈ Set.Ioo (-(3 / 16) : ℝ) (3 / 16),
      ∀ u₁ ∈ Set.Ioo (-(3 / 16) : ℝ) (3 / 16),
      (∫ h : R2, Complex.exp ((u₀ : ℂ) * (h 0 : ℂ) + (u₁ : ℂ) * (h 1 : ℂ))
        ∂(G.baseMeasure : Measure R2)) =
      chiTorus (u₀ : ℂ) ^ (Δ : ℂ) * chiTorus (u₁ : ℂ) ^ (Δ : ℂ) *
        ∫ h : R2, Complex.exp (Complex.log (qTorus (u₀ : ℂ)) * (h 0 : ℂ) +
          Complex.log (qTorus (u₁ : ℂ)) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2) := by
    intro u₀ hu₀ u₁ hu₁
    have hu₀_star : u₀ < sStar := by linarith [hu₀.2, one_lt_sStar_aux]
    have hu₁_star : u₁ < sStar := by linarith [hu₁.2, one_lt_sStar_aux]
    have hr₀ := rhoStar_mul_exp_mem_Ioo hu₀_star
    have hr₁ := rhoStar_mul_exp_mem_Ioo hu₁_star
    have hq₀_pos : 0 < rhoHat (rhoStar * Real.exp u₀) / rhoStar :=
      div_pos (rhoHat_mem_Ioo hr₀).1 rhoStar_pos
    have hq₁_pos : 0 < rhoHat (rhoStar * Real.exp u₁) / rhoStar :=
      div_pos (rhoHat_mem_Ioo hr₁).1 rhoStar_pos
    have hint_l := G.integrable_shiftedMoment 0 0 (u := vec2 u₀ u₁)
      (by simpa using hu₀_star) (by simpa using hu₁_star)
    have hLHS : (∫ h : R2, Complex.exp ((u₀ : ℂ) * (h 0 : ℂ) + (u₁ : ℂ) * (h 1 : ℂ))
        ∂(G.baseMeasure : Measure R2)) =
        ((G.evalRho (rhoStar * Real.exp u₀) (rhoStar * Real.exp u₁) : ℝ) : ℂ) := by
      have heq_f : (fun h : R2 ↦ Complex.exp ((u₀ : ℂ) * (h 0 : ℂ) + (u₁ : ℂ) * (h 1 : ℂ))) =
          fun h : R2 ↦ ((Real.exp (u₀ * h 0 + u₁ * h 1) : ℝ) : ℂ) := by
        ext h; push_cast; rfl
      have hint_r : Integrable (fun h : R2 ↦ Real.exp (u₀ * h 0 + u₁ * h 1))
          (G.baseMeasure : Measure R2) := by simpa [r2_inner_eq] using hint_l
      have hcoe := Complex.ofRealCLM.integral_comp_comm hint_r
      simp only [Complex.ofRealCLM_apply] at hcoe
      rw [heq_f, hcoe, G.evalRho_def]; congr 2 with h
      rw [mul_div_cancel_left₀ _ rhoStar_ne_zero, mul_div_cancel_left₀ _ rhoStar_ne_zero,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp, Real.log_exp, ← Real.exp_add]
    have hRHS_int : (∫ h : R2, Complex.exp (Complex.log (qTorus (u₀ : ℂ)) * (h 0 : ℂ) +
        Complex.log (qTorus (u₁ : ℂ)) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2)) =
        ((G.evalRho (rhoHat (rhoStar * Real.exp u₀))
          (rhoHat (rhoStar * Real.exp u₁)) : ℝ) : ℂ) := by
      have heq_f : (fun h : R2 ↦ Complex.exp (Complex.log (qTorus (u₀ : ℂ)) * (h 0 : ℂ) +
            Complex.log (qTorus (u₁ : ℂ)) * (h 1 : ℂ))) =
          fun h : R2 ↦ (((rhoHat (rhoStar * Real.exp u₀) / rhoStar) ^ (h 0) *
            (rhoHat (rhoStar * Real.exp u₁) / rhoStar) ^ (h 1) : ℝ) : ℂ) := by
        ext h
        rw [qTorus_ofReal, qTorus_ofReal, ← Complex.ofReal_log hq₀_pos.le,
          ← Complex.ofReal_log hq₁_pos.le, Real.rpow_def_of_pos hq₀_pos,
          Real.rpow_def_of_pos hq₁_pos, ← Real.exp_add]
        push_cast; ring_nf
      have hint_hat : Integrable (fun h : R2 ↦ (rhoHat (rhoStar * Real.exp u₀) / rhoStar) ^ (h 0) *
          (rhoHat (rhoStar * Real.exp u₁) / rhoStar) ^ (h 1)) (G.baseMeasure : Measure R2) := by
        simpa using G.integrable_moment_radial (rhoHat_mem_Ioo hr₀) (rhoHat_mem_Ioo hr₁) 0 0
      have hcoe := Complex.ofRealCLM.integral_comp_comm hint_hat
      simp only [Complex.ofRealCLM_apply] at hcoe
      rw [heq_f, hcoe, G.evalRho_def]
    have hchi_eq : chiTorus (u₀ : ℂ) ^ (Δ : ℂ) * chiTorus (u₁ : ℂ) ^ (Δ : ℂ) =
        (((chiOfRho (rhoStar * Real.exp u₀) *
          chiOfRho (rhoStar * Real.exp u₁)) ^ Δ : ℝ) : ℂ) := by
      rw [chiTorus_ofReal hu₀_star, chiTorus_ofReal hu₁_star,
        ← Complex.ofReal_cpow (chiOfRho_pos hr₀).le,
        ← Complex.ofReal_cpow (chiOfRho_pos hr₁).le,
        ← Complex.ofReal_mul, Real.mul_rpow (chiOfRho_pos hr₀).le (chiOfRho_pos hr₁).le]
    rw [hLHS, hRHS_int, hchi_eq, ← Complex.ofReal_mul, G.evalRho_crossing hr₀ hr₁]
  have hstep1 : ∀ u₁ ∈ Set.Ioo (-(3 / 16) : ℝ) (3 / 16), ∀ w ∈ Metric.ball (0 : ℂ) (3 / 16),
      (∫ h : R2, Complex.exp (w * (h 0 : ℂ) + (u₁ : ℂ) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2)) =
      chiTorus w ^ (Δ : ℂ) * chiTorus (u₁ : ℂ) ^ (Δ : ℂ) *
        ∫ h : R2, Complex.exp (Complex.log (qTorus w) * (h 0 : ℂ) +
          Complex.log (qTorus (u₁ : ℂ)) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2) := by
    intro u₁ hu₁
    have hu₁_ball : (u₁ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr hu₁
    exact ProbabilityTheory.eqOn_of_preconnected_of_real_Ioo Metric.isPreconnected_ball
      (analyticOnNhd_direct_torus G (u₁ : ℂ) hu₁_ball)
      (analyticOnNhd_crossed_torus G (u₁ : ℂ) hu₁_ball) (x₀ := 0) (δ := 3 / 16)
      (by norm_num) (Metric.mem_ball_self (by norm_num)) fun u₀ hu₀ ↦
      hreal_eq u₀ (by simpa using hu₀) u₁ hu₁
  have hswap_direct : AnalyticOnNhd ℂ (fun w : ℂ ↦
      ∫ h : R2, Complex.exp (w₀ * (h 0 : ℂ) + w * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2))
      (Metric.ball (0 : ℂ) (3 / 16)) := by
    have heq : (fun w : ℂ ↦
        ∫ h : R2, Complex.exp (w₀ * (h 0 : ℂ) + w * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2)) =
        fun w : ℂ ↦
          ∫ h : R2, Complex.exp (w * (h 0 : ℂ) + w₀ * (h 1 : ℂ))
            ∂(G.baseMeasure : Measure R2) := by
      ext w; conv_lhs => rw [← G.chiral_symm]
      have hm : Measurable (fun h : R2 ↦ Complex.exp (w₀ * (h 0 : ℂ) + w * (h 1 : ℂ))) :=
        ((measurable_const.mul (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 _ 0)).measurable).add
          (measurable_const.mul (Complex.continuous_ofReal.comp
            (PiLp.continuous_apply 2 _ 1)).measurable)).cexp
      rw [integral_map measurable_chiralSwap.aemeasurable hm.aestronglyMeasurable]
      congr 1 with h; simp [add_comm]
    rw [heq]; exact analyticOnNhd_direct_torus G w₀ hw₀
  have hswap_crossed : AnalyticOnNhd ℂ (fun w : ℂ ↦
      chiTorus w₀ ^ (Δ : ℂ) * chiTorus w ^ (Δ : ℂ) *
        ∫ h : R2, Complex.exp (Complex.log (qTorus w₀) * (h 0 : ℂ) +
          Complex.log (qTorus w) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2))
      (Metric.ball (0 : ℂ) (3 / 16)) := by
    have heq : (fun w : ℂ ↦
        chiTorus w₀ ^ (Δ : ℂ) * chiTorus w ^ (Δ : ℂ) *
          ∫ h : R2, Complex.exp (Complex.log (qTorus w₀) * (h 0 : ℂ) +
            Complex.log (qTorus w) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2)) =
        fun w : ℂ ↦
          chiTorus w ^ (Δ : ℂ) * chiTorus w₀ ^ (Δ : ℂ) *
            ∫ h : R2, Complex.exp (Complex.log (qTorus w) * (h 0 : ℂ) +
              Complex.log (qTorus w₀) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2) := by
      ext w; conv_lhs => rw [← G.chiral_symm]
      have hm : Measurable (fun h : R2 ↦ Complex.exp (Complex.log (qTorus w₀) * (h 0 : ℂ) +
          Complex.log (qTorus w) * (h 1 : ℂ))) :=
        ((measurable_const.mul (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 _ 0)).measurable).add
          (measurable_const.mul (Complex.continuous_ofReal.comp
            (PiLp.continuous_apply 2 _ 1)).measurable)).cexp
      rw [integral_map measurable_chiralSwap.aemeasurable hm.aestronglyMeasurable]
      congr 1; · ring
      · congr 1 with h; simp [add_comm]
    rw [heq]; exact analyticOnNhd_crossed_torus G w₀ hw₀
  exact ProbabilityTheory.eqOn_of_preconnected_of_real_Ioo Metric.isPreconnected_ball
    hswap_direct hswap_crossed (x₀ := 0) (δ := 3 / 16) (by norm_num)
    (Metric.mem_ball_self (by norm_num)) (fun u₁ hu₁ ↦ hstep1 u₁ (by simpa using hu₁) w₀ hw₀) hw₁

/-! ### 3. Second-order Taylor bounds on the torus imaginary axis -/

private lemma imag_mem_ball {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    Complex.I * (θ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) := by
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  linarith

private lemma norm_sinh_sStar_sub_imag_ge (τ : ℝ) :
    1 ≤ ‖Complex.sinh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2)‖ := by
  have heq : Complex.sinh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2) =
      ((Real.cos (τ / 2) : ℂ) - Complex.I * ((Real.sqrt 2 * Real.sin (τ / 2) : ℝ) : ℂ)) := by
    rw [sinh_sStar_sub_eq, show Complex.I * (τ : ℂ) / 2 = ((τ / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_mul]
    ring
  rw [heq, Complex.norm_def]
  apply Real.le_sqrt_of_sq_le
  rw [one_pow, Complex.normSq_apply]
  have hre : ((Real.cos (τ / 2) : ℂ) -
      Complex.I * ((Real.sqrt 2 * Real.sin (τ / 2) : ℝ) : ℂ)).re = Real.cos (τ / 2) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him : ((Real.cos (τ / 2) : ℂ) -
      Complex.I * ((Real.sqrt 2 * Real.sin (τ / 2) : ℝ) : ℂ)).im =
      -(Real.sqrt 2 * Real.sin (τ / 2)) := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [hre, him]
  nlinarith [Real.cos_sq_add_sin_sq (τ / 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sq_nonneg (Real.sin (τ / 2))]

private lemma norm_cosh_sStar_sub_imag_le (τ : ℝ) :
    ‖Complex.cosh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2)‖ ≤ Real.sqrt 2 := by
  have hch : Complex.cosh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2) =
      ((Real.sqrt 2 * Real.cos (τ / 2) : ℝ) : ℂ) - Complex.I * (Real.sin (τ / 2) : ℂ) := by
    rw [sub_div, Complex.cosh_sub]
    have hsh : Complex.sinh ((sStar : ℂ) / 2) = 1 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sinh, sinh_sStar_div_two]
      exact Complex.ofReal_one
    have hch0 : Complex.cosh ((sStar : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cosh, cosh_sStar_div_two]
    rw [hsh, hch0, one_mul, show Complex.I * (τ : ℂ) / 2 = ((τ / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.ofReal_mul]
    ring
  rw [hch, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply]
  have hre : (((Real.sqrt 2 * Real.cos (τ / 2) : ℝ) : ℂ) -
      Complex.I * (Real.sin (τ / 2) : ℂ)).re = Real.sqrt 2 * Real.cos (τ / 2) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him : (((Real.sqrt 2 * Real.cos (τ / 2) : ℝ) : ℂ) -
      Complex.I * (Real.sin (τ / 2) : ℂ)).im = -Real.sin (τ / 2) := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [hre, him]
  nlinarith [Real.cos_sq_add_sin_sq (τ / 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sq_nonneg (Real.sin (τ / 2))]

private lemma abs_mem_uIcc_le {τ θ : ℝ} (hτ : τ ∈ Set.uIcc 0 θ) : |τ| ≤ |θ| := by
  rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith

/-- Quadratic Taylor bound $\|\log \chi_{\mathrm{torus}}(i\theta) - i\sqrt{2}\,\theta\| \le
\frac{1}{2}\theta^2$ for all $|\theta| \le 1/8$. -/
theorem norm_log_chiTorus_sub_le {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    ‖Complex.log (chiTorus (Complex.I * (θ : ℂ))) - Complex.I * (Real.sqrt 2 : ℂ) * (θ : ℂ)‖ ≤
      (1 / 2 : ℝ) * θ ^ 2 := by
  set coth : ℝ → ℂ := fun τ ↦
    Complex.cosh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2) /
      Complex.sinh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2)
  have hcoth0 : coth 0 = (Real.sqrt 2 : ℂ) := by
    dsimp [coth]
    simp only [mul_zero, sub_zero]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
      cosh_sStar_div_two, sinh_sStar_div_two]
    simp
  have hcoth_d : ∀ τ : ℝ, HasDerivAt coth
      (Complex.I / (2 * Complex.sinh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2) ^ 2)) τ := by
    intro τ
    have hsh_ne : Complex.sinh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2) ≠ 0 := by
      have h := norm_sinh_sStar_sub_imag_ge τ
      intro heq; rw [heq, norm_zero] at h; linarith
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I τ := by
      simpa using (hasDerivAt_id' τ).ofReal_comp.const_mul Complex.I
    have hd_arg : HasDerivAt (fun s : ℝ ↦ ((sStar : ℂ) - Complex.I * (s : ℂ)) / 2)
        (-Complex.I / 2) τ :=
      (((hasDerivAt_const τ (sStar : ℂ)).sub hlin).div_const 2).congr_deriv (by ring)
    have hd_ch := (Complex.hasDerivAt_cosh _).comp τ hd_arg
    have hd_sh := (Complex.hasDerivAt_sinh _).comp τ hd_arg
    refine (hd_ch.div hd_sh hsh_ne).congr_deriv ?_
    dsimp only [Function.comp_apply]
    have hid := Complex.cosh_sq_sub_sinh_sq (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2)
    set z : ℂ := ((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2
    calc (Complex.sinh z * (-Complex.I / 2) * Complex.sinh z -
            Complex.cosh z * (Complex.cosh z * (-Complex.I / 2))) / Complex.sinh z ^ 2
        = ((Complex.cosh z ^ 2 - Complex.sinh z ^ 2) * Complex.I) / (2 * Complex.sinh z ^ 2) := by
            ring
      _ = Complex.I / (2 * Complex.sinh z ^ 2) := by rw [hid, one_mul]
  have hcoth_sub_le : ∀ τ : ℝ, ‖coth τ - (Real.sqrt 2 : ℂ)‖ ≤ (1 / 2 : ℝ) * |τ| := by
    intro τ
    rw [← hcoth0]
    refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hcoth_d s).hasDerivWithinAt) (fun s _ ↦ ?_) (convex_uIcc 0 τ)
      Set.left_mem_uIcc Set.right_mem_uIcc).trans_eq (by rw [sub_zero, Real.norm_eq_abs])
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, norm_pow]
    have h1 := norm_sinh_sStar_sub_imag_ge s
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by nlinarith)
  set F : ℝ → ℂ := fun τ ↦
    Complex.log (chiTorus (Complex.I * (τ : ℂ))) - Complex.I * (Real.sqrt 2 : ℂ) * (τ : ℂ)
  have hF0 : F 0 = 0 := by simp [F]
  have hF_d : ∀ τ ∈ Set.uIcc 0 θ,
      HasDerivWithinAt F (Complex.I * (coth τ - (Real.sqrt 2 : ℂ))) (Set.uIcc 0 θ) τ := by
    intro τ hτ
    have hτ_ball : Complex.I * (τ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) :=
      imag_mem_ball ((abs_mem_uIcc_le hτ).trans hθ)
    have hd_chi : HasDerivAt (fun s : ℝ ↦ chiTorus (Complex.I * (s : ℂ)))
        (chiTorus (Complex.I * (τ : ℂ)) * coth τ * Complex.I) τ := by
      have hd_arg : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I τ := by
        simpa using ((hasDerivAt_id' τ).ofReal_comp.const_mul Complex.I)
      exact ((hasDerivAt_chiTorus hτ_ball).comp τ hd_arg).congr_deriv (by dsimp [coth])
    have hd_log := (Complex.hasDerivAt_log (chiTorus_mem_slitPlane hτ_ball)).comp τ hd_chi
    have hchi_ne : chiTorus (Complex.I * (τ : ℂ)) ≠ 0 :=
      Complex.slitPlane_ne_zero (chiTorus_mem_slitPlane hτ_ball)
    have hd_lin : HasDerivAt (fun s : ℝ ↦ Complex.I * (Real.sqrt 2 : ℂ) * (s : ℂ))
        (Complex.I * (Real.sqrt 2 : ℂ)) τ := by
      simpa using ((hasDerivAt_id' τ).ofReal_comp.const_mul (Complex.I * (Real.sqrt 2 : ℂ)))
    refine ((hd_log.sub hd_lin).congr_deriv ?_).hasDerivWithinAt
    dsimp [coth]; field_simp [hchi_ne]
  have hF_bd : ∀ τ ∈ Set.uIcc 0 θ,
      ‖Complex.I * (coth τ - (Real.sqrt 2 : ℂ))‖ ≤ (1 / 2 : ℝ) * |θ| := fun τ hτ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (hcoth_sub_le τ).trans (mul_le_mul_of_nonneg_left (abs_mem_uIcc_le hτ) (by norm_num))
  calc ‖Complex.log (chiTorus (Complex.I * (θ : ℂ))) -
          Complex.I * (Real.sqrt 2 : ℂ) * (θ : ℂ)‖
      = ‖F θ - F 0‖ := by simp [F, hF0]
    _ ≤ ((1 / 2 : ℝ) * |θ|) * ‖θ - 0‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_d hF_bd (convex_uIcc 0 θ)
          Set.left_mem_uIcc Set.right_mem_uIcc
    _ = (1 / 2 : ℝ) * θ ^ 2 := by
        rw [sub_zero, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]

/-- Quadratic Taylor bound $\|\log q_{\mathrm{torus}}(i\theta) + i\theta\| \le \theta^2$ for all
$|\theta| \le 1/8$. -/
theorem norm_log_qTorus_add_le {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    ‖Complex.log (qTorus (Complex.I * (θ : ℂ))) + Complex.I * (θ : ℂ)‖ ≤ θ ^ 2 := by
  set invSh : ℝ → ℂ := fun τ ↦ (Complex.sinh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2))⁻¹
  have hinvSh0 : invSh 0 = 1 := by
    dsimp [invSh]
    simp only [mul_zero, sub_zero]
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sinh, sinh_sStar_div_two]
    simp
  have hinvSh_d : ∀ τ : ℝ, HasDerivAt invSh
      (Complex.I * Complex.cosh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2) /
        (2 * Complex.sinh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2) ^ 2)) τ := by
    intro τ
    have hsh_ne : Complex.sinh (((sStar : ℂ) - Complex.I * (τ : ℂ)) / 2) ≠ 0 := by
      have h := norm_sinh_sStar_sub_imag_ge τ
      intro heq; rw [heq, norm_zero] at h; linarith
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I τ := by
      simpa using (hasDerivAt_id' τ).ofReal_comp.const_mul Complex.I
    have hd_arg : HasDerivAt (fun s : ℝ ↦ ((sStar : ℂ) - Complex.I * (s : ℂ)) / 2)
        (-Complex.I / 2) τ :=
      (((hasDerivAt_const τ (sStar : ℂ)).sub hlin).div_const 2).congr_deriv (by ring)
    have hd_sh := (Complex.hasDerivAt_sinh _).comp τ hd_arg
    refine (hd_sh.inv hsh_ne).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  have hinvSh_sub_le : ∀ τ : ℝ, ‖invSh τ - 1‖ ≤ |τ| := by
    intro τ
    rw [← hinvSh0]
    refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hinvSh_d s).hasDerivWithinAt) (fun s _ ↦ ?_) (convex_uIcc 0 τ)
      Set.left_mem_uIcc Set.right_mem_uIcc).trans_eq (by rw [sub_zero, Real.norm_eq_abs, one_mul])
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_ofNat, norm_pow]
    have hsh_ge := norm_sinh_sStar_sub_imag_ge s
    have hch_le := norm_cosh_sStar_sub_imag_le s
    calc ‖Complex.cosh (((sStar : ℂ) - Complex.I * (s : ℂ)) / 2)‖ /
          (2 * ‖Complex.sinh (((sStar : ℂ) - Complex.I * (s : ℂ)) / 2)‖ ^ 2)
        ≤ Real.sqrt 2 / (2 * 1 ^ 2) :=
          div_le_div₀ (Real.sqrt_nonneg 2) hch_le (by norm_num) (by nlinarith)
      _ ≤ 1 := by nlinarith [sqrt_two_lt_three_halves]
  set F : ℝ → ℂ := fun τ ↦ Complex.log (qTorus (Complex.I * (τ : ℂ))) + Complex.I * (τ : ℂ)
  have hF0 : F 0 = 0 := by simp [F]
  have hF_d : ∀ τ ∈ Set.uIcc 0 θ,
      HasDerivWithinAt F (Complex.I * (1 - invSh τ)) (Set.uIcc 0 θ) τ := by
    intro τ hτ
    have hτ_ball : Complex.I * (τ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) :=
      imag_mem_ball ((abs_mem_uIcc_le hτ).trans hθ)
    have hd_arg : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I τ := by
      simpa using ((hasDerivAt_id' τ).ofReal_comp.const_mul Complex.I)
    have hd_log := (hasDerivAt_log_qTorus hτ_ball).comp τ hd_arg
    have hd_lin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I τ := hd_arg
    refine ((hd_log.add hd_lin).congr_deriv ?_).hasDerivWithinAt
    dsimp [invSh]; ring
  have hF_bd : ∀ τ ∈ Set.uIcc 0 θ,
      ‖Complex.I * (1 - invSh τ)‖ ≤ |θ| := fun τ hτ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
    exact (hinvSh_sub_le τ).trans (abs_mem_uIcc_le hτ)
  calc ‖Complex.log (qTorus (Complex.I * (θ : ℂ))) + Complex.I * (θ : ℂ)‖
      = ‖F θ - F 0‖ := by simp [F, hF0]
    _ ≤ |θ| * ‖θ - 0‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_d hF_bd (convex_uIcc 0 θ)
          Set.left_mem_uIcc Set.right_mem_uIcc
    _ = θ ^ 2 := by rw [sub_zero, Real.norm_eq_abs, ← sq, sq_abs]

/-- Real part bound $\mathrm{Re} \log q_{\mathrm{torus}}(i\theta) \le \theta^2$ for
$|\theta| \le 1/8$. -/
theorem re_log_qTorus_imag_le {θ : ℝ} (hθ : |θ| ≤ 1 / 8) :
    (Complex.log (qTorus (Complex.I * (θ : ℂ)))).re ≤ θ ^ 2 := by
  have h1 : (Complex.log (qTorus (Complex.I * (θ : ℂ)))).re =
      (Complex.log (qTorus (Complex.I * (θ : ℂ))) + Complex.I * (θ : ℂ)).re := by
    simp
  rw [h1]
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_log_qTorus_add_le hθ)

/-- Norm contraction $\|\chi_{\mathrm{torus}}(i\theta)^\Delta\| \le 1$ and
$\mathrm{Re} \log \chi_{\mathrm{torus}}(i\theta) \le 0$ for all $\theta \in \mathbb{R}$
and $\Delta \ge 0$. -/
theorem norm_chiTorus_cpow_le_one (θ : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖chiTorus (Complex.I * (θ : ℂ)) ^ (Δ : ℂ)‖ ≤ 1 := by
  have hsh_ge := norm_sinh_sStar_sub_imag_ge θ
  have hchi_pos : 0 < ‖chiTorus (Complex.I * (θ : ℂ))‖ := by
    rw [chiTorus_def, norm_inv, norm_pow]; positivity
  have hchi_le : ‖chiTorus (Complex.I * (θ : ℂ))‖ ≤ 1 := by
    rw [chiTorus_def, norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp hchi_pos), Complex.norm_exp, Complex.mul_re,
    Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr
    (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hchi_pos.le hchi_le) hΔ)

/-! ### 4. Quantitative O(1/Δ) crossing error on the self-dual torus fiber -/

private lemma sq_add_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma norm_exp_sub_exp_le (a b : ℂ) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ * Real.exp (max a.re b.re) := by
  set F : ℝ → ℂ := fun t ↦ Complex.exp (b + (t : ℂ) * (a - b))
  have hF_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivWithinAt F ((a - b) * F t) (Set.uIcc 0 1) t := fun t _ ↦ by
    have hd_arg : HasDerivAt (fun s : ℝ ↦ b + (s : ℂ) * (a - b)) (a - b) t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.mul_const (a - b)).const_add b
    exact ((Complex.hasDerivAt_exp _).comp t hd_arg).hasDerivWithinAt.congr_deriv
      (by dsimp [F]; ring)
  have hF_bd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖(a - b) * F t‖ ≤ ‖a - b‖ * Real.exp (max a.re b.re) := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at ht
    rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    dsimp [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have hre : (b + (t : ℂ) * (a - b)).re = (1 - t) * b.re + t * a.re := by simp; ring
    rw [hre]
    have hm : (1 - t) * b.re + t * a.re ≤ (1 - t) * max a.re b.re + t * max a.re b.re :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [ht.2]))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1)
    linarith
  simpa [F] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF_d hF_bd
    (convex_uIcc 0 1) Set.left_mem_uIcc Set.right_mem_uIcc

private lemma rescaledMeasure_snd_sq_integral {Δ : ℝ} (G : CrossingCorrelator Δ) :
    (∫ η : R2, η 1 ^ 2 ∂(G.rescaledMeasure : Measure R2)) =
      ∫ η : R2, η 0 ^ 2 ∂(G.rescaledMeasure : Measure R2) := by
  conv_lhs => rw [← G.rescaledMeasure_chiral]
  have hm : Measurable (fun η : R2 ↦ η 1 ^ 2) :=
    (PiLp.continuous_apply 2 _ 1).measurable.pow_const 2
  rw [integral_map measurable_chiralSwap.aemeasurable hm.aestronglyMeasurable]
  simp

private lemma rescaledMeasure_fst_sq_integral {Δ : ℝ} (G : CrossingCorrelator Δ) :
    (∫ η : R2, η 0 ^ 2 ∂(G.rescaledMeasure : Measure R2)) = G.pureMoment 2 / Δ ^ 2 := by
  rw [G.toMeasure_rescaledMeasure]
  have hm : Measurable (fun η : R2 ↦ η 0 ^ 2) :=
    (PiLp.continuous_apply 2 _ 0).measurable.pow_const 2
  rw [integral_map (continuous_const_smul Δ⁻¹).measurable.aemeasurable hm.aestronglyMeasurable]
  have heq : (fun h : R2 ↦ (Δ⁻¹ • h) 0 ^ 2) = fun h : R2 ↦ (Δ ^ 2)⁻¹ * h 0 ^ 2 := by
    ext h; simp [PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
  rw [heq, integral_const_mul, ← G.pureMoment_eq 2, div_eq_inv_mul]

private lemma integrable_fst_sq_rescaledMeasure {Δ : ℝ} (G : CrossingCorrelator Δ) :
    Integrable (fun η : R2 ↦ η 0 ^ 2) (G.rescaledMeasure : Measure R2) := by
  rw [G.toMeasure_rescaledMeasure]
  have hm : Measurable (fun η : R2 ↦ η 0 ^ 2) :=
    (PiLp.continuous_apply 2 _ 0).measurable.pow_const 2
  rw [integrable_map_measure hm.aestronglyMeasurable
    (continuous_const_smul Δ⁻¹).measurable.aemeasurable]
  have heq : (fun h : R2 ↦ h 0 ^ 2) ∘ (fun h : R2 ↦ Δ⁻¹ • h) =
      fun h : R2 ↦ (Δ ^ 2)⁻¹ * h 0 ^ 2 := by
    ext h; simp [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
  rw [heq]
  exact ((by simpa using G.integrable_moment 2 0 : Integrable (fun h : R2 ↦ h 0 ^ 2)
    (G.baseMeasure : Measure R2))).const_mul _

private lemma integrable_snd_sq_rescaledMeasure {Δ : ℝ} (G : CrossingCorrelator Δ) :
    Integrable (fun η : R2 ↦ η 1 ^ 2) (G.rescaledMeasure : Measure R2) := by
  conv_rhs => rw [← G.rescaledMeasure_chiral]
  have hm : Measurable (fun η : R2 ↦ η 1 ^ 2) :=
    (PiLp.continuous_apply 2 _ 1).measurable.pow_const 2
  rw [integrable_map_measure hm.aestronglyMeasurable measurable_chiralSwap.aemeasurable]
  simpa [Function.comp_def] using integrable_fst_sq_rescaledMeasure G

private lemma norm_P_ex_sub_P_lim_le {Δ : ℝ} (hΔ_pos : 0 < Δ) {θ₀ θ₁ : ℝ}
    (hθ₀ : |θ₀| ≤ 1 / 8) (hθ₁ : |θ₁| ≤ 1 / 8) :
    ‖chiTorus (Complex.I * (θ₀ : ℂ)) ^ (Δ : ℂ) *
          chiTorus (Complex.I * (θ₁ : ℂ)) ^ (Δ : ℂ) -
        Complex.exp (Complex.I * (Real.sqrt 2 : ℂ) * (Δ : ℂ) *
          ((θ₀ : ℂ) + (θ₁ : ℂ)))‖ ≤
      Δ * (θ₀ ^ 2 + θ₁ ^ 2) / 2 := by
  have hball₀ : Complex.I * (θ₀ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) := imag_mem_ball hθ₀
  have hball₁ : Complex.I * (θ₁ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) := imag_mem_ball hθ₁
  have ha : chiTorus (Complex.I * (θ₀ : ℂ)) ^ (Δ : ℂ) *
        chiTorus (Complex.I * (θ₁ : ℂ)) ^ (Δ : ℂ) =
      Complex.exp ((Δ : ℂ) * (Complex.log (chiTorus (Complex.I * (θ₀ : ℂ))) +
        Complex.log (chiTorus (Complex.I * (θ₁ : ℂ))))) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (chiTorus_mem_slitPlane hball₀)),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (chiTorus_mem_slitPlane hball₁)),
      ← Complex.exp_add]
    congr 1; ring
  have hre_a : ((Δ : ℂ) * (Complex.log (chiTorus (Complex.I * (θ₀ : ℂ))) +
      Complex.log (chiTorus (Complex.I * (θ₁ : ℂ))))).re ≤ 0 := by
    have hre0 : (Complex.log (chiTorus (Complex.I * (θ₀ : ℂ)))).re ≤ 0 := by
      have h := norm_chiTorus_cpow_le_one θ₀ zero_le_one
      rw [Complex.ofReal_one, Complex.cpow_one] at h
      rw [Complex.log_re]; exact Real.log_nonpos (norm_nonneg _) h
    have hre1 : (Complex.log (chiTorus (Complex.I * (θ₁ : ℂ)))).re ≤ 0 := by
      have h := norm_chiTorus_cpow_le_one θ₁ zero_le_one
      rw [Complex.ofReal_one, Complex.cpow_one] at h
      rw [Complex.log_re]; exact Real.log_nonpos (norm_nonneg _) h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hΔ_pos.le (add_nonpos hre0 hre1)
  have hre_b : (Complex.I * (Real.sqrt 2 : ℂ) * (Δ : ℂ) * ((θ₀ : ℂ) + (θ₁ : ℂ))).re = 0 := by
    rw [show Complex.I * (Real.sqrt 2 : ℂ) * (Δ : ℂ) * ((θ₀ : ℂ) + (θ₁ : ℂ)) =
      ((Real.sqrt 2 * Δ * (θ₀ + θ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp
  rw [ha]
  refine (norm_exp_sub_exp_le _ _).trans ?_
  rw [hre_b, max_eq_right hre_a, Real.exp_zero, mul_one]
  have hdiff_arg : (Δ : ℂ) * (Complex.log (chiTorus (Complex.I * (θ₀ : ℂ))) +
        Complex.log (chiTorus (Complex.I * (θ₁ : ℂ)))) -
      Complex.I * (Real.sqrt 2 : ℂ) * (Δ : ℂ) * ((θ₀ : ℂ) + (θ₁ : ℂ)) =
      (Δ : ℂ) * ((Complex.log (chiTorus (Complex.I * (θ₀ : ℂ))) -
          Complex.I * (Real.sqrt 2 : ℂ) * (θ₀ : ℂ)) +
        (Complex.log (chiTorus (Complex.I * (θ₁ : ℂ))) -
          Complex.I * (Real.sqrt 2 : ℂ) * (θ₁ : ℂ))) := by ring
  rw [hdiff_arg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le]
  calc Δ * ‖(Complex.log (chiTorus (Complex.I * (θ₀ : ℂ))) -
          Complex.I * (Real.sqrt 2 : ℂ) * (θ₀ : ℂ)) +
        (Complex.log (chiTorus (Complex.I * (θ₁ : ℂ))) -
          Complex.I * (Real.sqrt 2 : ℂ) * (θ₁ : ℂ))‖
      ≤ Δ * (‖Complex.log (chiTorus (Complex.I * (θ₀ : ℂ))) -
            Complex.I * (Real.sqrt 2 : ℂ) * (θ₀ : ℂ)‖ +
          ‖Complex.log (chiTorus (Complex.I * (θ₁ : ℂ))) -
            Complex.I * (Real.sqrt 2 : ℂ) * (θ₁ : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hΔ_pos.le
    _ ≤ Δ * ((1 / 2 : ℝ) * θ₀ ^ 2 + (1 / 2 : ℝ) * θ₁ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (norm_log_chiTorus_sub_le hθ₀) (norm_log_chiTorus_sub_le hθ₁)) hΔ_pos.le
    _ = Δ * (θ₀ ^ 2 + θ₁ ^ 2) / 2 := by ring

private lemma norm_K_ex_sub_K_lim_integral_le {Δ : ℝ} (G : CrossingCorrelator Δ) (hΔ : 1 ≤ Δ)
    {θ₀ θ₁ : ℝ} (hθ₀ : |θ₀| ≤ 1 / 8) (hθ₁ : |θ₁| ≤ 1 / 8) (hlin : Δ * (θ₀ ^ 2 + θ₁ ^ 2) ≤ 1) :
    ‖(∫ η : R2, Complex.exp ((Δ : ℂ) * (η 0 : ℂ) * Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
          (Δ : ℂ) * (η 1 : ℂ) * Complex.log (qTorus (Complex.I * (θ₁ : ℂ))))
          ∂(G.rescaledMeasure : Measure R2)) -
        ∫ η : R2, Complex.exp (-Complex.I * (Δ : ℂ) *
          ((η 0 : ℂ) * (θ₀ : ℂ) + (η 1 : ℂ) * (θ₁ : ℂ)))
          ∂(G.rescaledMeasure : Measure R2)‖ ≤
      (2 * Real.sqrt 2 * Real.exp 2) * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) := by
  have hΔ_pos : 0 < Δ := zero_lt_one.trans_le hΔ
  have hball₀ : Complex.I * (θ₀ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) := imag_mem_ball hθ₀
  have hball₁ : Complex.I * (θ₁ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) := imag_mem_ball hθ₁
  let K_ex : R2 → ℂ := fun η ↦ Complex.exp
    ((Δ : ℂ) * (η 0 : ℂ) * Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
      (Δ : ℂ) * (η 1 : ℂ) * Complex.log (qTorus (Complex.I * (θ₁ : ℂ))))
  let K_lim : R2 → ℂ := fun η ↦
    Complex.exp (-Complex.I * (Δ : ℂ) * ((η 0 : ℂ) * (θ₀ : ℂ) + (η 1 : ℂ) * (θ₁ : ℂ)))
  change ‖(∫ η : R2, K_ex η ∂(G.rescaledMeasure : Measure R2)) -
      ∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2)‖ ≤ _
  have hKlim_int : Integrable K_lim (G.rescaledMeasure : Measure R2) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous K_lim).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [K_lim]
    rw [show -Complex.I * (Δ : ℂ) * ((η 0 : ℂ) * (θ₀ : ℂ) + (η 1 : ℂ) * (θ₁ : ℂ)) =
      ((-Δ * (η 0 * θ₀ + η 1 * θ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hKex_int : Integrable K_ex (G.rescaledMeasure : Measure R2) := by
    have hre0 : Δ * (Complex.log (qTorus (Complex.I * (θ₀ : ℂ)))).re < Δ * sMax := by
      rw [sMax_eq_sStar]
      exact mul_lt_mul_of_pos_left
        ((re_log_qTorus_lt_sStar hball₀).1.trans (re_log_qTorus_lt_sStar hball₀).2) hΔ_pos
    have hre1 : Δ * (Complex.log (qTorus (Complex.I * (θ₁ : ℂ)))).re < Δ * sMax := by
      rw [sMax_eq_sStar]
      exact mul_lt_mul_of_pos_left
        ((re_log_qTorus_lt_sStar hball₁).1.trans (re_log_qTorus_lt_sStar hball₁).2) hΔ_pos
    let c_re : R2 := vec2 (Δ * (Complex.log (qTorus (Complex.I * (θ₀ : ℂ)))).re)
      (Δ * (Complex.log (qTorus (Complex.I * (θ₁ : ℂ)))).re)
    refine (G.integrable_exp_inner_rescaledMeasure (c := c_re)
      (by simpa [c_re] using hre0) (by simpa [c_re] using hre1)).mono'
      (by fun_prop : Continuous K_ex).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [K_ex, c_re]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    simp only [Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, r2_inner_eq, vec2_zero, vec2_one]
    exact Real.exp_le_exp.mpr (le_of_eq (by ring))
  let c_mgf : R2 := vec2 (2 * Δ * θ₀ ^ 2) (2 * Δ * θ₁ ^ 2)
  have hcm0 : 2 * Δ * θ₀ ^ 2 ∈ Set.Icc 0 (Δ * sMax / 2) := ⟨by positivity, by
    have h1 : 2 * θ₀ ^ 2 ≤ 1 / 32 := by have := abs_le.mp hθ₀; nlinarith
    have h2 : sMax = sStar := sMax_eq_sStar; nlinarith [one_lt_sStar_aux]⟩
  have hcm1 : 2 * Δ * θ₁ ^ 2 ∈ Set.Icc 0 (Δ * sMax / 2) := ⟨by positivity, by
    have h1 : 2 * θ₁ ^ 2 ≤ 1 / 32 := by have := abs_le.mp hθ₁; nlinarith
    have h2 : sMax = sStar := sMax_eq_sStar; nlinarith [one_lt_sStar_aux]⟩
  have hmgf_int : Integrable (fun η : R2 ↦ Real.exp ⟪c_mgf, η⟫_ℝ)
      (G.rescaledMeasure : Measure R2) :=
    G.integrable_exp_inner_rescaledMeasure
      (by simpa [c_mgf] using hcm0.2.trans_lt (by linarith [mul_pos hΔ_pos sMax_pos]))
      (by simpa [c_mgf] using hcm1.2.trans_lt (by linarith [mul_pos hΔ_pos sMax_pos]))
  have hmgf_le : (∫ η : R2, Real.exp ⟪c_mgf, η⟫_ℝ ∂(G.rescaledMeasure : Measure R2)) ≤
      Real.exp 4 := by
    rw [← G.mgfRescaled_def]
    refine (G.mgfRescaled_le_exp_quadratic hcm0 hcm1).trans (Real.exp_le_exp.mpr ?_)
    have hq0 : θ₀ ^ 4 ≤ (1 / 64 : ℝ) * θ₀ ^ 2 := by
      have : θ₀ ^ 2 ≤ 1 / 64 := by have := abs_le.mp hθ₀; nlinarith
      nlinarith [sq_nonneg θ₀]
    have hq1 : θ₁ ^ 4 ≤ (1 / 64 : ℝ) * θ₁ ^ 2 := by
      have : θ₁ ^ 2 ≤ 1 / 64 := by have := abs_le.mp hθ₁; nlinarith
      nlinarith [sq_nonneg θ₁]
    have hpoly : 4 * ((2 * Δ * θ₀ ^ 2) ^ 2 + (2 * Δ * θ₁ ^ 2) ^ 2) / Δ =
        16 * (Δ * (θ₀ ^ 4 + θ₁ ^ 4)) := by field_simp [hΔ_pos.ne']; ring
    have h4 : Δ * (θ₀ ^ 4 + θ₁ ^ 4) ≤ (1 / 64 : ℝ) * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hq0 hq1) hΔ_pos.le; linarith
    have h4' : Δ * (θ₀ ^ 4 + θ₁ ^ 4) ≤ 1 / 64 := h4.trans (by linarith)
    have hnonneg : 0 ≤ Δ * (θ₀ ^ 2 + θ₁ ^ 2) := mul_nonneg hΔ_pos.le (by positivity)
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := sqrt_two_lt_three_halves.le
    calc Real.sqrt 2 * (2 * Δ * θ₀ ^ 2 + 2 * Δ * θ₁ ^ 2) +
          4 * ((2 * Δ * θ₀ ^ 2) ^ 2 + (2 * Δ * θ₁ ^ 2) ^ 2) / Δ
        = 2 * Real.sqrt 2 * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) + 16 * (Δ * (θ₀ ^ 4 + θ₁ ^ 4)) := by
            rw [hpoly]; ring
      _ ≤ 2 * (3 / 2 : ℝ) * 1 + 16 * (1 / 64 : ℝ) := by gcongr
      _ ≤ 4 := by norm_num
  let f_cs : R2 → ℝ := fun η ↦ Δ * (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2)
  let g_cs : R2 → ℝ := fun η ↦ Real.exp (Δ * (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2))
  have hf_memLp : MemLp f_cs 2 (G.rescaledMeasure : Measure R2) := by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous f_cs).aestronglyMeasurable).mpr ?_
    have hdom_sq := ((integrable_fst_sq_rescaledMeasure G).const_mul (2 * (Δ * θ₀ ^ 2) ^ 2)).add
      ((integrable_snd_sq_rescaledMeasure G).const_mul (2 * (Δ * θ₁ ^ 2) ^ 2))
    refine hdom_sq.mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [f_cs]
    have hsq := sq_add_le_two_mul_sq (Δ * η 0 * θ₀ ^ 2) (Δ * η 1 * θ₁ ^ 2)
    calc (Δ * (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2)) ^ 2
        = (Δ * η 0 * θ₀ ^ 2 + Δ * η 1 * θ₁ ^ 2) ^ 2 := by ring
      _ ≤ 2 * ((Δ * η 0 * θ₀ ^ 2) ^ 2 + (Δ * η 1 * θ₁ ^ 2) ^ 2) := hsq
      _ = 2 * (Δ * θ₀ ^ 2) ^ 2 * η 0 ^ 2 + 2 * (Δ * θ₁ ^ 2) ^ 2 * η 1 ^ 2 := by ring
  have hg_memLp : MemLp g_cs 2 (G.rescaledMeasure : Measure R2) := by
    refine (memLp_two_iff_integrable_sq
      (by fun_prop : Continuous g_cs).aestronglyMeasurable).mpr ?_
    refine hmgf_int.congr (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [g_cs, c_mgf]
    rw [← Real.exp_nat_mul, r2_inner_eq, vec2_zero, vec2_one]
    congr 1; push_cast; ring
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_memLp hg_memLp
  have hf_sq_le : (∫ η : R2, f_cs η ^ 2 ∂(G.rescaledMeasure : Measure R2)) ≤
      (4 * (G.pureMoment 2 / Δ ^ 2)) * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) ^ 2 := by
    have hpt : ∀ η : R2, f_cs η ^ 2 ≤
        2 * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) ^ 2 * (η 0 ^ 2 + η 1 ^ 2) := fun η ↦ by
      dsimp only [f_cs]
      have h1 : (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2) ^ 2 ≤
          2 * (η 0 ^ 2 * θ₀ ^ 4 + η 1 ^ 2 * θ₁ ^ 4) := by
        calc (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2) ^ 2
            ≤ 2 * ((η 0 * θ₀ ^ 2) ^ 2 + (η 1 * θ₁ ^ 2) ^ 2) := sq_add_le_two_mul_sq _ _
          _ = 2 * (η 0 ^ 2 * θ₀ ^ 4 + η 1 ^ 2 * θ₁ ^ 4) := by ring
      have h2 : θ₀ ^ 4 ≤ (θ₀ ^ 2 + θ₁ ^ 2) ^ 2 := by
        rw [show θ₀ ^ 4 = (θ₀ ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) 2
      have h3 : θ₁ ^ 4 ≤ (θ₀ ^ 2 + θ₁ ^ 2) ^ 2 := by
        rw [show θ₁ ^ 4 = (θ₁ ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _)) 2
      have hbd : η 0 ^ 2 * θ₀ ^ 4 + η 1 ^ 2 * θ₁ ^ 4 ≤
          η 0 ^ 2 * (θ₀ ^ 2 + θ₁ ^ 2) ^ 2 + η 1 ^ 2 * (θ₀ ^ 2 + θ₁ ^ 2) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
      calc (Δ * (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2)) ^ 2
          = Δ ^ 2 * (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2) ^ 2 := by ring
        _ ≤ Δ ^ 2 * (2 * (η 0 ^ 2 * θ₀ ^ 4 + η 1 ^ 2 * θ₁ ^ 4)) := by gcongr
        _ ≤ Δ ^ 2 * (2 * (η 0 ^ 2 * (θ₀ ^ 2 + θ₁ ^ 2) ^ 2 +
              η 1 ^ 2 * (θ₀ ^ 2 + θ₁ ^ 2) ^ 2)) := by gcongr
        _ = 2 * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) ^ 2 * (η 0 ^ 2 + η 1 ^ 2) := by ring
    refine (integral_mono ((memLp_two_iff_integrable_sq
        (by fun_prop : Continuous f_cs).aestronglyMeasurable).mp hf_memLp)
      (((integrable_fst_sq_rescaledMeasure G).add
        (integrable_snd_sq_rescaledMeasure G)).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul]
    change 2 * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) ^ 2 *
        (∫ η : R2, η 0 ^ 2 + η 1 ^ 2 ∂(G.rescaledMeasure : Measure R2)) = _
    rw [integral_add (integrable_fst_sq_rescaledMeasure G) (integrable_snd_sq_rescaledMeasure G),
      rescaledMeasure_snd_sq_integral G, rescaledMeasure_fst_sq_integral G]
    ring
  have hmom_le : G.pureMoment 2 / Δ ^ 2 ≤ 2 := by
    have h1 := (G.pureMoment_two_bounds).2
    have h2 := (omega2Plus_sub_asymptotic_bounds hΔ_pos).2
    have h3 : omega2Plus Δ / Δ ^ 2 ≤ 1 + 3 / (4 * Δ) + 1 / (8 * Δ ^ 2) := by linarith
    have h4 : 3 / (4 * Δ) ≤ 3 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h5 : 1 / (8 * Δ ^ 2) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left one_pos.le (by norm_num) (by nlinarith)
    calc G.pureMoment 2 / Δ ^ 2 ≤ omega2Plus Δ / Δ ^ 2 :=
          div_le_div_of_nonneg_right h1 (sq_nonneg Δ)
      _ ≤ 1 + 3 / 4 + 1 / 8 := by linarith
      _ ≤ 2 := by norm_num
  have hg_sq_le : (∫ η : R2, g_cs η ^ 2 ∂(G.rescaledMeasure : Measure R2)) ≤ Real.exp 4 := by
    refine hmgf_le.trans_eq' (congrArg _ ?_)
    ext η; dsimp only [g_cs, c_mgf]
    rw [← Real.exp_nat_mul, r2_inner_eq, vec2_zero, vec2_one]; congr 1; push_cast; ring
  have hcs_root : (∫ η : R2, f_cs η * g_cs η ∂(G.rescaledMeasure : Measure R2)) ≤
      (2 * Real.sqrt 2 * Real.exp 2) * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) := by
    have hrhs_le : (∫ η : R2, f_cs η ^ 2 ∂(G.rescaledMeasure : Measure R2)) *
          (∫ η : R2, g_cs η ^ 2 ∂(G.rescaledMeasure : Measure R2)) ≤
        ((2 * Real.sqrt 2 * Real.exp 2) * (Δ * (θ₀ ^ 2 + θ₁ ^ 2))) ^ 2 := by
      have hf2 : (∫ η : R2, f_cs η ^ 2 ∂(G.rescaledMeasure : Measure R2)) ≤
          8 * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) ^ 2 :=
        hf_sq_le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      calc (∫ η : R2, f_cs η ^ 2 ∂(G.rescaledMeasure : Measure R2)) *
            (∫ η : R2, g_cs η ^ 2 ∂(G.rescaledMeasure : Measure R2))
          ≤ (8 * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) ^ 2) * Real.exp 4 :=
            mul_le_mul hf2 hg_sq_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = ((2 * Real.sqrt 2 * Real.exp 2) * (Δ * (θ₀ ^ 2 + θ₁ ^ 2))) ^ 2 := by
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hexp : Real.exp 2 ^ 2 = Real.exp 4 := by
              rw [← Real.exp_nat_mul]; norm_num
            calc (8 * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) ^ 2) * Real.exp 4
                = (2 ^ 2 * Real.sqrt 2 ^ 2) * Real.exp 2 ^ 2 * (Δ * (θ₀ ^ 2 + θ₁ ^ 2)) ^ 2 := by
                    rw [hsq2, hexp]; ring
              _ = _ := by ring
    refine le_of_sq_le_sq (hcs.trans hrhs_le) (by positivity)
  rw [← integral_sub hKex_int hKlim_int]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt_diff : ∀ᵐ η : R2 ∂(G.rescaledMeasure : Measure R2),
      ‖K_ex η - K_lim η‖ ≤ f_cs η * g_cs η := by
    have hsupp : ∀ᵐ η : R2 ∂(G.rescaledMeasure : Measure R2), 0 ≤ η 0 ∧ 0 ≤ η 1 := by
      filter_upwards [mem_ae_iff.mpr G.rescaledMeasure_support_nonneg] with η hη
      rwa [mem_nonnegQuadrant_iff] at hη
    filter_upwards [hsupp] with η ⟨hη0, hη1⟩
    dsimp only [K_ex, K_lim, f_cs, g_cs]
    refine (norm_exp_sub_exp_le _ _).trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (mul_nonneg hΔ_pos.le (by positivity)))
    · have harg : ((Δ : ℂ) * (η 0 : ℂ) * Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
            (Δ : ℂ) * (η 1 : ℂ) * Complex.log (qTorus (Complex.I * (θ₁ : ℂ)))) -
          (-Complex.I * (Δ : ℂ) * ((η 0 : ℂ) * (θ₀ : ℂ) + (η 1 : ℂ) * (θ₁ : ℂ))) =
          ((Δ * η 0 : ℝ) : ℂ) * (Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
              Complex.I * (θ₀ : ℂ)) +
            ((Δ * η 1 : ℝ) : ℂ) * (Complex.log (qTorus (Complex.I * (θ₁ : ℂ))) +
              Complex.I * (θ₁ : ℂ)) := by push_cast; ring
      rw [harg]
      calc ‖((Δ * η 0 : ℝ) : ℂ) * (Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
                Complex.I * (θ₀ : ℂ)) +
              ((Δ * η 1 : ℝ) : ℂ) * (Complex.log (qTorus (Complex.I * (θ₁ : ℂ))) +
                Complex.I * (θ₁ : ℂ))‖
          ≤ ‖((Δ * η 0 : ℝ) : ℂ)‖ * ‖Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
                Complex.I * (θ₀ : ℂ)‖ +
              ‖((Δ * η 1 : ℝ) : ℂ)‖ * ‖Complex.log (qTorus (Complex.I * (θ₁ : ℂ))) +
                Complex.I * (θ₁ : ℂ)‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (Δ * η 0) * θ₀ ^ 2 + (Δ * η 1) * θ₁ ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hΔ_pos.le hη0),
              Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hΔ_pos.le hη1)]
            exact add_le_add (mul_le_mul_of_nonneg_left (norm_log_qTorus_add_le hθ₀)
                (mul_nonneg hΔ_pos.le hη0))
              (mul_le_mul_of_nonneg_left (norm_log_qTorus_add_le hθ₁)
                (mul_nonneg hΔ_pos.le hη1))
        _ = Δ * (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2) := by ring
    · have hre_k : (-Complex.I * (Δ : ℂ) * ((η 0 : ℂ) * (θ₀ : ℂ) +
          (η 1 : ℂ) * (θ₁ : ℂ))).re = 0 := by
        rw [show -Complex.I * (Δ : ℂ) * ((η 0 : ℂ) * (θ₀ : ℂ) + (η 1 : ℂ) * (θ₁ : ℂ)) =
          ((-Δ * (η 0 * θ₀ + η 1 * θ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      rw [hre_k]
      have hre_ex : ((Δ : ℂ) * (η 0 : ℂ) * Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
            (Δ : ℂ) * (η 1 : ℂ) * Complex.log (qTorus (Complex.I * (θ₁ : ℂ)))).re ≤
          Δ * (η 0 * θ₀ ^ 2 + η 1 * θ₁ ^ 2) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have h0 := mul_le_mul_of_nonneg_left (re_log_qTorus_imag_le hθ₀)
          (mul_nonneg hΔ_pos.le hη0)
        have h1 := mul_le_mul_of_nonneg_left (re_log_qTorus_imag_le hθ₁)
          (mul_nonneg hΔ_pos.le hη1)
        linarith
      exact max_le hre_ex (by positivity)
  have hfg_int : Integrable (fun η : R2 ↦ f_cs η * g_cs η)
      (G.rescaledMeasure : Measure R2) :=
    (hf_memLp.integrable_mul hg_memLp)
  exact (integral_mono_ae (hKex_int.sub hKlim_int).norm hfg_int hpt_diff).trans hcs_root

/-- Explicit non-asymptotic crossing bound on the self-dual torus fiber: whenever $\Delta \ge 1$,
$2\pi |t_j| / \Delta \le 1/8$, and $4\pi^2 \|\boldsymbol{t}\|^2 / \Delta \le 1$,
$\|\phi_{\nu}(\boldsymbol{t}) - \phi_{(\mathcal{R}\mathcal{C})_\sharp \nu}(\boldsymbol{t})\|
\le C \|\boldsymbol{t}\|^2 / \Delta$ with the explicit universal constant
$C = 2\pi^2 (1 + 4\sqrt{2}\, e^2)$. -/
theorem CrossingCorrelator.norm_charFunRescaled_sub_reflChiral_le {Δ : ℝ}
    (G : CrossingCorrelator Δ) (hΔ : 1 ≤ Δ) {t : R2}
    (ht₀ : 2 * Real.pi * |t 0| / Δ ≤ 1 / 8)
    (ht₁ : 2 * Real.pi * |t 1| / Δ ≤ 1 / 8)
    (ht_quad : 4 * Real.pi ^ 2 * ‖t‖ ^ 2 / Δ ≤ 1) :
    ‖G.charFunRescaled t -
        charFunClassical (G.rescaledMeasure.map reflChiral) t‖ ≤
      (2 * Real.pi ^ 2 * (1 + 4 * Real.sqrt 2 * Real.exp 2)) * ‖t‖ ^ 2 / Δ := by
  have hΔ_pos : 0 < Δ := zero_lt_one.trans_le hΔ
  set θ₀ : ℝ := 2 * Real.pi * t 0 / Δ
  set θ₁ : ℝ := 2 * Real.pi * t 1 / Δ
  have hθ₀ : |θ₀| ≤ 1 / 8 := by
    dsimp [θ₀]; rwa [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hΔ_pos]
  have hθ₁ : |θ₁| ≤ 1 / 8 := by
    dsimp [θ₁]; rwa [abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hΔ_pos]
  have hball₀ : Complex.I * (θ₀ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) := imag_mem_ball hθ₀
  have hball₁ : Complex.I * (θ₁ : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 16) := imag_mem_ball hθ₁
  have hcross := G.evalRho_torus_crossing hball₀ hball₁
  have hLHS : G.charFunRescaled t =
      ∫ h : R2, Complex.exp ((Complex.I * (θ₀ : ℂ)) * (h 0 : ℂ) +
        (Complex.I * (θ₁ : ℂ)) * (h 1 : ℂ)) ∂(G.baseMeasure : Measure R2) := by
    rw [G.charFunRescaled_eq_integral_baseMeasure]
    congr 1 with h; rw [r2_inner_eq]; dsimp [θ₀, θ₁]; push_cast
    have hΔne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
    field_simp [hΔne]
  have hRHS_rescaled : (∫ h : R2, Complex.exp
        (Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) * (h 0 : ℂ) +
          Complex.log (qTorus (Complex.I * (θ₁ : ℂ))) * (h 1 : ℂ))
        ∂(G.baseMeasure : Measure R2)) =
      ∫ η : R2, Complex.exp ((Δ : ℂ) * (η 0 : ℂ) * Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
        (Δ : ℂ) * (η 1 : ℂ) * Complex.log (qTorus (Complex.I * (θ₁ : ℂ))))
        ∂(G.rescaledMeasure : Measure R2) := by
    rw [G.toMeasure_rescaledMeasure]
    have hc : Continuous (fun η : R2 ↦
        Complex.exp ((Δ : ℂ) * (η 0 : ℂ) * Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
          (Δ : ℂ) * (η 1 : ℂ) * Complex.log (qTorus (Complex.I * (θ₁ : ℂ))))) := by fun_prop
    rw [integral_map (continuous_const_smul Δ⁻¹).measurable.aemeasurable hc.aestronglyMeasurable]
    congr 1 with h
    simp only [PiLp.smul_apply, smul_eq_mul]; push_cast
    have hΔne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
    congr 1; field_simp [hΔne]
  set P_ex : ℂ := chiTorus (Complex.I * (θ₀ : ℂ)) ^ (Δ : ℂ) *
    chiTorus (Complex.I * (θ₁ : ℂ)) ^ (Δ : ℂ)
  set P_lim : ℂ :=
    Complex.exp (Complex.I * (Real.sqrt 2 : ℂ) * (Δ : ℂ) * ((θ₀ : ℂ) + (θ₁ : ℂ)))
  set K_ex : R2 → ℂ := fun η ↦ Complex.exp
    ((Δ : ℂ) * (η 0 : ℂ) * Complex.log (qTorus (Complex.I * (θ₀ : ℂ))) +
      (Δ : ℂ) * (η 1 : ℂ) * Complex.log (qTorus (Complex.I * (θ₁ : ℂ))))
  set K_lim : R2 → ℂ := fun η ↦
    Complex.exp (-Complex.I * (Δ : ℂ) * ((η 0 : ℂ) * (θ₀ : ℂ) + (η 1 : ℂ) * (θ₁ : ℂ)))
  have hchar_rc : charFunClassical (G.rescaledMeasure.map reflChiral) t =
      P_lim * ∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2) := by
    rw [charFunClassical_def, ProbabilityMeasure.toMeasure_map,
      integral_map measurable_reflChiral.aemeasurable
        (by fun_prop : Continuous _).aestronglyMeasurable,
      ← integral_const_mul]
    congr 1 with η; dsimp only [P_lim, K_lim]
    rw [← Complex.exp_add, r2_inner_eq, reflChiral_zero_coord, reflChiral_one_coord]
    congr 1; dsimp [θ₀, θ₁]; push_cast
    have hΔne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
    field_simp [hΔne]; ring
  rw [hLHS, hcross, hRHS_rescaled, hchar_rc]
  change ‖P_ex * (∫ η : R2, K_ex η ∂(G.rescaledMeasure : Measure R2)) -
      P_lim * (∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2))‖ ≤ _
  have hsum_θ : θ₀ ^ 2 + θ₁ ^ 2 = 4 * Real.pi ^ 2 * ‖t‖ ^ 2 / Δ ^ 2 := by
    have hnorm : ‖t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 := by rw [r2_norm_eq, Real.sq_sqrt (by positivity)]
    dsimp [θ₀, θ₁]; rw [hnorm]; ring
  have hlin : Δ * (θ₀ ^ 2 + θ₁ ^ 2) ≤ 1 := by
    rw [hsum_θ, show Δ * (4 * Real.pi ^ 2 * ‖t‖ ^ 2 / Δ ^ 2) =
      4 * Real.pi ^ 2 * ‖t‖ ^ 2 / Δ by field_simp [hΔ_pos.ne']]
    exact ht_quad
  have hP_norm : ‖P_ex‖ ≤ 1 := by
    dsimp only [P_ex]; rw [norm_mul]
    exact (mul_le_mul (norm_chiTorus_cpow_le_one θ₀ hΔ_pos.le)
      (norm_chiTorus_cpow_le_one θ₁ hΔ_pos.le) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hP_sub : ‖P_ex - P_lim‖ ≤ (2 * Real.pi ^ 2) * ‖t‖ ^ 2 / Δ := by
    refine (norm_P_ex_sub_P_lim_le hΔ_pos hθ₀ hθ₁).trans_eq ?_
    rw [hsum_θ]; field_simp [hΔ_pos.ne']; ring
  have hKlim_int : Integrable K_lim (G.rescaledMeasure : Measure R2) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous K_lim).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [K_lim]
    rw [show -Complex.I * (Δ : ℂ) * ((η 0 : ℂ) * (θ₀ : ℂ) + (η 1 : ℂ) * (θ₁ : ℂ)) =
      ((-Δ * (η 0 * θ₀ + η 1 * θ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hKlim_norm : ‖∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2)‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hKlim_int.norm (integrable_const (1 : ℝ))
        (Filter.Eventually.of_forall fun η ↦ ?_)).trans_eq (by simp))
    dsimp only [K_lim]
    rw [show -Complex.I * (Δ : ℂ) * ((η 0 : ℂ) * (θ₀ : ℂ) + (η 1 : ℂ) * (θ₁ : ℂ)) =
      ((-Δ * (η 0 * θ₀ + η 1 * θ₁) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hK_diff : ‖(∫ η : R2, K_ex η ∂(G.rescaledMeasure : Measure R2)) -
      ∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2)‖ ≤
      (8 * Real.sqrt 2 * Real.exp 2 * Real.pi ^ 2) * ‖t‖ ^ 2 / Δ := by
    refine (norm_K_ex_sub_K_lim_integral_le G hΔ hθ₀ hθ₁ hlin).trans_eq ?_
    rw [hsum_θ]; field_simp [hΔ_pos.ne']; ring
  calc ‖P_ex * (∫ η : R2, K_ex η ∂(G.rescaledMeasure : Measure R2)) -
          P_lim * (∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2))‖
      = ‖P_ex * ((∫ η : R2, K_ex η ∂(G.rescaledMeasure : Measure R2)) -
            ∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2)) +
          (P_ex - P_lim) * (∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2))‖ := by
        congr 1; ring
    _ ≤ ‖P_ex‖ * ‖(∫ η : R2, K_ex η ∂(G.rescaledMeasure : Measure R2)) -
            ∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2)‖ +
          ‖P_ex - P_lim‖ * ‖∫ η : R2, K_lim η ∂(G.rescaledMeasure : Measure R2)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ 1 * ((8 * Real.sqrt 2 * Real.exp 2 * Real.pi ^ 2) * ‖t‖ ^ 2 / Δ) +
          ((2 * Real.pi ^ 2) * ‖t‖ ^ 2 / Δ) * 1 := by
        gcongr
    _ = (2 * Real.pi ^ 2 * (1 + 4 * Real.sqrt 2 * Real.exp 2)) * ‖t‖ ^ 2 / Δ := by ring

/-- Asymptotic crossing rate $\phi_{\nu_n}(\tilde{\boldsymbol{t}}) -
\phi_{(\mathcal{R}\mathcal{C})_\sharp \nu_n}(\tilde{\boldsymbol{t}}) = O(1 / \Delta_n)$ along
any heavying sequence. -/
theorem HeavyingSequence.charFunRescaled_sub_reflChiral_isBigO (H : HeavyingSequence) (t : R2) :
    (fun n ↦ (H.corr n).charFunRescaled t -
        charFunClassical ((H.corr n).rescaledMeasure.map reflChiral) t) =O[atTop]
      (fun n ↦ (H.dim n)⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * Real.pi ^ 2 * (1 + 4 * Real.sqrt 2 * Real.exp 2)) * ‖t‖ ^ 2, ?_⟩
  set B : ℝ := max 1 (max (16 * Real.pi * max |t 0| |t 1|) (4 * Real.pi ^ 2 * ‖t‖ ^ 2))
  filter_upwards [H.dim_tendsto.eventually_ge_atTop B] with n hn
  have hΔ : 1 ≤ H.dim n := (le_max_left _ _).trans hn
  have hΔ_pos : 0 < H.dim n := zero_lt_one.trans_le hΔ
  have hrest : max (16 * Real.pi * max |t 0| |t 1|) (4 * Real.pi ^ 2 * ‖t‖ ^ 2) ≤ H.dim n :=
    (le_max_right _ _).trans hn
  have ht0 : 2 * Real.pi * |t 0| / H.dim n ≤ 1 / 8 := by
    rw [div_le_iff₀ hΔ_pos]
    have h1 : 16 * Real.pi * max |t 0| |t 1| ≤ H.dim n := (le_max_left _ _).trans hrest
    nlinarith [le_max_left |t 0| |t 1|, Real.pi_pos]
  have ht1 : 2 * Real.pi * |t 1| / H.dim n ≤ 1 / 8 := by
    rw [div_le_iff₀ hΔ_pos]
    have h1 : 16 * Real.pi * max |t 0| |t 1| ≤ H.dim n := (le_max_left _ _).trans hrest
    nlinarith [le_max_right |t 0| |t 1|, Real.pi_pos]
  have hq : 4 * Real.pi ^ 2 * ‖t‖ ^ 2 / H.dim n ≤ 1 := by
    rw [div_le_one hΔ_pos]; exact (le_max_right _ _).trans hrest
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hΔ_pos.le)]
  exact ((H.corr n).norm_charFunRescaled_sub_reflChiral_le hΔ ht0 ht1 hq).trans_eq (by ring)

/-- Pointwise vanishing $\lim_{n \to \infty} (\phi_{\nu_n}(\tilde{\boldsymbol{t}}) -
\phi_{(\mathcal{R}\mathcal{C})_\sharp \nu_n}(\tilde{\boldsymbol{t}})) = 0$ on the self-dual
torus fiber along any heavying sequence. -/
theorem HeavyingSequence.charFunRescaled_sub_reflChiral_tendsto_zero (H : HeavyingSequence)
    (t : R2) :
    Filter.Tendsto (fun n ↦ (H.corr n).charFunRescaled t -
        charFunClassical ((H.corr n).rescaledMeasure.map reflChiral) t)
      Filter.atTop (𝓝 0) :=
  (H.charFunRescaled_sub_reflChiral_isBigO t).trans_tendsto
    (tendsto_inv_atTop_zero.comp H.dim_tendsto)

end Papers.arxiv_2603_28853
