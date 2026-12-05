module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "The
   Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise
   perturbation", arXiv:2606.04950, https://arxiv.org/abs/2606.04950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Negative-Axis Airy Asymptotics, Bessel Derivative Formulas, and Global Half-Line Bounds

This module formalizes under standard Lean axioms the negative-axis oscillatory expansions,
quantitative remainder estimates, Bessel derivative representations of orders $\pm 2/3$, and global
$[0, \infty)$ amplitude and derivative bounds for the real Airy functions $\mathrm{Ai}(-x)$ and
$\mathrm{Bi}(-x)$ used in the Tricomi fundamental-solution analysis of `arXiv:2606.04950`.

1. **Oscillatory phase and remainder functions on $(0, \infty)$**: defines the Airy phase
   $\theta(x) = \frac{2}{3} x^{3/2} + \frac{\pi}{4}$ (`airyNegPhase`), the oscillatory remainders
   $r_A(x) = \sqrt{\pi}\, x^{1/4} \mathrm{Ai}(-x) - \sin \theta(x)$ (`airyAiNegRem`) and
   $r_B(x) = \sqrt{\pi}\, x^{1/4} \mathrm{Bi}(-x) - \cos \theta(x)$ (`airyBiNegRem`), and the tail
   supremum $\varepsilon_L = \sup_{x \ge L} (|r_A(x)| + |r_B(x)|)$ (`airyNegRemSup`), together with
   exact decomposition identities for $\mathrm{Ai}(-x)$, $\mathrm{Bi}(-x)$, and the Wronskian-type
   cross determinant $\mathrm{Bi}(-x)\mathrm{Ai}(-y) - \mathrm{Ai}(-x)\mathrm{Bi}(-y)$.
2. **Quantitative $O(x^{-3/2})$ remainder bound and $o(1)$ tail limits**: combines the order
   $\pm 1/3$ Bessel formulas (`airyAi_neg_eq_besselJ`, `airyBi_neg_eq_besselJ`) with the first-order
   Hankel cosine expansion `Real.exists_abs_besselJ_sub_hankelCosApprox_le` ($N = 1$) to prove
   $|r_A(x)| + |r_B(x)| \le C x^{-3/2}$ for all $x \ge 1$, pointwise convergence
   $r_A(x), r_B(x) \to 0$, and uniform tail decay $\varepsilon_L \to 0$ as $L \to +\infty$.
3. **Bessel $J_{\pm 2/3}$ derivative formulas and global $[0, \infty)$ bounds**: proves the exact
   real-variable Bessel representations of $\mathrm{Ai}'(-x)$ and $\mathrm{Bi}'(-x)$ on
   $(0, \infty)$ from the regularized hypergeometric derivative formulas of `TauCeti.airyAi` and
   `TauCeti.airyBi`, and combines compactness on $[0, 2]$ with the unconditional Sonin--Pólya
   estimate `Real.exists_abs_besselJ_le_rpow_neg_half_all` at orders $\pm 1/3$ and $\pm 2/3$ to
   establish $|\mathrm{Ai}(-x)| + |\mathrm{Bi}(-x)| \le C (1 + x)^{-1/4}$ and
   $|\mathrm{Ai}'(-x)| + |\mathrm{Bi}'(-x)| \le C (1 + x)^{1/4}$ for all $x \ge 0$.

## Main declarations

* `Papers.arxiv_2606_04950.airyNegPhase`, `Papers.arxiv_2606_04950.airyNegPhase_sub`:
  negative-axis oscillatory phase $\theta(x) = \frac{2}{3} x^{3/2} + \frac{\pi}{4}$ and phase
  difference identity.
* `Papers.arxiv_2606_04950.airyAiNegRem`, `Papers.arxiv_2606_04950.airyBiNegRem`,
  `Papers.arxiv_2606_04950.airyAi_neg_eq_sin_add_rem`,
  `Papers.arxiv_2606_04950.airyBi_neg_eq_cos_add_rem`: oscillatory remainders and exact
  negative-axis decompositions of $\mathrm{Ai}(-x)$ and $\mathrm{Bi}(-x)$ for $x > 0$.
* `Papers.arxiv_2606_04950.airyAi_neg_eq_besselJ`,
  `Papers.arxiv_2606_04950.airyBi_neg_eq_besselJ`,
  `Papers.arxiv_2606_04950.deriv_airyAi_neg_eq_besselJ`,
  `Papers.arxiv_2606_04950.deriv_airyBi_neg_eq_besselJ`: real Bessel $J_{\pm 1/3}$ and
  $J_{\pm 2/3}$ representations on $(0, \infty)$.
* `Papers.arxiv_2606_04950.exists_abs_airyNegRem_le`,
  `Papers.arxiv_2606_04950.tendsto_airyAiNegRem_atTop`,
  `Papers.arxiv_2606_04950.tendsto_airyBiNegRem_atTop`,
  `Papers.arxiv_2606_04950.airyNegRemSup`,
  `Papers.arxiv_2606_04950.airyNegRemSup_nonneg`,
  `Papers.arxiv_2606_04950.abs_airyNegRem_le_airyNegRemSup`,
  `Papers.arxiv_2606_04950.tendsto_sup_airyNegRem_atTop`: quantitative $O(x^{-3/2})$ remainder
  bound on $[1, \infty)$ and $o(1)$ tail limits.
* `Papers.arxiv_2606_04950.exists_abs_airyAi_add_abs_airyBi_neg_le`,
  `Papers.arxiv_2606_04950.exists_abs_deriv_airyAi_add_abs_deriv_airyBi_neg_le`,
  `Papers.arxiv_2606_04950.exists_abs_airyAi_airyBi_neg_le_const`,
  `Papers.arxiv_2606_04950.exists_abs_airyAi_add_abs_airyBi_neg_le_rpow`: global $[0, \infty)$
  and $(0, \infty)$ amplitude and derivative bounds.

## Source correspondence

* `Additive_Tricomi.tex`:
  - Section 3 (`\label{sec:covariance}`, proof of Lemma 3.1, lines 524--558 & 621--672):
    `airyNegPhase`, `airyNegPhase_def`, `airyNegPhase_sub`, `airyAiNegRem`, `airyAiNegRem_def`,
    `airyBiNegRem`, `airyBiNegRem_def`, `airyAi_neg_eq_sin_add_rem`, `airyBi_neg_eq_cos_add_rem`,
    `exists_abs_airyNegRem_le`, `tendsto_airyAiNegRem_atTop`, `tendsto_airyBiNegRem_atTop`,
    `airyNegRemSup`, `airyNegRemSup_def`, `bddAbove_airyNegRem_image_Ici`,
    `airyNegRemSup_nonneg`, `abs_airyNegRem_le_airyNegRemSup`, `airyNegRemSup_antitoneOn`,
    `tendsto_sup_airyNegRem_atTop`, `airyBi_mul_airyAi_sub_airyAi_mul_airyBi_neg`.
  - Section 4 (`\label{proof corollary2}`, proof of Corollary 1.3, equations
    `\eqref{eq:airy-global-0}` and `\eqref{eq:airy-global-1}`, lines 927--936):
    `airyAi_neg_eq_besselJ`, `airyBi_neg_eq_besselJ`, `deriv_airyAi_neg_eq_besselJ`,
    `deriv_airyBi_neg_eq_besselJ`, `exists_abs_airyAi_add_abs_airyBi_neg_le`,
    `exists_abs_deriv_airyAi_add_abs_deriv_airyBi_neg_le`,
    `exists_abs_airyAi_airyBi_neg_le_const`,
    `exists_abs_deriv_airyAi_airyBi_neg_le_on_Icc`,
    `exists_abs_airyAi_add_abs_airyBi_neg_le_rpow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real ContDiff

namespace Papers.arxiv_2606_04950

/-! ### Section 1: Oscillatory phase and remainder decompositions on `(0, ∞)` -/

/-- Negative-axis Airy oscillatory phase $\theta(x) = \frac{2}{3} x^{3/2} + \frac{\pi}{4}$. -/
def airyNegPhase (x : ℝ) : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ) + Real.pi / 4

/-- Definitional unfolding of `airyNegPhase`. -/
@[grind =]
theorem airyNegPhase_def (x : ℝ) :
    airyNegPhase x = 2 / 3 * x ^ (3 / 2 : ℝ) + Real.pi / 4 := by rfl

/-- Phase difference identity cancelling the constant $\frac{\pi}{4}$ shift:
$\theta(x) - \theta(y) = \frac{2}{3} (x^{3/2} - y^{3/2})$. -/
@[simp, grind =]
theorem airyNegPhase_sub (x y : ℝ) :
    airyNegPhase x - airyNegPhase y = 2 / 3 * (x ^ (3 / 2 : ℝ) - y ^ (3 / 2 : ℝ)) := by
  rw [airyNegPhase_def, airyNegPhase_def]
  ring

/-- Continuity of `airyNegPhase` on `ℝ`. -/
@[fun_prop]
theorem continuous_airyNegPhase : Continuous airyNegPhase := by
  unfold airyNegPhase
  refine Continuous.add (continuous_const.mul ?_) continuous_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)

/-- Normalized oscillatory remainder for $\mathrm{Ai}(-x)$:
$r_A(x) = \sqrt{\pi}\, x^{1/4} \mathrm{Ai}(-x) - \sin \theta(x)$. -/
def airyAiNegRem (x : ℝ) : ℝ :=
  Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.airyAi (-x) - Real.sin (airyNegPhase x)

/-- Definitional unfolding of `airyAiNegRem`. -/
@[grind =]
theorem airyAiNegRem_def (x : ℝ) :
    airyAiNegRem x =
      Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.airyAi (-x) - Real.sin (airyNegPhase x) := by rfl

/-- Normalized oscillatory remainder for $\mathrm{Bi}(-x)$:
$r_B(x) = \sqrt{\pi}\, x^{1/4} \mathrm{Bi}(-x) - \cos \theta(x)$. -/
def airyBiNegRem (x : ℝ) : ℝ :=
  Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.airyBi (-x) - Real.cos (airyNegPhase x)

/-- Definitional unfolding of `airyBiNegRem`. -/
@[grind =]
theorem airyBiNegRem_def (x : ℝ) :
    airyBiNegRem x =
      Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.airyBi (-x) - Real.cos (airyNegPhase x) := by rfl

/-- Continuity of `airyAiNegRem` on `ℝ`. -/
@[fun_prop]
theorem continuous_airyAiNegRem : Continuous airyAiNegRem := by
  unfold airyAiNegRem
  refine Continuous.sub ?_ (Real.continuous_sin.comp continuous_airyNegPhase)
  refine Continuous.mul ?_ (Real.continuous_airyAi.comp continuous_neg)
  exact continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))

/-- Continuity of `airyBiNegRem` on `ℝ`. -/
@[fun_prop]
theorem continuous_airyBiNegRem : Continuous airyBiNegRem := by
  unfold airyBiNegRem
  refine Continuous.sub ?_ (Real.continuous_cos.comp continuous_airyNegPhase)
  refine Continuous.mul ?_ (Real.continuous_airyBi.comp continuous_neg)
  exact continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))

private lemma pi_rpow_neg_half_mul_sqrt_pi :
    Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos,
    show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero]

private lemma rpow_neg_quarter_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) = 1 := by
  rw [← Real.rpow_add hx, show -(1 / 4 : ℝ) + 1 / 4 = 0 by norm_num, Real.rpow_zero]

/-- Exact negative-axis oscillatory decomposition of $\mathrm{Ai}(-x)$ for $x > 0$:
$\mathrm{Ai}(-x) = \pi^{-1/2} x^{-1/4} (\sin \theta(x) + r_A(x))$. -/
theorem airyAi_neg_eq_sin_add_rem {x : ℝ} (hx : 0 < x) :
    Real.airyAi (-x) =
      Real.pi ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 4 : ℝ)) *
        (Real.sin (airyNegPhase x) + airyAiNegRem x) := by
  rw [airyAiNegRem_def, add_sub_cancel]
  linear_combination
    -Real.airyAi (-x) * pi_rpow_neg_half_mul_sqrt_pi -
      Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi * Real.airyAi (-x) *
        rpow_neg_quarter_mul_rpow_quarter hx

/-- Exact negative-axis oscillatory decomposition of $\mathrm{Bi}(-x)$ for $x > 0$:
$\mathrm{Bi}(-x) = \pi^{-1/2} x^{-1/4} (\cos \theta(x) + r_B(x))$. -/
theorem airyBi_neg_eq_cos_add_rem {x : ℝ} (hx : 0 < x) :
    Real.airyBi (-x) =
      Real.pi ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 4 : ℝ)) *
        (Real.cos (airyNegPhase x) + airyBiNegRem x) := by
  rw [airyBiNegRem_def, add_sub_cancel]
  linear_combination
    -Real.airyBi (-x) * pi_rpow_neg_half_mul_sqrt_pi -
      Real.pi ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi * Real.airyBi (-x) *
        rpow_neg_quarter_mul_rpow_quarter hx

/-- Oscillatory cross-product identity for $\mathrm{Bi}(-x)\mathrm{Ai}(-y) -
\mathrm{Ai}(-x)\mathrm{Bi}(-y)$ when $x, y > 0$, separating the leading term
$-\sin(\frac{2}{3}(x^{3/2} - y^{3/2}))$ from the bilinear remainder. -/
theorem airyBi_mul_airyAi_sub_airyAi_mul_airyBi_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.airyBi (-x) * Real.airyAi (-y) - Real.airyAi (-x) * Real.airyBi (-y) =
      (Real.pi)⁻¹ * (x * y) ^ (-(1 / 4 : ℝ)) *
        (-Real.sin (2 / 3 * (x ^ (3 / 2 : ℝ) - y ^ (3 / 2 : ℝ))) +
          (Real.cos (airyNegPhase x) * airyAiNegRem y +
            airyBiNegRem x * Real.sin (airyNegPhase y) +
            airyBiNegRem x * airyAiNegRem y -
            Real.sin (airyNegPhase x) * airyBiNegRem y -
            airyAiNegRem x * Real.cos (airyNegPhase y) -
            airyAiNegRem x * airyBiNegRem y)) := by
  have hpi : Real.pi ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) = (Real.pi)⁻¹ := by
    rw [← Real.rpow_add Real.pi_pos, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
      Real.rpow_neg_one]
  have hxy : x ^ (-(1 / 4 : ℝ)) * y ^ (-(1 / 4 : ℝ)) = (x * y) ^ (-(1 / 4 : ℝ)) :=
    (Real.mul_rpow hx.le hy.le).symm
  have hsin :
      Real.cos (airyNegPhase x) * Real.sin (airyNegPhase y) -
        Real.sin (airyNegPhase x) * Real.cos (airyNegPhase y) =
      -Real.sin (2 / 3 * (x ^ (3 / 2 : ℝ) - y ^ (3 / 2 : ℝ))) := by
    rw [← airyNegPhase_sub x y, ← Real.sin_neg, neg_sub, Real.sin_sub]; ring
  rw [airyBi_neg_eq_cos_add_rem hx, airyAi_neg_eq_sin_add_rem hy,
    airyAi_neg_eq_sin_add_rem hx, airyBi_neg_eq_cos_add_rem hy, ← hpi, ← hxy, ← hsin]
  ring

/-! ### Section 2: Real Bessel representations of orders `±1/3` and `±2/3` on `(0, ∞)` -/

/-- Real Bessel $J_{\pm 1/3}$ representation of $\mathrm{Ai}(-x)$ on $(0, \infty)$:
$\mathrm{Ai}(-x) = \frac{\sqrt{x}}{3} (J_{-1/3}(\frac{2}{3} x^{3/2}) +
J_{1/3}(\frac{2}{3} x^{3/2}))$. -/
theorem airyAi_neg_eq_besselJ {x : ℝ} (hx : 0 < x) :
    Real.airyAi (-x) =
      Real.sqrt x / 3 *
        (Real.besselJ (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) +
          Real.besselJ (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) := by
  rw [Real.airyAi_neg_eq_besselJ_re hx,
    show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    ← Real.besselJ_eq_re, ← Real.besselJ_eq_re]

/-- Real Bessel $J_{\pm 1/3}$ representation of $\mathrm{Bi}(-x)$ on $(0, \infty)$:
$\mathrm{Bi}(-x) = \sqrt{x / 3}\, (J_{-1/3}(\frac{2}{3} x^{3/2}) -
J_{1/3}(\frac{2}{3} x^{3/2}))$. -/
theorem airyBi_neg_eq_besselJ {x : ℝ} (hx : 0 < x) :
    Real.airyBi (-x) =
      Real.sqrt (x / 3) *
        (Real.besselJ (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) -
          Real.besselJ (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) := by
  rw [Real.airyBi_neg_eq_besselJ_re hx,
    show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl,
    ← Real.besselJ_eq_re, ← Real.besselJ_eq_re]

private lemma bessel_arg_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (2 / 3 * x ^ (3 / 2 : ℝ) / 2) ^ 2 = x ^ 3 / 9 := by
  have hsq : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← Real.rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hx,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rw [show 2 / 3 * x ^ (3 / 2 : ℝ) / 2 = x ^ (3 / 2 : ℝ) / 3 by ring, div_pow, hsq]; norm_num

private lemma div_three_mul_arg_rpow_two_thirds {x : ℝ} (hx : 0 < x) :
    x / 3 * (2 / 3 * x ^ (3 / 2 : ℝ) / 2) ^ (2 / 3 : ℝ) = (3 : ℝ) ^ (-5 / 3 : ℝ) * x ^ 2 := by
  rw [show 2 / 3 * x ^ (3 / 2 : ℝ) / 2 = (3 : ℝ)⁻¹ * x ^ (3 / 2 : ℝ) by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num), ← Real.rpow_mul hx.le,
    show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, Real.rpow_one,
    show x / 3 * ((3 : ℝ) ^ (-(2 / 3 : ℝ)) * x) =
      ((3 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 : ℝ) ^ (-1 : ℝ)) * x ^ 2 by rw [Real.rpow_neg_one]; ring,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), show -(2 / 3 : ℝ) + -1 = -5 / 3 by norm_num]

private lemma div_three_mul_arg_rpow_neg_two_thirds {x : ℝ} (hx : 0 < x) :
    x / 3 * (2 / 3 * x ^ (3 / 2 : ℝ) / 2) ^ (-2 / 3 : ℝ) = (3 : ℝ) ^ (-1 / 3 : ℝ) := by
  rw [show 2 / 3 * x ^ (3 / 2 : ℝ) / 2 = (3 : ℝ)⁻¹ * x ^ (3 / 2 : ℝ) by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num), ← Real.rpow_mul hx.le,
    show (3 / 2 : ℝ) * (-2 / 3) = -1 by norm_num, Real.rpow_neg_one,
    show x / 3 * ((3 : ℝ) ^ (-(-2 / 3 : ℝ)) * x⁻¹) =
      ((3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (-1 : ℝ)) * (x * x⁻¹) by
        rw [Real.rpow_neg_one]; norm_num; ring,
    mul_inv_cancel₀ hx.ne', mul_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
    show (2 / 3 : ℝ) + -1 = -1 / 3 by norm_num]

private lemma div_three_mul_besselJ_two_thirds {x : ℝ} (hx : 0 < x) :
    x / 3 * Real.besselJ (2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) =
      (3 : ℝ) ^ (-5 / 3 : ℝ) * x ^ 2 *
        (Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} ((-x : ℂ) ^ 3 / 9)).re := by
  rw [Real.besselJ_eq_rpow_mul, bessel_arg_half_sq hx.le,
    show ((2 / 3 + 1 : ℝ) : ℂ) = (5 / 3 : ℂ) by norm_num,
    show (-(x ^ 3 / 9) : ℝ) = ((-x) ^ 3 / 9 : ℝ) by ring,
    show (((-x) ^ 3 / 9 : ℝ) : ℂ) = (-x : ℂ) ^ 3 / 9 by push_cast; rfl,
    ← mul_assoc, div_three_mul_arg_rpow_two_thirds hx]

private lemma div_three_mul_besselJ_neg_two_thirds {x : ℝ} (hx : 0 < x) :
    x / 3 * Real.besselJ (-2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) =
      (3 : ℝ) ^ (-1 / 3 : ℝ) *
        (Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} ((-x : ℂ) ^ 3 / 9)).re := by
  rw [Real.besselJ_eq_rpow_mul, bessel_arg_half_sq hx.le,
    show ((-2 / 3 + 1 : ℝ) : ℂ) = (1 / 3 : ℂ) by norm_num,
    show (-(x ^ 3 / 9) : ℝ) = ((-x) ^ 3 / 9 : ℝ) by ring,
    show (((-x) ^ 3 / 9 : ℝ) : ℂ) = (-x : ℂ) ^ 3 / 9 by push_cast; rfl,
    ← mul_assoc, div_three_mul_arg_rpow_neg_two_thirds hx]

private lemma three_cpow_ofReal_rat (a : ℝ) :
    (3 : ℂ) ^ (a : ℂ) = (((3 : ℝ) ^ a : ℝ) : ℂ) := by
  simpa using (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3) a).symm

/-- Real Bessel $J_{\pm 2/3}$ representation of $\mathrm{Ai}'(-x)$ on $(0, \infty)$:
$\mathrm{Ai}'(-x) = \frac{x}{3} (J_{2/3}(\frac{2}{3} x^{3/2}) -
J_{-2/3}(\frac{2}{3} x^{3/2}))$. -/
theorem deriv_airyAi_neg_eq_besselJ {x : ℝ} (hx : 0 < x) :
    deriv Real.airyAi (-x) =
      x / 3 *
        (Real.besselJ (2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) -
          Real.besselJ (-2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) := by
  have hc := congrArg Complex.re (TauCeti.deriv_airyAi_ofReal (-x)).symm
  rw [Complex.ofReal_re, Complex.ofReal_neg, TauCeti.deriv_airyAi] at hc
  rw [hc, mul_sub, div_three_mul_besselJ_two_thirds hx, div_three_mul_besselJ_neg_two_thirds hx]
  have h1 : (3 : ℂ) ^ (-5 / 3 : ℂ) * (-x : ℂ) ^ 2 =
      (((3 : ℝ) ^ (-5 / 3 : ℝ) * x ^ 2 : ℝ) : ℂ) := by
    rw [neg_sq, show (-5 / 3 : ℂ) = ((-5 / 3 : ℝ) : ℂ) by push_cast; rfl, three_cpow_ofReal_rat]
    push_cast; rfl
  have h2 : (3 : ℂ) ^ (-1 / 3 : ℂ) = (((3 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) := by
    rw [show (-1 / 3 : ℂ) = ((-1 / 3 : ℝ) : ℂ) by push_cast; rfl, three_cpow_ofReal_rat]
  rw [h1, h2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- Real Bessel $J_{\pm 2/3}$ representation of $\mathrm{Bi}'(-x)$ on $(0, \infty)$:
$\mathrm{Bi}'(-x) = \frac{x}{\sqrt{3}} (J_{2/3}(\frac{2}{3} x^{3/2}) +
J_{-2/3}(\frac{2}{3} x^{3/2}))$. -/
theorem deriv_airyBi_neg_eq_besselJ {x : ℝ} (hx : 0 < x) :
    deriv Real.airyBi (-x) =
      x / Real.sqrt 3 *
        (Real.besselJ (2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) +
          Real.besselJ (-2 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) := by
  have hc := congrArg Complex.re (TauCeti.deriv_airyBi_ofReal (-x)).symm
  rw [Complex.ofReal_re, Complex.ofReal_neg, TauCeti.deriv_airyBi] at hc
  have hsq3 : x / Real.sqrt 3 = Real.sqrt 3 * (x / 3) := by
    field_simp [(by positivity : Real.sqrt 3 ≠ 0)]; rw [Real.sq_sqrt (by norm_num)]
  have hp1 : Real.sqrt 3 * (3 : ℝ) ^ (-5 / 3 : ℝ) = (3 : ℝ) ^ (-7 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; norm_num
  have hp2 : Real.sqrt 3 * (3 : ℝ) ^ (-1 / 3 : ℝ) = (3 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; norm_num
  rw [hc, hsq3, mul_assoc (Real.sqrt 3), mul_add, div_three_mul_besselJ_two_thirds hx,
    div_three_mul_besselJ_neg_two_thirds hx]
  have h1 : (3 : ℂ) ^ (-7 / 6 : ℂ) * (-x : ℂ) ^ 2 =
      (((3 : ℝ) ^ (-7 / 6 : ℝ) * x ^ 2 : ℝ) : ℂ) := by
    rw [neg_sq, show (-7 / 6 : ℂ) = ((-7 / 6 : ℝ) : ℂ) by push_cast; rfl, three_cpow_ofReal_rat]
    push_cast; rfl
  have h2 : (3 : ℂ) ^ (1 / 6 : ℂ) = (((3 : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ) := by
    rw [show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by push_cast; rfl, three_cpow_ofReal_rat]
  rw [h1, h2, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  linear_combination
    x ^ 2 * (Complex.regularizedHGFun 0 {(5 / 3 : ℂ)} ((-x : ℂ) ^ 3 / 9)).re * hp1.symm +
      (Complex.regularizedHGFun 0 {(1 / 3 : ℂ)} ((-x : ℂ) ^ 3 / 9)).re * hp2.symm

/-! ### Section 3: Quantitative `O(x^{-3/2})` remainder bound and `o(1)` tail limits -/

private lemma rpow_le_rpow_of_nonpos {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p ≤ 0) :
    b ^ p ≤ a ^ p := by
  have hb : 0 < b := ha.trans_le hab
  rw [show p = -(-p) by ring, Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab (by linarith))

private lemma hankelEvenPoly_one_eq (ν y : ℝ) : Real.hankelEvenPoly ν 1 y = 1 := by
  simp [Real.hankelEvenPoly_def]

private lemma hankelOddPoly_one_eq (ν y : ℝ) :
    Real.hankelOddPoly ν 1 y = Real.hankelCoeff ν 1 * y⁻¹ := by
  simp [Real.hankelOddPoly_def]

private lemma hankelPhase_neg_third {x : ℝ} :
    Real.hankelPhase (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) = airyNegPhase x - Real.pi / 3 := by
  rw [Real.hankelPhase_def, airyNegPhase_def]; ring

private lemma hankelPhase_third {x : ℝ} :
    Real.hankelPhase (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) = airyNegPhase x - 2 * Real.pi / 3 := by
  rw [Real.hankelPhase_def, airyNegPhase_def]; ring

private lemma cos_sub_pi_div_three_add_cos_sub_two_pi_div_three (θ : ℝ) :
    Real.cos (θ - Real.pi / 3) + Real.cos (θ - 2 * Real.pi / 3) =
      Real.sqrt 3 * Real.sin θ := by
  rw [Real.cos_sub, Real.cos_sub, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

private lemma cos_sub_pi_div_three_sub_cos_sub_two_pi_div_three (θ : ℝ) :
    Real.cos (θ - Real.pi / 3) - Real.cos (θ - 2 * Real.pi / 3) = Real.cos θ := by
  rw [Real.cos_sub, Real.cos_sub, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

private lemma prefactor_ai_hankel {x : ℝ} (hx : 0 < x) :
    Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) *
        Real.sqrt (2 / (Real.pi * (2 / 3 * x ^ (3 / 2 : ℝ)))) =
      (Real.sqrt 3)⁻¹ := by
  have hx32 : x ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have harg : 2 / (Real.pi * (2 / 3 * x ^ (3 / 2 : ℝ))) =
      (3 * (Real.pi)⁻¹) * (x ^ (3 / 2 : ℝ))⁻¹ := by field_simp [Real.pi_ne_zero, hx32]
  have hsqrt_arg : Real.sqrt (2 / (Real.pi * (2 / 3 * x ^ (3 / 2 : ℝ)))) =
      Real.sqrt 3 * (Real.sqrt Real.pi)⁻¹ * x ^ (-(3 / 4 : ℝ)) := by
    rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_eq_rpow (x ^ (3 / 2 : ℝ)),
      ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]; congr 1; norm_num
  have hx_prod : x ^ (1 / 4 : ℝ) * Real.sqrt x * x ^ (-(3 / 4 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, ← Real.rpow_add hx,
      show (1 / 4 : ℝ) + 1 / 2 + -(3 / 4) = 0 by norm_num, Real.rpow_zero]
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [hsqrt_arg]
  calc
    Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) *
        (Real.sqrt 3 * (Real.sqrt Real.pi)⁻¹ * x ^ (-(3 / 4 : ℝ)))
      = (Real.sqrt Real.pi * (Real.sqrt Real.pi)⁻¹) *
          (x ^ (1 / 4 : ℝ) * Real.sqrt x * x ^ (-(3 / 4 : ℝ))) * (Real.sqrt 3 / 3) := by ring
    _ = Real.sqrt 3 / 3 := by rw [mul_inv_cancel₀ hsqpi, hx_prod]; ring
    _ = (Real.sqrt 3)⁻¹ := by field_simp [hsq3]; rw [Real.sq_sqrt (by norm_num)]

private lemma prefactor_bi_hankel {x : ℝ} (hx : 0 < x) :
    Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.sqrt (x / 3) *
        Real.sqrt (2 / (Real.pi * (2 / 3 * x ^ (3 / 2 : ℝ)))) = 1 := by
  have hdiv : Real.sqrt (x / 3) = Real.sqrt 3 * (Real.sqrt x / 3) := by
    rw [Real.sqrt_div hx.le]; field_simp [(by positivity : Real.sqrt 3 ≠ 0)]
    rw [Real.sq_sqrt (by norm_num)]
  rw [hdiv]
  calc
    Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt 3 * (Real.sqrt x / 3)) *
        Real.sqrt (2 / (Real.pi * (2 / 3 * x ^ (3 / 2 : ℝ))))
      = Real.sqrt 3 * (Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) *
          Real.sqrt (2 / (Real.pi * (2 / 3 * x ^ (3 / 2 : ℝ))))) := by ring
    _ = 1 := by rw [prefactor_ai_hankel hx, mul_inv_cancel₀ (by positivity)]

private lemma airyAiNegRem_eq_hankel_decomp {x : ℝ} (hx : 0 < x) :
    let y := 2 / 3 * x ^ (3 / 2 : ℝ)
    airyAiNegRem x =
      Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) *
          ((Real.besselJ (-1 / 3) y - Real.hankelCosApprox (-1 / 3) 1 y) +
            (Real.besselJ (1 / 3) y - Real.hankelCosApprox (1 / 3) 1 y)) -
        (Real.sqrt 3)⁻¹ * Real.hankelCoeff (1 / 3) 1 * y⁻¹ *
          (Real.sin (airyNegPhase x - Real.pi / 3) +
            Real.sin (airyNegPhase x - 2 * Real.pi / 3)) := by
  intro y
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hlead :
      Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) *
          (Real.hankelCosApprox (-1 / 3) 1 y + Real.hankelCosApprox (1 / 3) 1 y) =
        Real.sin (airyNegPhase x) -
          (Real.sqrt 3)⁻¹ * Real.hankelCoeff (1 / 3) 1 * y⁻¹ *
            (Real.sin (airyNegPhase x - Real.pi / 3) +
              Real.sin (airyNegPhase x - 2 * Real.pi / 3)) := by
    rw [Real.hankelCosApprox_def, Real.hankelCosApprox_def, hankelEvenPoly_one_eq,
      hankelEvenPoly_one_eq, hankelOddPoly_one_eq, hankelOddPoly_one_eq,
      show (-1 / 3 : ℝ) = -(1 / 3) by ring, Real.hankelCoeff_neg,
      show -(1 / 3 : ℝ) = -1 / 3 by ring]
    have hp_neg : Real.hankelPhase (-1 / 3) y = airyNegPhase x - Real.pi / 3 :=
      hankelPhase_neg_third
    have hp_pos : Real.hankelPhase (1 / 3) y = airyNegPhase x - 2 * Real.pi / 3 :=
      hankelPhase_third
    have hpref : Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) *
        Real.sqrt (2 / (Real.pi * y)) = (Real.sqrt 3)⁻¹ := prefactor_ai_hankel hx
    rw [hp_neg, hp_pos]
    calc
      Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) *
          (Real.sqrt (2 / (Real.pi * y)) * (Real.cos (airyNegPhase x - Real.pi / 3) * 1 -
              Real.sin (airyNegPhase x - Real.pi / 3) * (Real.hankelCoeff (1 / 3) 1 * y⁻¹)) +
            Real.sqrt (2 / (Real.pi * y)) * (Real.cos (airyNegPhase x - 2 * Real.pi / 3) * 1 -
              Real.sin (airyNegPhase x - 2 * Real.pi / 3) * (Real.hankelCoeff (1 / 3) 1 * y⁻¹)))
        = (Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) *
              Real.sqrt (2 / (Real.pi * y))) *
            ((Real.cos (airyNegPhase x - Real.pi / 3) +
                Real.cos (airyNegPhase x - 2 * Real.pi / 3)) -
              Real.hankelCoeff (1 / 3) 1 * y⁻¹ * (Real.sin (airyNegPhase x - Real.pi / 3) +
                Real.sin (airyNegPhase x - 2 * Real.pi / 3))) := by ring
      _ = (Real.sqrt 3)⁻¹ * (Real.sqrt 3 * Real.sin (airyNegPhase x) -
            Real.hankelCoeff (1 / 3) 1 * y⁻¹ * (Real.sin (airyNegPhase x - Real.pi / 3) +
              Real.sin (airyNegPhase x - 2 * Real.pi / 3))) := by
            rw [hpref, cos_sub_pi_div_three_add_cos_sub_two_pi_div_three]
      _ = Real.sin (airyNegPhase x) - (Real.sqrt 3)⁻¹ * Real.hankelCoeff (1 / 3) 1 * y⁻¹ *
            (Real.sin (airyNegPhase x - Real.pi / 3) +
              Real.sin (airyNegPhase x - 2 * Real.pi / 3)) := by
            rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hsq3, one_mul]; ring
  have hbess : Real.airyAi (-x) =
      Real.sqrt x / 3 * (Real.besselJ (-1 / 3) y + Real.besselJ (1 / 3) y) :=
    airyAi_neg_eq_besselJ hx
  rw [airyAiNegRem_def, hbess]; linear_combination hlead

private lemma airyBiNegRem_eq_hankel_decomp {x : ℝ} (hx : 0 < x) :
    let y := 2 / 3 * x ^ (3 / 2 : ℝ)
    airyBiNegRem x =
      Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.sqrt (x / 3) *
          ((Real.besselJ (-1 / 3) y - Real.hankelCosApprox (-1 / 3) 1 y) -
            (Real.besselJ (1 / 3) y - Real.hankelCosApprox (1 / 3) 1 y)) -
        Real.hankelCoeff (1 / 3) 1 * y⁻¹ *
          (Real.sin (airyNegPhase x - Real.pi / 3) -
            Real.sin (airyNegPhase x - 2 * Real.pi / 3)) := by
  intro y
  have hlead :
      Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.sqrt (x / 3) *
          (Real.hankelCosApprox (-1 / 3) 1 y - Real.hankelCosApprox (1 / 3) 1 y) =
        Real.cos (airyNegPhase x) -
          Real.hankelCoeff (1 / 3) 1 * y⁻¹ *
            (Real.sin (airyNegPhase x - Real.pi / 3) -
              Real.sin (airyNegPhase x - 2 * Real.pi / 3)) := by
    rw [Real.hankelCosApprox_def, Real.hankelCosApprox_def, hankelEvenPoly_one_eq,
      hankelEvenPoly_one_eq, hankelOddPoly_one_eq, hankelOddPoly_one_eq,
      show (-1 / 3 : ℝ) = -(1 / 3) by ring, Real.hankelCoeff_neg,
      show -(1 / 3 : ℝ) = -1 / 3 by ring]
    have hp_neg : Real.hankelPhase (-1 / 3) y = airyNegPhase x - Real.pi / 3 :=
      hankelPhase_neg_third
    have hp_pos : Real.hankelPhase (1 / 3) y = airyNegPhase x - 2 * Real.pi / 3 :=
      hankelPhase_third
    have hpref : Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.sqrt (x / 3) *
        Real.sqrt (2 / (Real.pi * y)) = 1 := prefactor_bi_hankel hx
    rw [hp_neg, hp_pos]
    calc
      Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.sqrt (x / 3) *
          (Real.sqrt (2 / (Real.pi * y)) * (Real.cos (airyNegPhase x - Real.pi / 3) * 1 -
              Real.sin (airyNegPhase x - Real.pi / 3) * (Real.hankelCoeff (1 / 3) 1 * y⁻¹)) -
            Real.sqrt (2 / (Real.pi * y)) * (Real.cos (airyNegPhase x - 2 * Real.pi / 3) * 1 -
              Real.sin (airyNegPhase x - 2 * Real.pi / 3) * (Real.hankelCoeff (1 / 3) 1 * y⁻¹)))
        = (Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.sqrt (x / 3) *
              Real.sqrt (2 / (Real.pi * y))) *
            ((Real.cos (airyNegPhase x - Real.pi / 3) -
                Real.cos (airyNegPhase x - 2 * Real.pi / 3)) -
              Real.hankelCoeff (1 / 3) 1 * y⁻¹ * (Real.sin (airyNegPhase x - Real.pi / 3) -
                Real.sin (airyNegPhase x - 2 * Real.pi / 3))) := by ring
      _ = Real.cos (airyNegPhase x) - Real.hankelCoeff (1 / 3) 1 * y⁻¹ *
            (Real.sin (airyNegPhase x - Real.pi / 3) -
              Real.sin (airyNegPhase x - 2 * Real.pi / 3)) := by
            rw [hpref, cos_sub_pi_div_three_sub_cos_sub_two_pi_div_three, one_mul]
  have hbess : Real.airyBi (-x) =
      Real.sqrt (x / 3) * (Real.besselJ (-1 / 3) y - Real.besselJ (1 / 3) y) :=
    airyBi_neg_eq_besselJ hx
  rw [airyBiNegRem_def, hbess]; linear_combination hlead

private lemma two_div_three_mul_rpow_ge_one {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ 2 / 3 * x ^ (3 / 2 : ℝ) := by
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  have hcube : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
        show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
  linarith

/-- Quantitative large-argument remainder estimate on $[1, \infty)$: there exists $C > 0$ such
that $|r_A(x)| + |r_B(x)| \le C x^{-3/2}$ for every $x \ge 1$. -/
theorem exists_abs_airyNegRem_le :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |airyAiNegRem x| + |airyBiNegRem x| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le
    (ν := -1 / 3) (by norm_num) 1
  obtain ⟨C₂, hC₂, hbd₂⟩ := Real.exists_abs_besselJ_sub_hankelCosApprox_le
    (ν := 1 / 3) (by norm_num) 1
  let f : ℝ → ℝ := fun x ↦ (|airyAiNegRem x| + |airyBiNegRem x|) * x ^ (3 / 2 : ℝ)
  have hf_cont : ContinuousOn f (Icc 1 2) := by
    refine ((continuous_airyAiNegRem.abs.add continuous_airyBiNegRem.abs).mul ?_).continuousOn
    exact continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hf_cont
  let C_tail : ℝ := Real.sqrt Real.pi * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) +
    4 * |Real.hankelCoeff (1 / 3) 1| * (3 / 2) + 1
  let C : ℝ := max (max (f xm) 1) C_tail
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_max_of_lt_right zero_lt_one) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  by_cases hx2 : x ≤ 2
  · have hfx : f x ≤ C := (hxm ⟨hx1, hx2⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    calc |airyAiNegRem x| + |airyBiNegRem x|
        = f x * x ^ (-(3 / 2 : ℝ)) := by
            dsimp only [f]; rw [mul_assoc, ← Real.rpow_add hx0,
              show (3 / 2 : ℝ) + -(3 / 2) = 0 by norm_num, Real.rpow_zero, mul_one]
      _ ≤ C * x ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hfx (Real.rpow_nonneg hx0.le _)
  · push Not at hx2
    set y : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
    have hy1 : 1 ≤ y := two_div_three_mul_rpow_ge_one hx2.le
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
    have hexp_1 : -(2 * ((1 : ℕ) : ℝ) + 1 / 2) = -(5 / 2 : ℝ) := by norm_num
    have hE₁ : |Real.besselJ (-1 / 3) y - Real.hankelCosApprox (-1 / 3) 1 y| ≤
        C₁ * y ^ (-(5 / 2 : ℝ)) := by have h := hbd₁ y hy1; rwa [hexp_1] at h
    have hE₂ : |Real.besselJ (1 / 3) y - Real.hankelCosApprox (1 / 3) 1 y| ≤
        C₂ * y ^ (-(5 / 2 : ℝ)) := by have h := hbd₂ y hy1; rwa [hexp_1] at h
    have hy_inv : y⁻¹ = (3 / 2) * x ^ (-(3 / 2 : ℝ)) := by
      dsimp only [y]; rw [mul_inv, Real.rpow_neg hx0.le]; ring
    have hy_52 : y ^ (-(5 / 2 : ℝ)) = (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * x ^ (-(15 / 4 : ℝ)) := by
      dsimp only [y]; rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le,
        show (3 / 2 : ℝ) * -(5 / 2) = -(15 / 4) by norm_num]
    have hx_pow_le : x ^ (3 / 4 : ℝ) * x ^ (-(15 / 4 : ℝ)) ≤ x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hx0, show (3 / 4 : ℝ) + -(15 / 4) = -3 by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hampA : Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (Real.sqrt x / 3) =
        Real.sqrt Real.pi / 3 * x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow x, show Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * (x ^ (1 / 2 : ℝ) / 3) =
        Real.sqrt Real.pi / 3 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) by ring, ← Real.rpow_add hx0]
      congr 2; norm_num
    have hampB : Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) * Real.sqrt (x / 3) =
        Real.sqrt Real.pi / Real.sqrt 3 * x ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_div hx0.le, Real.sqrt_eq_rpow x, show Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) *
        (x ^ (1 / 2 : ℝ) / Real.sqrt 3) = Real.sqrt Real.pi / Real.sqrt 3 *
          (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) by ring, ← Real.rpow_add hx0]
      congr 2; norm_num
    have hcoeff_sum : (1 : ℝ) / 3 + 1 / Real.sqrt 3 ≤ 1 := by
      have hsq3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hinv : 1 / Real.sqrt 3 ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hs1 : |Real.sin (airyNegPhase x - Real.pi / 3)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin (airyNegPhase x - 2 * Real.pi / 3)| ≤ 1 := Real.abs_sin_le_one _
    have hsin_sum :
        |Real.sin (airyNegPhase x - Real.pi / 3) +
            Real.sin (airyNegPhase x - 2 * Real.pi / 3)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith)
    have hsin_diff :
        |Real.sin (airyNegPhase x - Real.pi / 3) -
            Real.sin (airyNegPhase x - 2 * Real.pi / 3)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    have hinv_sq3_le : (Real.sqrt 3)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    have hA : |airyAiNegRem x| ≤
        Real.sqrt Real.pi / 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) * x ^ (-(3 / 2 : ℝ)) +
          2 * |Real.hankelCoeff (1 / 3) 1| * (3 / 2) * x ^ (-(3 / 2 : ℝ)) := by
      rw [airyAiNegRem_eq_hankel_decomp hx0]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) *
          (Real.sqrt x / 3)), hampA]
        calc Real.sqrt Real.pi / 3 * x ^ (3 / 4 : ℝ) *
              |(Real.besselJ (-1 / 3) y - Real.hankelCosApprox (-1 / 3) 1 y) +
                (Real.besselJ (1 / 3) y - Real.hankelCosApprox (1 / 3) 1 y)|
            ≤ Real.sqrt Real.pi / 3 * x ^ (3 / 4 : ℝ) * ((C₁ + C₂) * y ^ (-(5 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [hE₁, hE₂]))
                (by positivity)
          _ = Real.sqrt Real.pi / 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) *
                (x ^ (3 / 4 : ℝ) * x ^ (-(15 / 4 : ℝ))) := by rw [hy_52]; ring
          _ ≤ Real.sqrt Real.pi / 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) *
                x ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hx_pow_le (by positivity)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt 3)⁻¹),
          abs_of_pos (inv_pos.mpr hy0), hy_inv]
        have hprod : (Real.sqrt 3)⁻¹ * |Real.hankelCoeff (1 / 3) 1| *
            (3 / 2 * x ^ (-(3 / 2 : ℝ))) * |Real.sin (airyNegPhase x - Real.pi / 3) +
              Real.sin (airyNegPhase x - 2 * Real.pi / 3)| ≤
            1 * |Real.hankelCoeff (1 / 3) 1| * (3 / 2 * x ^ (-(3 / 2 : ℝ))) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_sq3_le (abs_nonneg _)) (by positivity))
            hsin_sum (abs_nonneg _) (by positivity)
        linarith
    have hB : |airyBiNegRem x| ≤
        Real.sqrt Real.pi / Real.sqrt 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) *
            x ^ (-(3 / 2 : ℝ)) +
          2 * |Real.hankelCoeff (1 / 3) 1| * (3 / 2) * x ^ (-(3 / 2 : ℝ)) := by
      rw [airyBiNegRem_eq_hankel_decomp hx0]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt Real.pi * x ^ (1 / 4 : ℝ) *
          Real.sqrt (x / 3)), hampB]
        calc Real.sqrt Real.pi / Real.sqrt 3 * x ^ (3 / 4 : ℝ) *
              |(Real.besselJ (-1 / 3) y - Real.hankelCosApprox (-1 / 3) 1 y) -
                (Real.besselJ (1 / 3) y - Real.hankelCosApprox (1 / 3) 1 y)|
            ≤ Real.sqrt Real.pi / Real.sqrt 3 * x ^ (3 / 4 : ℝ) *
                ((C₁ + C₂) * y ^ (-(5 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hE₁, hE₂]))
                (by positivity)
          _ = Real.sqrt Real.pi / Real.sqrt 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) *
                (x ^ (3 / 4 : ℝ) * x ^ (-(15 / 4 : ℝ))) := by rw [hy_52]; ring
          _ ≤ Real.sqrt Real.pi / Real.sqrt 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) *
                x ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hx_pow_le (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hy0), hy_inv]
        have hprod := mul_le_mul_of_nonneg_left hsin_diff
          (by positivity : 0 ≤ |Real.hankelCoeff (1 / 3) 1| * (3 / 2 * x ^ (-(3 / 2 : ℝ))))
        linarith
    have hsum_coeff :
        Real.sqrt Real.pi / 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) +
          Real.sqrt Real.pi / Real.sqrt 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) ≤
          Real.sqrt Real.pi * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) := by
      rw [show Real.sqrt Real.pi / 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) +
          Real.sqrt Real.pi / Real.sqrt 3 * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂) =
        (1 / 3 + 1 / Real.sqrt 3) *
          (Real.sqrt Real.pi * (2 / 3 : ℝ) ^ (-(5 / 2 : ℝ)) * (C₁ + C₂)) by ring]
      exact mul_le_of_le_one_left (by positivity) hcoeff_sum
    have htail_le : |airyAiNegRem x| + |airyBiNegRem x| ≤ C_tail * x ^ (-(3 / 2 : ℝ)) := by
      have hnonneg : 0 ≤ x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
      have hmul := mul_le_mul_of_nonneg_right hsum_coeff hnonneg
      dsimp only [C_tail]; linarith [hA, hB, hmul, hnonneg]
    exact htail_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hx0.le _))

/-- Pointwise vanishing of `airyAiNegRem x` as $x \to +\infty$: $r_A(x) \to 0$. -/
theorem tendsto_airyAiNegRem_atTop : Tendsto airyAiNegRem atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_airyNegRem_le
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * x ^ (-(3 / 2 : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd x hx)
  · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul C

/-- Pointwise vanishing of `airyBiNegRem x` as $x \to +\infty$: $r_B(x) \to 0$. -/
theorem tendsto_airyBiNegRem_atTop : Tendsto airyBiNegRem atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_airyNegRem_le
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * x ^ (-(3 / 2 : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd x hx)
  · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul C

/-- Tail supremum $\varepsilon_L = \sup_{x \ge L} (|r_A(x)| + |r_B(x)|)$ controlling the uniform
Airy asymptotic error on $[L, \infty)$. -/
def airyNegRemSup (L : ℝ) : ℝ :=
  sSup ((fun x ↦ |airyAiNegRem x| + |airyBiNegRem x|) '' Ici L)

/-- Definitional unfolding of `airyNegRemSup`. -/
@[grind =]
theorem airyNegRemSup_def (L : ℝ) :
    airyNegRemSup L = sSup ((fun x ↦ |airyAiNegRem x| + |airyBiNegRem x|) '' Ici L) := by rfl

/-- For every $L \ge 1$, the tail image $\{|r_A(x)| + |r_B(x)| \mid x \ge L\}$ is bounded above. -/
theorem bddAbove_airyNegRem_image_Ici {L : ℝ} (hL : 1 ≤ L) :
    BddAbove ((fun x ↦ |airyAiNegRem x| + |airyBiNegRem x|) '' Ici L) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_airyNegRem_le
  refine ⟨C * L ^ (-(3 / 2 : ℝ)), ?_⟩
  rintro _ ⟨x, hxL, rfl⟩
  exact (hbd x (hL.trans hxL)).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hL) hxL (by norm_num)) hC.le)

/-- Nonnegativity of the tail supremum `airyNegRemSup L` for all $L \in \mathbb{R}$. -/
theorem airyNegRemSup_nonneg (L : ℝ) : 0 ≤ airyNegRemSup L := by
  rw [airyNegRemSup_def]; exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; positivity)

/-- Pointwise dominance $|r_A(x)| + |r_B(x)| \le \varepsilon_L$ for $1 \le L \le x$. -/
theorem abs_airyNegRem_le_airyNegRemSup {L x : ℝ} (hL : 1 ≤ L) (hx : L ≤ x) :
    |airyAiNegRem x| + |airyBiNegRem x| ≤ airyNegRemSup L :=
  le_csSup (bddAbove_airyNegRem_image_Ici hL) ⟨x, hx, rfl⟩

/-- Monotonicity: `airyNegRemSup` is antitone on $[1, \infty)$. -/
theorem airyNegRemSup_antitoneOn : AntitoneOn airyNegRemSup (Ici 1) := by
  intro L₁ hL₁ L₂ _ hle
  rw [airyNegRemSup_def, airyNegRemSup_def]
  exact csSup_le_csSup (bddAbove_airyNegRem_image_Ici hL₁)
    ⟨_, ⟨L₂, le_rfl, rfl⟩⟩ (image_mono (Ici_subset_Ici.mpr hle))

/-- Uniform tail decay $\varepsilon_L \to 0$ as $L \to +\infty$. -/
theorem tendsto_sup_airyNegRem_atTop : Tendsto airyNegRemSup atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_airyNegRem_le
  refine squeeze_zero_norm' (a := fun L : ℝ ↦ C * L ^ (-(3 / 2 : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    rw [Real.norm_of_nonneg (airyNegRemSup_nonneg L), airyNegRemSup_def]
    refine csSup_le ⟨_, ⟨L, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨x, hxL, rfl⟩
    exact (hbd x (hL.trans hxL)).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hL) hxL (by norm_num)) hC.le)
  · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul C

/-! ### Section 4: Global bounds on `[0, ∞)` for `Ai(-x)`, `Bi(-x)`, `Ai'(-x)`, and `Bi'(-x)` -/

/-- Global amplitude bound on $[0, \infty)$: there exists $C > 0$ such that
$|\mathrm{Ai}(-x)| + |\mathrm{Bi}(-x)| \le C (1 + x)^{-1/4}$ for every $x \ge 0$. -/
theorem exists_abs_airyAi_add_abs_airyBi_neg_le :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      |Real.airyAi (-x)| + |Real.airyBi (-x)| ≤ C * (1 + x) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (-1 / 3)
  obtain ⟨C₂, hC₂, hbd₂⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (1 / 3)
  let g : ℝ → ℝ := fun x ↦ (|Real.airyAi (-x)| + |Real.airyBi (-x)|) * (1 + x) ^ (1 / 4 : ℝ)
  have hg_cont : ContinuousOn g (Icc 0 2) := by
    refine (((Real.continuous_airyAi.comp continuous_neg).abs.add
      (Real.continuous_airyBi.comp continuous_neg).abs).mul ?_).continuousOn
    exact (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hg_cont
  let C_tail : ℝ := 2 * (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) * (C₁ + C₂)
  let C : ℝ := max (max (g xm) 1) C_tail
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_max_of_lt_right zero_lt_one) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx0 ↦ ?_⟩
  have h1x_pos : 0 < 1 + x := by linarith
  by_cases hx2 : x ≤ 2
  · have hgx : g x ≤ C := (hxm ⟨hx0, hx2⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    calc |Real.airyAi (-x)| + |Real.airyBi (-x)|
        = g x * (1 + x) ^ (-(1 / 4 : ℝ)) := by
            dsimp only [g]; rw [mul_assoc, ← Real.rpow_add h1x_pos,
              show (1 / 4 : ℝ) + -(1 / 4) = 0 by norm_num, Real.rpow_zero, mul_one]
      _ ≤ C * (1 + x) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hgx (Real.rpow_nonneg h1x_pos.le _)
  · push Not at hx2
    have hx_pos : 0 < x := by linarith
    set y : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
    have hy1 : 1 ≤ y := two_div_three_mul_rpow_ge_one hx2.le
    have hy_pow : y ^ (-(1 / 2 : ℝ)) = (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 4 : ℝ)) := by
      dsimp only [y]; rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx_pos.le,
        show (3 / 2 : ℝ) * -(1 / 2) = -(3 / 4) by norm_num]
    have hprefA : Real.sqrt x / 3 ≤ Real.sqrt x := by linarith [Real.sqrt_nonneg x]
    have hprefB : Real.sqrt (x / 3) ≤ Real.sqrt x := by
      rw [Real.sqrt_div hx_pos.le]
      exact div_le_self (Real.sqrt_nonneg x)
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    have hx_prod : Real.sqrt x * x ^ (-(3 / 4 : ℝ)) = x ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos,
        show (1 / 2 : ℝ) + -(3 / 4) = -(1 / 4) by norm_num]
    have h1x_le : x ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ)) := by
      have hr : (2 * x) ^ (-(1 / 4 : ℝ)) ≤ (1 + x) ^ (-(1 / 4 : ℝ)) :=
        rpow_le_rpow_of_nonpos h1x_pos (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at hr
      calc x ^ (-(1 / 4 : ℝ))
          = (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ))) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                show (1 / 4 : ℝ) + -(1 / 4) = 0 by norm_num, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
    have hsumJ : |Real.besselJ (-1 / 3) y| + |Real.besselJ (1 / 3) y| ≤
        (C₁ + C₂) * y ^ (-(1 / 2 : ℝ)) := by linarith [hbd₁ y hy1, hbd₂ y hy1]
    have hA : |Real.airyAi (-x)| ≤ Real.sqrt x * ((C₁ + C₂) * y ^ (-(1 / 2 : ℝ))) := by
      rw [airyAi_neg_eq_besselJ hx_pos, abs_mul,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg x) (by norm_num))]
      exact mul_le_mul hprefA ((abs_add_le _ _).trans hsumJ) (abs_nonneg _) (Real.sqrt_nonneg x)
    have hB : |Real.airyBi (-x)| ≤ Real.sqrt x * ((C₁ + C₂) * y ^ (-(1 / 2 : ℝ))) := by
      rw [airyBi_neg_eq_besselJ hx_pos, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul hprefB ((abs_sub _ _).trans hsumJ) (abs_nonneg _) (Real.sqrt_nonneg x)
    have htail : |Real.airyAi (-x)| + |Real.airyBi (-x)| ≤ C_tail * (1 + x) ^ (-(1 / 4 : ℝ)) := by
      calc |Real.airyAi (-x)| + |Real.airyBi (-x)|
          ≤ 2 * (Real.sqrt x * ((C₁ + C₂) * y ^ (-(1 / 2 : ℝ)))) := by linarith [hA, hB]
        _ = 2 * (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * (C₁ + C₂) * (Real.sqrt x * x ^ (-(3 / 4 : ℝ))) := by
              rw [hy_pow]; ring
        _ = 2 * (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * (C₁ + C₂) * x ^ (-(1 / 4 : ℝ)) := by rw [hx_prod]
        _ ≤ 2 * (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * (C₁ + C₂) *
              ((2 : ℝ) ^ (1 / 4 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1x_le (by positivity)
        _ = C_tail * (1 + x) ^ (-(1 / 4 : ℝ)) := by dsimp only [C_tail]; ring
    exact htail.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg h1x_pos.le _))

/-- Global derivative bound on $[0, \infty)$: there exists $C > 0$ such that
$|\mathrm{Ai}'(-x)| + |\mathrm{Bi}'(-x)| \le C (1 + x)^{1/4}$ for every $x \ge 0$. -/
theorem exists_abs_deriv_airyAi_add_abs_deriv_airyBi_neg_le :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      |deriv Real.airyAi (-x)| + |deriv Real.airyBi (-x)| ≤ C * (1 + x) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (2 / 3)
  obtain ⟨C₂, hC₂, hbd₂⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all (-2 / 3)
  have hcont_dAi : Continuous (deriv Real.airyAi) :=
    (contDiff_infty_iff_deriv.mp Real.contDiff_airyAi).2.continuous
  have hcont_dBi : Continuous (deriv Real.airyBi) :=
    (contDiff_infty_iff_deriv.mp Real.contDiff_airyBi).2.continuous
  let g : ℝ → ℝ := fun x ↦
    (|deriv Real.airyAi (-x)| + |deriv Real.airyBi (-x)|) * (1 + x) ^ (-(1 / 4 : ℝ))
  have hg_cont : ContinuousOn g (Icc 0 2) := by
    refine (((hcont_dAi.comp continuous_neg).abs.add
      (hcont_dBi.comp continuous_neg).abs).continuousOn).mul ?_
    exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [hx.1])
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hg_cont
  let C_tail : ℝ := 2 * (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * (C₁ + C₂)
  let C : ℝ := max (max (g xm) 1) C_tail
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_max_of_lt_right zero_lt_one) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx0 ↦ ?_⟩
  have h1x_pos : 0 < 1 + x := by linarith
  by_cases hx2 : x ≤ 2
  · have hgx : g x ≤ C := (hxm ⟨hx0, hx2⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    calc |deriv Real.airyAi (-x)| + |deriv Real.airyBi (-x)|
        = g x * (1 + x) ^ (1 / 4 : ℝ) := by
            dsimp only [g]; rw [mul_assoc, ← Real.rpow_add h1x_pos,
              show -(1 / 4 : ℝ) + 1 / 4 = 0 by norm_num, Real.rpow_zero, mul_one]
      _ ≤ C * (1 + x) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hgx (Real.rpow_nonneg h1x_pos.le _)
  · push Not at hx2
    have hx_pos : 0 < x := by linarith
    set y : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
    have hy1 : 1 ≤ y := two_div_three_mul_rpow_ge_one hx2.le
    have hy_pow : y ^ (-(1 / 2 : ℝ)) = (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 4 : ℝ)) := by
      dsimp only [y]; rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx_pos.le,
        show (3 / 2 : ℝ) * -(1 / 2) = -(3 / 4) by norm_num]
    have hprefA : x / 3 ≤ x := by linarith
    have hprefB : x / Real.sqrt 3 ≤ x :=
      div_le_self hx_pos.le (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    have hx_prod : x * x ^ (-(3 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
      calc x * x ^ (-(3 / 4 : ℝ))
          = x ^ (1 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; congr 1; norm_num
    have hx_le_1x : x ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hx_pos.le (by linarith) (by norm_num)
    have hsumJ : |Real.besselJ (2 / 3) y| + |Real.besselJ (-2 / 3) y| ≤
        (C₁ + C₂) * y ^ (-(1 / 2 : ℝ)) := by linarith [hbd₁ y hy1, hbd₂ y hy1]
    have hA : |deriv Real.airyAi (-x)| ≤ x * ((C₁ + C₂) * y ^ (-(1 / 2 : ℝ))) := by
      rw [deriv_airyAi_neg_eq_besselJ hx_pos, abs_mul, abs_of_pos (by positivity : 0 < x / 3)]
      exact mul_le_mul hprefA ((abs_sub _ _).trans hsumJ) (abs_nonneg _) hx_pos.le
    have hB : |deriv Real.airyBi (-x)| ≤ x * ((C₁ + C₂) * y ^ (-(1 / 2 : ℝ))) := by
      rw [deriv_airyBi_neg_eq_besselJ hx_pos, abs_mul,
        abs_of_pos (by positivity : 0 < x / Real.sqrt 3)]
      exact mul_le_mul hprefB ((abs_add_le _ _).trans hsumJ) (abs_nonneg _) hx_pos.le
    have htail : |deriv Real.airyAi (-x)| + |deriv Real.airyBi (-x)| ≤
        C_tail * (1 + x) ^ (1 / 4 : ℝ) := by
      calc |deriv Real.airyAi (-x)| + |deriv Real.airyBi (-x)|
          ≤ 2 * (x * ((C₁ + C₂) * y ^ (-(1 / 2 : ℝ)))) := by linarith [hA, hB]
        _ = 2 * (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * (C₁ + C₂) * (x * x ^ (-(3 / 4 : ℝ))) := by
              rw [hy_pow]; ring
        _ = C_tail * x ^ (1 / 4 : ℝ) := by rw [hx_prod]
        _ ≤ C_tail * (1 + x) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hx_le_1x (by positivity)
    exact htail.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg h1x_pos.le _))

/-- Uniform boundedness of $\mathrm{Ai}(-x)$ and $\mathrm{Bi}(-x)$ on $[0, \infty)$. -/
theorem exists_abs_airyAi_airyBi_neg_le_const :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → |Real.airyAi (-x)| ≤ C ∧ |Real.airyBi (-x)| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_airyAi_add_abs_airyBi_neg_le
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h1x : (1 + x) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hsum : |Real.airyAi (-x)| + |Real.airyBi (-x)| ≤ C :=
    (hbd x hx).trans (by simpa using mul_le_mul_of_nonneg_left h1x hC.le)
  exact ⟨by linarith [abs_nonneg (Real.airyBi (-x))], by linarith [abs_nonneg (Real.airyAi (-x))]⟩

/-- Uniform bound on $\mathrm{Ai}'(-x)$ and $\mathrm{Bi}'(-x)$ on any compact interval $[0, L]$
($L \ge 0$). -/
theorem exists_abs_deriv_airyAi_airyBi_neg_le_on_Icc (L : ℝ) :
    ∃ C > 0, ∀ x ∈ Icc 0 L, |deriv Real.airyAi (-x)| + |deriv Real.airyBi (-x)| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_deriv_airyAi_add_abs_deriv_airyBi_neg_le
  let M : ℝ := C * (1 + max L 0) ^ (1 / 4 : ℝ)
  have hM : 0 < M := mul_pos hC (Real.rpow_pos_of_pos (by linarith [le_max_right L 0]) _)
  refine ⟨M, hM, fun x hx ↦ (hbd x hx.1).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  exact Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2, le_max_left L 0]) (by norm_num)

/-- Homogeneous $O(x^{-1/4})$ bound for $|\mathrm{Ai}(-x)| + |\mathrm{Bi}(-x)|$ on $(0, \infty)$. -/
theorem exists_abs_airyAi_add_abs_airyBi_neg_le_rpow :
    ∃ C > 0, ∀ x : ℝ, 0 < x →
      |Real.airyAi (-x)| + |Real.airyBi (-x)| ≤ C * x ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_airyAi_add_abs_airyBi_neg_le
  refine ⟨C, hC, fun x hx ↦ (hbd x hx.le).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx (by linarith) (by norm_num)) hC.le

end Papers.arxiv_2606_04950

end
