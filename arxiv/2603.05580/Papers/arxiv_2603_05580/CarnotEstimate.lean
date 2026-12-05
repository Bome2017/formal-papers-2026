module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Irene Sabadini, and
Daniele C. Struppa, "On the approximation of Weierstrass function via superoscillations",
arXiv:2603.05580 (v1), https://arxiv.org/abs/2603.05580.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2603_05580.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Carnot and Global Approximation Error Estimates

Formalization of the elementary power-growth estimates, the explicit Carnot-type error
estimate for the prototypical superoscillating sequence $F_n(x; \alpha)$, and the global
sup-norm error estimate for the superoscillating approximation $\mathcal{W}_{N,n}(x)$ of
the truncated complex Weierstrass function $W_N(x)$ on compact symmetric intervals $[-M, M]$.

## Main declarations

- `erratum_rpow_one_add_sub_one_gt`, `exists_rpow_one_add_sub_one_gt`,
  `not_forall_abs_one_add_rpow_sub_one_le`:
  counterexample and negated universal statement showing that $\lvert (1+y)^\gamma - 1 \rvert
  \le \gamma \lvert y \rvert e^{\gamma \lvert y \rvert}$ fails when $0 < \gamma < 1$ and $y$
  approaches $-1$.
- `abs_one_add_rpow_sub_one_le_of_nonneg`, `abs_one_add_rpow_sub_one_le`,
  `abs_one_add_sqrt_sub_one_le`:
  repaired power estimate for $\gamma \ge 1$ and $y \ge -1$, together with the $\gamma \ge 0$,
  $y \ge 0$ case and the $\gamma = 1/2$ case for $y \ge -1/2$ needed when $n = 1$.
- `one_sub_cos_le_sq_div_two`, `tan_sq_le_two_mul_sq`, `norm_mul_exp_I_sub_exp_I_sq`:
  trigonometric bounds and the Carnot law-of-cosines identity in $\mathbb{C}$.
- `norm_superoscillatingSeq_sub_exp_le`, `norm_superoscillatingSeq_sub_exp_le_int`,
  `norm_superoscillatingSeq_zpow_sub_exp_le`,
  `tendstoUniformlyOn_superoscillatingSeq`, `tendsto_superoscillatingSeq`:
  explicit $O(1/n)$ Carnot error estimate for $F_n(x; \alpha) - e^{i\alpha x}$ for
  $n \ge 4M/\pi$, its integer-index and literal `zpow` forms, and uniform convergence on
  $[-M, M]$.
- `norm_truncatedWeierstrass_sub_superWeierstrassApprox_le`,
  `bddAbove_norm_truncatedWeierstrass_sub_superWeierstrassApprox`,
  `sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le`,
  `sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le_weierstrass`,
  `sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le_weierstrass_maxConst`,
  `tendstoUniformlyOn_superWeierstrassApprox`, `tendsto_superWeierstrassApprox`,
  `witness_carnot_and_global_error`:
  pointwise and sup-norm global error bounds for $W_N - \mathcal{W}_{N,n}$ in terms of
  $\mathcal{S}_1$ and $\mathcal{S}_2$, standing-Weierstrass specializations (including literal
  $K_{\max}$), uniform convergence $\mathcal{W}_{N,n} \to W_N$, and joint-hypothesis witness.

## Source correspondence

- Section 2 (Lemma 2.1): `erratum_rpow_one_add_sub_one_gt`, `exists_rpow_one_add_sub_one_gt`,
  `not_forall_abs_one_add_rpow_sub_one_le`, `abs_one_add_rpow_sub_one_le_of_nonneg`,
  `abs_one_add_rpow_sub_one_le`, `abs_one_add_sqrt_sub_one_le`.
- Section 2:
  `norm_mul_exp_I_sub_exp_I_sq`, `one_sub_cos_le_sq_div_two`, `tan_sq_le_two_mul_sq`,
  `norm_superoscillatingSeq_sub_exp_le`, `norm_superoscillatingSeq_sub_exp_le_int`,
  `norm_superoscillatingSeq_zpow_sub_exp_le`,
  `tendstoUniformlyOn_superoscillatingSeq`, `tendsto_superoscillatingSeq`.
- Section 2 (`\label{eq:super_weierstrassLIM}`, global error theorem):
  `norm_truncatedWeierstrass_sub_superWeierstrassApprox_le`,
  `bddAbove_norm_truncatedWeierstrass_sub_superWeierstrassApprox`,
  `sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le`,
  `sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le_weierstrass`,
  `sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le_weierstrass_maxConst`,
  `tendstoUniformlyOn_superWeierstrassApprox`, `tendsto_superWeierstrassApprox`,
  `witness_carnot_and_global_error`.

## Formalization notes

- Lemma 2.1 of `arXiv:2603.05580v1` states $\gamma > 0$ and $y > -1$ in its display,
  whereas its Case 2 proof restricts to $\gamma \ge 1$; `erratum_rpow_one_add_sub_one_gt`,
  `exists_rpow_one_add_sub_one_gt`, and `not_forall_abs_one_add_rpow_sub_one_le` witness the
  failure at $\gamma = 1/4$, $y = -15/16$, and `abs_one_add_rpow_sub_one_le` formalizes the
  repaired bound for $\gamma \ge 1$ (with `abs_one_add_sqrt_sub_one_le` covering $\gamma = 1/2$
  on $y \ge -1/2$).
- In the proof of `\label{thm:carnot}` (`4_MAR_26_WEIERSTRASS_SUPEROSCI.tex`, line 268),
  $\rho_w \le e^{K(\alpha)/n}$ is justified directly here from $1 + y \le 1 + |y| \le e^{|y|}$.
- In the global error theorem of Section 2, the standing Weierstrass assumptions
  $0 < a < 1$, $b$ an odd integer, and $ab > 1 + \frac{3}{2}\pi$ imply $b > 1$ and $ab > 1$
  used in the geometric-sum bounds.
-/

@[expose] public section

namespace Papers.arxiv_2603_05580

open Complex Filter Finset
open scoped Topology

/-! ### 1. Elementary power and trigonometric inequalities -/

/-- Counterexample showing that $\lvert (1+y)^\gamma - 1 \rvert \le \gamma \lvert y \rvert
e^{\gamma \lvert y \rvert}$ can fail when $0 < \gamma < 1$ and $y \in (-1, 0)$: at
$\gamma = 1/4$ and $y = -15/16$, the right-hand side is $15/64 \cdot e^{15/64} \le 15/49 < 1/2$,
whereas the left-hand side equals $1/2$. -/
theorem erratum_rpow_one_add_sub_one_gt :
    ((1 / 4 : ℝ) * |-(15 / 16 : ℝ)| * Real.exp ((1 / 4 : ℝ) * |-(15 / 16 : ℝ)|)) <
      |(1 + -(15 / 16 : ℝ)) ^ (1 / 4 : ℝ) - 1| := by
  have hrpow : (1 + -(15 / 16 : ℝ)) ^ (1 / 4 : ℝ) = 1 / 2 := by
    have h16 : (1 + -(15 / 16 : ℝ)) = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hexp : Real.exp (15 / 64 : ℝ) ≤ 64 / 49 := by
    have hadd : (-(15 / 64 : ℝ)) + 1 ≤ Real.exp (-(15 / 64 : ℝ)) :=
      Real.add_one_le_exp (-(15 / 64 : ℝ))
    rw [Real.exp_neg] at hadd
    have hpos : (0 : ℝ) < Real.exp (15 / 64 : ℝ) := Real.exp_pos _
    rw [le_div_iff₀ (by norm_num)]
    have hinv : (49 / 64 : ℝ) ≤ (Real.exp (15 / 64 : ℝ))⁻¹ := by linarith
    have hmul : (49 / 64 : ℝ) * Real.exp (15 / 64 : ℝ) ≤ 1 := by
      calc
        (49 / 64 : ℝ) * Real.exp (15 / 64 : ℝ)
            ≤ (Real.exp (15 / 64 : ℝ))⁻¹ * Real.exp (15 / 64 : ℝ) := by gcongr
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  have hprod : (1 / 4 : ℝ) * |-(15 / 16 : ℝ)| = 15 / 64 := by norm_num
  rw [hrpow, hprod]
  have h1 : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
  rw [h1]
  calc
    (15 / 64 : ℝ) * Real.exp (15 / 64 : ℝ) ≤ (15 / 64 : ℝ) * (64 / 49 : ℝ) := by gcongr
    _ < 1 / 2 := by norm_num

/-- Existential witness that the inequality
$\lvert (1+y)^\gamma - 1 \rvert \le \gamma \lvert y \rvert e^{\gamma \lvert y \rvert}$
does not hold for all $\gamma > 0$ and $y > -1$. -/
theorem exists_rpow_one_add_sub_one_gt :
    ∃ (γ y : ℝ), 0 < γ ∧ -1 < y ∧ γ * |y| * Real.exp (γ * |y|) < |(1 + y) ^ γ - 1| :=
  ⟨1 / 4, -(15 / 16), by norm_num, by norm_num, erratum_rpow_one_add_sub_one_gt⟩

/-- Negation of the universal $\gamma > 0$, $y > -1$ form of Lemma 2.1. -/
theorem not_forall_abs_one_add_rpow_sub_one_le :
    ¬ ∀ (γ y : ℝ), 0 < γ → -1 < y → |(1 + y) ^ γ - 1| ≤ γ * |y| * Real.exp (γ * |y|) := by
  intro hall
  obtain ⟨γ, y, hγ, hy, hgt⟩ := exists_rpow_one_add_sub_one_gt
  exact not_lt_of_ge (hall γ y hγ hy) hgt

/-- For $\gamma \ge 0$ and $y \ge 0$, we have
$\lvert (1+y)^\gamma - 1 \rvert \le \gamma \lvert y \rvert e^{\gamma \lvert y \rvert}$. -/
theorem abs_one_add_rpow_sub_one_le_of_nonneg {γ y : ℝ} (hγ : 0 ≤ γ) (hy : 0 ≤ y) :
    |(1 + y) ^ γ - 1| ≤ γ * |y| * Real.exp (γ * |y|) := by
  have hone : 1 ≤ (1 + y) ^ γ := Real.one_le_rpow (by linarith) hγ
  have hexp_base : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hrpow_le : (1 + y) ^ γ ≤ Real.exp (γ * y) := by
    calc
      (1 + y) ^ γ ≤ (Real.exp y) ^ γ := Real.rpow_le_rpow (by linarith) hexp_base hγ
      _ = Real.exp (γ * y) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm]
  have hx_nonneg : 0 ≤ γ * y := mul_nonneg hγ hy
  have hexp_sub : Real.exp (γ * y) - 1 ≤ (γ * y) * Real.exp (γ * y) := by
    have hadd : -(γ * y) + 1 ≤ Real.exp (-(γ * y)) := Real.add_one_le_exp (-(γ * y))
    rw [Real.exp_neg] at hadd
    have hpos : 0 < Real.exp (γ * y) := Real.exp_pos (γ * y)
    have hmul : (1 - γ * y) * Real.exp (γ * y) ≤ 1 := by
      calc
        (1 - γ * y) * Real.exp (γ * y)
            ≤ (Real.exp (γ * y))⁻¹ * Real.exp (γ * y) := by
          gcongr
          linarith
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hone), abs_of_nonneg hy]
  linarith

/-- For $\gamma \ge 1$ and $y \ge -1$, we have
$\lvert (1+y)^\gamma - 1 \rvert \le \gamma \lvert y \rvert e^{\gamma \lvert y \rvert}$. -/
theorem abs_one_add_rpow_sub_one_le {γ y : ℝ} (hγ : 1 ≤ γ) (hy : -1 ≤ y) :
    |(1 + y) ^ γ - 1| ≤ γ * |y| * Real.exp (γ * |y|) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  rcases le_or_gt 0 y with hy0 | hy0
  · exact abs_one_add_rpow_sub_one_le_of_nonneg hγ_pos.le hy0
  · rcases eq_or_lt_of_le hy with rfl | hy_gt
    · rw [add_neg_cancel, Real.zero_rpow hγ_pos.ne', zero_sub, abs_neg, abs_one, mul_one]
      have hexp : 1 ≤ Real.exp γ := Real.one_le_exp hγ_pos.le
      nlinarith
    · let f : ℝ → ℝ := fun t ↦ (1 + t) ^ γ
      let f' : ℝ → ℝ := fun t ↦ γ * (1 + t) ^ (γ - 1)
      have hf : ∀ t ∈ Set.Icc y 0, HasDerivWithinAt f (f' t) (Set.Icc y 0) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have h2 : HasDerivAt (fun u : ℝ ↦ u ^ γ) (γ * (1 + t) ^ (γ - 1)) (1 + t) :=
          Real.hasDerivAt_rpow_const (Or.inr hγ)
        have hcomp : HasDerivAt f (f' t) t := by
          simpa [f, f', Function.comp_def, mul_one] using h2.comp t h1
        exact hcomp.hasDerivWithinAt
      have hbound : ∀ t ∈ Set.Ico y 0, ‖f' t‖ ≤ γ := by
        intro t ht
        have h1t_nonneg : 0 ≤ 1 + t := by linarith [ht.1]
        have h1t_le : 1 + t ≤ 1 := by linarith [ht.2]
        have hrpow_nonneg : 0 ≤ (1 + t) ^ (γ - 1) := Real.rpow_nonneg h1t_nonneg _
        have hrpow_le : (1 + t) ^ (γ - 1) ≤ 1 :=
          Real.rpow_le_one h1t_nonneg h1t_le (sub_nonneg.mpr hγ)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hγ_pos.le hrpow_nonneg)]
        nlinarith
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf hbound 0
        (Set.right_mem_Icc.mpr hy0.le)
      have hf0 : f 0 = 1 := by simp [f]
      have hnorm : ‖f 0 - f y‖ = |(1 + y) ^ γ - 1| := by
        rw [hf0, Real.norm_eq_abs, abs_sub_comm]
      have hlin : γ * |y| ≤ γ * |y| * Real.exp (γ * |y|) := by
        have hge : 1 ≤ Real.exp (γ * |y|) := Real.one_le_exp (by positivity)
        have hnn : 0 ≤ γ * |y| := by positivity
        nlinarith
      rw [hnorm, zero_sub] at hmvt
      rw [abs_of_neg hy0] at hlin ⊢
      exact hmvt.trans hlin

/-- Square-root specialization ($\gamma = 1/2$) of the power bound on $y \ge -1/2$:
$\lvert (1+y)^{1/2} - 1 \rvert \le \frac{1}{2} \lvert y \rvert e^{\frac{1}{2}\lvert y \rvert}$. -/
theorem abs_one_add_sqrt_sub_one_le {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |(1 + y) ^ (1 / 2 : ℝ) - 1| ≤ (1 / 2 : ℝ) * |y| * Real.exp ((1 / 2 : ℝ) * |y|) := by
  rcases le_or_gt 0 y with hy0 | hy0
  · exact abs_one_add_rpow_sub_one_le_of_nonneg (by norm_num) hy0
  · set u : ℝ := Real.sqrt (1 + y)
    have h1y_pos : 0 < 1 + y := by linarith
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
    have hu_sq : u ^ 2 = 1 + y := Real.sq_sqrt h1y_pos.le
    have hu_lt_one : u < 1 := by nlinarith
    have hu_gt_half : 1 / 2 < u := by
      have : (1 / 2 : ℝ) ^ 2 < u ^ 2 := by linarith
      nlinarith
    have hpoly : 2 ≤ (1 + u) * (1 + (1 - u ^ 2) / 2) := by
      have hdiff : (1 + u) * (1 + (1 - u ^ 2) / 2) - 2 =
          (1 - u) * (u ^ 2 + 2 * u - 1) / 2 := by ring
      have hquad : 0 ≤ u ^ 2 + 2 * u - 1 := by nlinarith
      have hpos : 0 ≤ (1 - u) * (u ^ 2 + 2 * u - 1) / 2 := by
        have h1u : 0 ≤ 1 - u := by linarith
        positivity
      linarith
    have hy_abs : |y| = 1 - u ^ 2 := by
      rw [abs_of_neg hy0]
      linarith
    have hexp_ge : 1 + (1 - u ^ 2) / 2 ≤ Real.exp ((1 / 2 : ℝ) * |y|) := by
      rw [hy_abs]
      have hadd := Real.add_one_le_exp ((1 / 2 : ℝ) * (1 - u ^ 2))
      linarith
    have h2_le : 2 ≤ (1 + u) * Real.exp ((1 / 2 : ℝ) * |y|) := by
      calc
        2 ≤ (1 + u) * (1 + (1 - u ^ 2) / 2) := hpoly
        _ ≤ (1 + u) * Real.exp ((1 / 2 : ℝ) * |y|) := by gcongr
    have hrpow_eq : (1 + y) ^ (1 / 2 : ℝ) = u := by
      rw [← Real.sqrt_eq_rpow]
    rw [hrpow_eq, abs_of_neg (sub_neg.mpr hu_lt_one), neg_sub]
    have hmul : 1 - u ≤ ((1 - u) * (1 + u)) / 2 * Real.exp ((1 / 2 : ℝ) * |y|) := by
      have hhalf : 0 ≤ (1 - u) / 2 := by linarith
      calc
        1 - u = (1 - u) / 2 * 2 := by ring
        _ ≤ (1 - u) / 2 * ((1 + u) * Real.exp ((1 / 2 : ℝ) * |y|)) := by gcongr
        _ = ((1 - u) * (1 + u)) / 2 * Real.exp ((1 / 2 : ℝ) * |y|) := by ring
    refine hmul.trans_eq ?_
    rw [hy_abs]
    ring

/-- Elementary cosine bound $1 - \cos y \le \frac{y^2}{2}$ for all $y \in \mathbb{R}$. -/
theorem one_sub_cos_le_sq_div_two (y : ℝ) : 1 - Real.cos y ≤ y ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := y)]

/-- Quadratic tangent bound $\tan^2 \xi \le 2 \xi^2$ on $\lvert \xi \rvert \le \pi / 4$. -/
theorem tan_sq_le_two_mul_sq {ξ : ℝ} (hξ : |ξ| ≤ Real.pi / 4) :
    Real.tan ξ ^ 2 ≤ 2 * ξ ^ 2 := by
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos ξ := by
    rw [← Real.cos_abs ξ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ξ) (by linarith [Real.pi_pos]) hξ
  rw [Real.cos_pi_div_four] at hcos_ge
  have hcos_pos : 0 < Real.cos ξ := lt_of_lt_of_le (by positivity) hcos_ge
  have hcos_sq : 1 / 2 ≤ Real.cos ξ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hcos_ge 2
    have hval : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hsin_sq : Real.sin ξ ^ 2 ≤ ξ ^ 2 := Real.sin_sq_le_sq
  rw [Real.tan_eq_sin_div_cos, div_pow]
  calc
    Real.sin ξ ^ 2 / Real.cos ξ ^ 2 ≤ ξ ^ 2 / (1 / 2 : ℝ) := by
      exact div_le_div₀ (sq_nonneg ξ) hsin_sq (by norm_num) hcos_sq
    _ = 2 * ξ ^ 2 := by ring

/-! ### 2. Carnot identity and explicit error estimate for $F_n(x; \alpha)$ -/

/-- Carnot's identity in $\mathbb{C}$:
$\lVert \rho e^{i\theta_1} - e^{i\theta_2} \rVert^2 =
(\rho - 1)^2 + 2\rho(1 - \cos(\theta_1 - \theta_2))$. -/
theorem norm_mul_exp_I_sub_exp_I_sq (ρ θ₁ θ₂ : ℝ) :
    ‖(ρ : ℂ) * exp (I * (θ₁ : ℂ)) - exp (I * (θ₂ : ℂ))‖ ^ 2 =
      (ρ - 1) ^ 2 + 2 * ρ * (1 - Real.cos (θ₁ - θ₂)) := by
  have h1 : exp (I * (θ₁ : ℂ)) = (Real.cos θ₁ : ℂ) + (Real.sin θ₁ : ℂ) * I := by
    rw [mul_comm, exp_ofReal_mul_I]
  have h2 : exp (I * (θ₂ : ℂ)) = (Real.cos θ₂ : ℂ) + (Real.sin θ₂ : ℂ) * I := by
    rw [mul_comm, exp_ofReal_mul_I]
  rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
  simp only [sub_re, sub_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im,
    I_re, I_im, mul_zero, zero_mul, mul_one, sub_zero, zero_add, add_zero]
  have hsc1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have hsc2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  have hsub : Real.cos (θ₁ - θ₂) =
      Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ := Real.cos_sub θ₁ θ₂
  linear_combination ρ ^ 2 * hsc1 + hsc2 + 2 * ρ * hsub

private lemma superoscillatingSeq_polar (n : ℕ) (x α : ℝ)
    (hcos_pos : 0 < Real.cos (x / n)) :
    superoscillatingSeq n x α =
      ((1 + (α ^ 2 - 1) * Real.sin (x / n) ^ 2) ^ ((n : ℝ) / 2) : ℝ) *
        exp (I * (((n : ℝ) * Real.arctan (α * Real.tan (x / n)) : ℝ) : ℂ)) := by
  set u : ℝ := x / n
  set r2 : ℝ := Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2
  have hr2_eq : r2 = 1 + (α ^ 2 - 1) * Real.sin u ^ 2 := by
    have hsc := Real.cos_sq_add_sin_sq u
    dsimp [r2]
    linarith
  have hr2_pos : 0 < r2 := by
    dsimp [r2]
    positivity
  set r : ℝ := Real.sqrt r2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_pos.le
  set t : ℝ := α * Real.tan u
  have ht : t = α * (Real.sin u / Real.cos u) := by
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
  have h1t2 : 1 + t ^ 2 = r2 / Real.cos u ^ 2 := by
    rw [ht]
    dsimp [r2]
    field_simp [hcos_pos.ne']
  have hsqrt_1t2 : Real.sqrt (1 + t ^ 2) = r / Real.cos u := by
    have hdiv_pos : 0 ≤ r / Real.cos u := div_nonneg hr_pos.le hcos_pos.le
    rw [← Real.sqrt_sq hdiv_pos, div_pow, hr_sq, h1t2]
  have hcos_arc : Real.cos (Real.arctan t) = Real.cos u / r := by
    rw [Real.cos_arctan, hsqrt_1t2, one_div, inv_div]
  have hsin_arc : Real.sin (Real.arctan t) = α * Real.sin u / r := by
    rw [Real.sin_arctan, hsqrt_1t2, ht]
    field_simp [hcos_pos.ne', hr_pos.ne']
  have hbase :
      (Real.cos u : ℂ) + I * (α : ℂ) * (Real.sin u : ℂ) =
        (r : ℂ) * exp (I * (Real.arctan t : ℂ)) := by
    rw [mul_comm I (Real.arctan t : ℂ), exp_ofReal_mul_I, hcos_arc, hsin_arc]
    push_cast
    have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
    field_simp [hr_ne]
  have hrpow :
      r ^ n = (1 + (α ^ 2 - 1) * Real.sin u ^ 2) ^ ((n : ℝ) / 2) := by
    rw [← hr2_eq]
    have hr_eq : r = r2 ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow r2
    rw [hr_eq, ← Real.rpow_natCast, ← Real.rpow_mul hr2_pos.le]
    ring_nf
  rw [superoscillatingSeq_def]
  change ((Real.cos u : ℂ) + I * (α : ℂ) * (Real.sin u : ℂ)) ^ n = _
  rw [hbase, mul_pow, ← exp_nat_mul, ← ofReal_pow, hrpow]
  have hexp_arg :
      (n : ℂ) * (I * (Real.arctan t : ℂ)) =
        I * (((n : ℝ) * Real.arctan (α * Real.tan (x / n)) : ℝ) : ℂ) := by
    dsimp [t, u]
    push_cast
    ring
  rw [hexp_arg]

private lemma abs_phase_diff_le {M : ℝ} (hM : 0 < M) (α : ℝ) {n : ℕ}
    (hn : 4 * M / Real.pi ≤ n) {x : ℝ} (hx : |x| ≤ M) :
    |(n : ℝ) * Real.arctan (α * Real.tan (x / n)) - α * x| ≤
      carnotPhaseConst M α / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by
    have h4m : 0 < 4 * M / Real.pi := div_pos (mul_pos (by norm_num) hM) Real.pi_pos
    exact lt_of_lt_of_le h4m hn
  set u : ℝ := x / (n : ℝ)
  have hu_le_M : |u| ≤ M / (n : ℝ) := by
    rw [show u = x / (n : ℝ) from rfl, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right hx hn_pos.le
  have hMn_le : M / (n : ℝ) ≤ Real.pi / 4 := by
    have h1 : 4 * M ≤ (n : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp hn
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hu_le_pi4 : |u| ≤ Real.pi / 4 := hu_le_M.trans hMn_le
  let g : ℝ → ℝ := fun t ↦ Real.arctan (α * Real.tan t) - α * t
  let g' : ℝ → ℝ := fun t ↦
    α * (1 - α ^ 2) * Real.tan t ^ 2 / (1 + α ^ 2 * Real.tan t ^ 2)
  have hg_deriv : ∀ {t : ℝ}, |t| ≤ Real.pi / 4 → HasDerivAt g (g' t) t := by
    intro t ht
    have ht_Ioo : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have h1 : -(Real.pi / 4) ≤ t ∧ t ≤ Real.pi / 4 := abs_le.mp ht
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_ne : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht_Ioo).ne'
    have htan : HasDerivAt Real.tan (1 / Real.cos t ^ 2) t := Real.hasDerivAt_tan hcos_ne
    have hmul : HasDerivAt (fun s : ℝ ↦ α * Real.tan s) (α * (1 / Real.cos t ^ 2)) t :=
      htan.const_mul α
    have harctan :
        HasDerivAt (fun s : ℝ ↦ Real.arctan (α * Real.tan s))
          ((1 / (1 + (α * Real.tan t) ^ 2)) * (α * (1 / Real.cos t ^ 2))) t :=
      (Real.hasDerivAt_arctan _).comp t hmul
    have hid : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hsub := harctan.sub hid
    have hval : (1 / (1 + (α * Real.tan t) ^ 2)) * (α * (1 / Real.cos t ^ 2)) - α = g' t := by
      have hdenom1 : 1 + (α * Real.tan t) ^ 2 ≠ 0 := by positivity
      have hdenom2 : 1 + α ^ 2 * Real.tan t ^ 2 ≠ 0 := by positivity
      have hsec : 1 / Real.cos t ^ 2 = 1 + Real.tan t ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        have hsc := Real.cos_sq_add_sin_sq t
        field_simp [hcos_ne]
        linarith
      rw [hsec]
      dsimp [g']
      field_simp [hdenom1, hdenom2]
      ring
    exact hval ▸ hsub
  have hg_bound_on : ∀ {t : ℝ}, |t| ≤ |u| → ‖g' t‖ ≤ 2 * |α * (1 - α ^ 2)| * u ^ 2 := by
    intro t ht
    have ht_pi4 : |t| ≤ Real.pi / 4 := ht.trans hu_le_pi4
    have htan_sq : Real.tan t ^ 2 ≤ 2 * t ^ 2 := tan_sq_le_two_mul_sq ht_pi4
    have ht_sq : t ^ 2 ≤ u ^ 2 := sq_le_sq.mpr ht
    have hdenom : 1 ≤ 1 + α ^ 2 * Real.tan t ^ 2 := by
      linarith [mul_nonneg (sq_nonneg α) (sq_nonneg (Real.tan t))]
    rw [Real.norm_eq_abs]
    dsimp [g']
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (Real.tan t)),
      abs_of_pos (lt_of_lt_of_le zero_lt_one hdenom)]
    calc
      |α * (1 - α ^ 2)| * Real.tan t ^ 2 / (1 + α ^ 2 * Real.tan t ^ 2)
          ≤ |α * (1 - α ^ 2)| * Real.tan t ^ 2 :=
        div_le_self (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hdenom
      _ ≤ |α * (1 - α ^ 2)| * (2 * t ^ 2) := by gcongr
      _ ≤ |α * (1 - α ^ 2)| * (2 * u ^ 2) := by gcongr
      _ = 2 * |α * (1 - α ^ 2)| * u ^ 2 := by ring
  have hgu : |g u| ≤ 2 * |α * (1 - α ^ 2)| * |u| ^ 3 := by
    have hg0 : g 0 = 0 := by simp [g]
    rcases le_total 0 u with hu0 | hu0
    · have hf : ∀ t ∈ Set.Icc 0 u,
          HasDerivWithinAt g (g' t) (Set.Icc 0 u) t := by
        intro t ht
        have ht_le : |t| ≤ Real.pi / 4 := by
          rw [abs_of_nonneg ht.1]
          exact ht.2.trans (by rwa [abs_of_nonneg hu0] at hu_le_pi4)
        exact (hg_deriv ht_le).hasDerivWithinAt
      have hbd : ∀ t ∈ Set.Ico 0 u, ‖g' t‖ ≤ 2 * |α * (1 - α ^ 2)| * u ^ 2 := by
        intro t ht
        apply hg_bound_on
        rw [abs_of_nonneg ht.1, abs_of_nonneg hu0]
        exact ht.2.le
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf hbd u
        (Set.right_mem_Icc.mpr hu0)
      rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      refine hmvt.trans_eq ?_
      rw [abs_of_nonneg hu0]
      ring
    · have hf : ∀ t ∈ Set.Icc u 0,
          HasDerivWithinAt g (g' t) (Set.Icc u 0) t := by
        intro t ht
        have ht_le : |t| ≤ Real.pi / 4 := by
          have habs : |t| ≤ |u| := by
            rw [abs_of_nonpos hu0, abs_le]
            exact ⟨by linarith [ht.1], by linarith [ht.2, hu0]⟩
          exact habs.trans hu_le_pi4
        exact (hg_deriv ht_le).hasDerivWithinAt
      have hbd : ∀ t ∈ Set.Ico u 0, ‖g' t‖ ≤ 2 * |α * (1 - α ^ 2)| * u ^ 2 := by
        intro t ht
        apply hg_bound_on
        rw [abs_of_nonpos hu0, abs_le]
        exact ⟨by linarith [ht.1], by linarith [ht.2, hu0]⟩
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hf hbd 0
        (Set.right_mem_Icc.mpr hu0)
      rw [hg0, zero_sub, Real.norm_eq_abs, abs_neg] at hmvt
      refine hmvt.trans_eq ?_
      rw [abs_of_nonpos hu0]
      ring
  have hdiff : (n : ℝ) * Real.arctan (α * Real.tan (x / n)) - α * x = (n : ℝ) * g u := by
    dsimp [g, u]
    field_simp [hn_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos hn_pos, carnotPhaseConst_def]
  have hu3 : |u| ^ 3 ≤ (M / (n : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_le_M 3
  calc
    (n : ℝ) * |g u| ≤ (n : ℝ) * (2 * |α * (1 - α ^ 2)| * |u| ^ 3) := by gcongr
    _ ≤ (n : ℝ) * (2 * |α * (1 - α ^ 2)| * (M / (n : ℝ)) ^ 3) := by gcongr
    _ = 2 * |α * (1 - α ^ 2)| * M ^ 3 / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']

/-- Explicit Carnot-type error estimate for the prototypical superoscillating sequence
$F_n(x; \alpha)$ on $[-M, M]$ whenever $M > 0$ and $n \ge 4M / \pi$. -/
theorem norm_superoscillatingSeq_sub_exp_le {M : ℝ} (hM : 0 < M) (α : ℝ)
    {n : ℕ} (hn : 4 * M / Real.pi ≤ n) {x : ℝ} (hx : |x| ≤ M) :
    ‖superoscillatingSeq n x α - exp (I * (α : ℂ) * (x : ℂ))‖ ≤
      (1 / (n : ℝ)) * Real.sqrt
        (carnotModConst M α ^ 2 * Real.exp (2 * carnotModConst M α / n) +
          carnotPhaseConst M α ^ 2 / (n : ℝ) ^ 2 * Real.exp (carnotModConst M α / n)) := by
  have hn_pos : (0 : ℝ) < n := by
    have h4m : 0 < 4 * M / Real.pi := div_pos (mul_pos (by norm_num) hM) Real.pi_pos
    exact lt_of_lt_of_le h4m hn
  have hn_nat_pos : 0 < n := Nat.cast_pos.mp hn_pos
  set u : ℝ := x / (n : ℝ)
  have hu_le_M : |u| ≤ M / (n : ℝ) := by
    rw [show u = x / (n : ℝ) from rfl, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right hx hn_pos.le
  have hMn_le : M / (n : ℝ) ≤ Real.pi / 4 := by
    have h1 : 4 * M ≤ (n : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp hn
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hu_le_pi4 : |u| ≤ Real.pi / 4 := hu_le_M.trans hMn_le
  have hcos_pos : 0 < Real.cos u := by
    have h1 : -(Real.pi / 4) ≤ u ∧ u ≤ Real.pi / 4 := abs_le.mp hu_le_pi4
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set y : ℝ := (α ^ 2 - 1) * Real.sin u ^ 2
  set γ : ℝ := (n : ℝ) / 2
  set ρ : ℝ := (1 + y) ^ γ
  set θ₁ : ℝ := (n : ℝ) * Real.arctan (α * Real.tan u)
  set θ₂ : ℝ := α * x
  have hpolar : superoscillatingSeq n x α = (ρ : ℂ) * exp (I * (θ₁ : ℂ)) :=
    superoscillatingSeq_polar n x α hcos_pos
  have hcarnot :
      ‖superoscillatingSeq n x α - exp (I * (α : ℂ) * (x : ℂ))‖ ^ 2 =
        (ρ - 1) ^ 2 + 2 * ρ * (1 - Real.cos (θ₁ - θ₂)) := by
    rw [hpolar, show I * (α : ℂ) * (x : ℂ) = I * (θ₂ : ℂ) by push_cast [θ₂]; ring]
    exact norm_mul_exp_I_sub_exp_I_sq ρ θ₁ θ₂
  have hγ_nonneg : 0 ≤ γ := by positivity
  have h1y_nonneg : 0 ≤ 1 + y := by
    have hsc := Real.cos_sq_add_sin_sq u
    have hEq : 1 + y = Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2 := by
      dsimp [y]
      linarith
    rw [hEq]
    positivity
  have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg h1y_nonneg γ
  have hγy_le : γ * |y| ≤ carnotModConst M α / (n : ℝ) := by
    have hsin_abs : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin u ^ 2 ≤ (M / (n : ℝ)) ^ 2 := by
      calc
        Real.sin u ^ 2 = |Real.sin u| ^ 2 := (sq_abs _).symm
        _ ≤ |u| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
        _ ≤ (M / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_le_M 2
    rw [show |y| = |α ^ 2 - 1| * Real.sin u ^ 2 by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin u))]]
    rw [carnotModConst_def]
    calc
      ((n : ℝ) / 2) * (|α ^ 2 - 1| * Real.sin u ^ 2)
          ≤ ((n : ℝ) / 2) * (|α ^ 2 - 1| * (M / (n : ℝ)) ^ 2) := by gcongr
      _ = |α ^ 2 - 1| * M ^ 2 / 2 / (n : ℝ) := by
        field_simp [hn_pos.ne']
  have hρ_sub_bound :
      |ρ - 1| ≤ carnotModConst M α / (n : ℝ) * Real.exp (carnotModConst M α / (n : ℝ)) := by
    have hrpow_bound : |ρ - 1| ≤ γ * |y| * Real.exp (γ * |y|) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_nat_pos) with hn1 | hn2
      · have hn_eq : n = 1 := hn1.symm
        have hγ_eq : γ = 1 / 2 := by simp [γ, hn_eq]
        have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos u := by
          rw [← Real.cos_abs u]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
            (by linarith [Real.pi_pos]) hu_le_pi4
        rw [Real.cos_pi_div_four] at hcos_ge
        have hcos_sq : 1 / 2 ≤ Real.cos u ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hcos_ge 2
          have hval : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]
            norm_num
          linarith
        have hsin_sq_le : Real.sin u ^ 2 ≤ 1 / 2 := by
          linarith [Real.cos_sq_add_sin_sq u]
        have hy_ge : -(1 / 2 : ℝ) ≤ y := by
          have hα1 : -1 ≤ α ^ 2 - 1 := by linarith [sq_nonneg α]
          calc
            -(1 / 2 : ℝ) = (-1) * (1 / 2 : ℝ) := by norm_num
            _ ≤ (-1) * Real.sin u ^ 2 := by linarith
            _ ≤ (α ^ 2 - 1) * Real.sin u ^ 2 := by
              exact mul_le_mul_of_nonneg_right hα1 (sq_nonneg _)
        simpa [ρ, hγ_eq] using abs_one_add_sqrt_sub_one_le hy_ge
      · have hγ_ge : 1 ≤ γ := by
          have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          dsimp [γ]
          linarith
        have hy_ge : -1 ≤ y := by linarith
        exact abs_one_add_rpow_sub_one_le hγ_ge hy_ge
    calc
      |ρ - 1| ≤ γ * |y| * Real.exp (γ * |y|) := hrpow_bound
      _ ≤ carnotModConst M α / (n : ℝ) * Real.exp (carnotModConst M α / (n : ℝ)) := by
        gcongr
        exact div_nonneg (carnotModConst_nonneg M α) hn_pos.le
  have hρ_le_exp : ρ ≤ Real.exp (carnotModConst M α / (n : ℝ)) := by
    have h1y_le : 1 + y ≤ Real.exp |y| := by
      have h1 := Real.add_one_le_exp |y|
      have h2 := le_abs_self y
      linarith
    calc
      ρ = (1 + y) ^ γ := rfl
      _ ≤ (Real.exp |y|) ^ γ := Real.rpow_le_rpow h1y_nonneg h1y_le hγ_nonneg
      _ = Real.exp (γ * |y|) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos |y|), Real.log_exp, mul_comm]
      _ ≤ Real.exp (carnotModConst M α / (n : ℝ)) := by gcongr
  have hθ_bound : |θ₁ - θ₂| ≤ carnotPhaseConst M α / (n : ℝ) ^ 2 :=
    abs_phase_diff_le hM α hn hx
  have hcos_bound : 2 * ρ * (1 - Real.cos (θ₁ - θ₂)) ≤
      Real.exp (carnotModConst M α / (n : ℝ)) * (carnotPhaseConst M α / (n : ℝ) ^ 2) ^ 2 := by
    have h1cos : 1 - Real.cos (θ₁ - θ₂) ≤ (θ₁ - θ₂) ^ 2 / 2 :=
      one_sub_cos_le_sq_div_two (θ₁ - θ₂)
    have hθ_sq : (θ₁ - θ₂) ^ 2 ≤ (carnotPhaseConst M α / (n : ℝ) ^ 2) ^ 2 := by
      rw [← sq_abs (θ₁ - θ₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) hθ_bound 2
    calc
      2 * ρ * (1 - Real.cos (θ₁ - θ₂)) ≤ 2 * ρ * ((θ₁ - θ₂) ^ 2 / 2) := by gcongr
      _ = ρ * (θ₁ - θ₂) ^ 2 := by ring
      _ ≤ Real.exp (carnotModConst M α / (n : ℝ)) * (carnotPhaseConst M α / (n : ℝ) ^ 2) ^ 2 := by
        gcongr
  have hsq_bound :
      ‖superoscillatingSeq n x α - exp (I * (α : ℂ) * (x : ℂ))‖ ^ 2 ≤
        (1 / (n : ℝ)) ^ 2 *
          (carnotModConst M α ^ 2 * Real.exp (2 * carnotModConst M α / (n : ℝ)) +
            carnotPhaseConst M α ^ 2 / (n : ℝ) ^ 2 * Real.exp (carnotModConst M α / (n : ℝ))) := by
    have hmod_sq :
        (ρ - 1) ^ 2 ≤
          (carnotModConst M α / (n : ℝ) * Real.exp (carnotModConst M α / (n : ℝ))) ^ 2 := by
      rw [← sq_abs (ρ - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hρ_sub_bound 2
    have hexp2 : (Real.exp (carnotModConst M α / (n : ℝ))) ^ 2 =
        Real.exp (2 * carnotModConst M α / (n : ℝ)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc
      ‖superoscillatingSeq n x α - exp (I * (α : ℂ) * (x : ℂ))‖ ^ 2
          = (ρ - 1) ^ 2 + 2 * ρ * (1 - Real.cos (θ₁ - θ₂)) := hcarnot
      _ ≤ (carnotModConst M α / (n : ℝ) * Real.exp (carnotModConst M α / (n : ℝ))) ^ 2 +
            Real.exp (carnotModConst M α / (n : ℝ)) * (carnotPhaseConst M α / (n : ℝ) ^ 2) ^ 2 :=
        add_le_add hmod_sq hcos_bound
      _ = (1 / (n : ℝ)) ^ 2 *
            (carnotModConst M α ^ 2 * Real.exp (2 * carnotModConst M α / (n : ℝ)) +
              carnotPhaseConst M α ^ 2 / (n : ℝ) ^ 2 *
                Real.exp (carnotModConst M α / (n : ℝ))) := by
        rw [← hexp2]
        ring
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg (1 / (n : ℝ))),
    Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- Integer-index version of the Carnot error estimate for $F_n(x; \alpha)$ on $[-M, M]$
for any integer $n \ge 4M / \pi$. Since $M > 0$ implies $n > 0$, `n.toNat` equals $n$ without
truncation. -/
theorem norm_superoscillatingSeq_sub_exp_le_int {M : ℝ} (hM : 0 < M) (α : ℝ)
    {n : ℤ} (hn : 4 * M / Real.pi ≤ n) {x : ℝ} (hx : |x| ≤ M) :
    ‖superoscillatingSeq n.toNat x α - exp (I * (α : ℂ) * (x : ℂ))‖ ≤
      (1 / (n : ℝ)) * Real.sqrt
        (carnotModConst M α ^ 2 * Real.exp (2 * carnotModConst M α / n) +
          carnotPhaseConst M α ^ 2 / (n : ℝ) ^ 2 * Real.exp (carnotModConst M α / n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h4m : 0 < 4 * M / Real.pi := div_pos (mul_pos (by norm_num) hM) Real.pi_pos
    exact lt_of_lt_of_le h4m hn
  have hn_int_nonneg : 0 ≤ n := by
    have : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
    exact_mod_cast this
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn_int_nonneg
  have hn_nat : 4 * M / Real.pi ≤ (n.toNat : ℕ) := by rwa [hcast]
  have hmain := norm_superoscillatingSeq_sub_exp_le hM α hn_nat hx
  rwa [hcast] at hmain

/-- Literal integer-power (`zpow`) form of Theorem 2.2: for $M > 0$,
$\alpha \in \mathbb{R}$, any integer $n \ge 4M / \pi$, and $\lvert x \rvert \le M$,
$\lVert (\cos(x/n) + i\alpha \sin(x/n))^n - e^{i\alpha x} \rVert \le \frac{1}{n}
\sqrt{K(\alpha)^2 e^{2K(\alpha)/n} + \frac{J(\alpha)^2}{n^2} e^{K(\alpha)/n}}$. -/
theorem norm_superoscillatingSeq_zpow_sub_exp_le {M : ℝ} (hM : 0 < M) (α : ℝ)
    {n : ℤ} (hn : 4 * M / Real.pi ≤ n) {x : ℝ} (hx : |x| ≤ M) :
    ‖((Real.cos (x / (n : ℝ)) : ℂ) + I * (α : ℂ) * (Real.sin (x / (n : ℝ)) : ℂ)) ^ n -
        exp (I * (α : ℂ) * (x : ℂ))‖ ≤
      (1 / (n : ℝ)) * Real.sqrt
        (carnotModConst M α ^ 2 * Real.exp (2 * carnotModConst M α / n) +
          carnotPhaseConst M α ^ 2 / (n : ℝ) ^ 2 * Real.exp (carnotModConst M α / n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h4m : 0 < 4 * M / Real.pi := div_pos (mul_pos (by norm_num) hM) Real.pi_pos
    exact lt_of_lt_of_le h4m hn
  have hn_int_nonneg : 0 ≤ n := by
    have : (0 : ℝ) ≤ (n : ℝ) := hn_pos.le
    exact_mod_cast this
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn_int_nonneg
  have hzpow :
      ((Real.cos (x / (n : ℝ)) : ℂ) + I * (α : ℂ) * (Real.sin (x / (n : ℝ)) : ℂ)) ^ n =
        superoscillatingSeq n.toNat x α := by
    calc
      ((Real.cos (x / (n : ℝ)) : ℂ) + I * (α : ℂ) * (Real.sin (x / (n : ℝ)) : ℂ)) ^ n
          = ((Real.cos (x / (n : ℝ)) : ℂ) +
              I * (α : ℂ) * (Real.sin (x / (n : ℝ)) : ℂ)) ^ (n.toNat : ℤ) := by
            rw [Int.toNat_of_nonneg hn_int_nonneg]
      _ = ((Real.cos (x / (n : ℝ)) : ℂ) +
            I * (α : ℂ) * (Real.sin (x / (n : ℝ)) : ℂ)) ^ n.toNat := zpow_natCast _ _
      _ = superoscillatingSeq n.toNat x α := by
            rw [superoscillatingSeq_def, hcast]
  rw [hzpow]
  exact norm_superoscillatingSeq_sub_exp_le_int hM α hn hx

/-- Uniform convergence $F_n(x; \alpha) \to e^{i\alpha x}$ on any compact symmetric interval
$[-M, M]$ as $n \to \infty$. -/
theorem tendstoUniformlyOn_superoscillatingSeq (M α : ℝ) :
    TendstoUniformlyOn (fun n x ↦ superoscillatingSeq n x α)
      (fun x ↦ exp (I * (α : ℂ) * (x : ℂ))) atTop (Set.Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set K : ℝ := carnotModConst M' α
  set J : ℝ := carnotPhaseConst M' α
  have hK_nonneg : 0 ≤ K := carnotModConst_nonneg M' α
  have hJ_nonneg : 0 ≤ J := carnotPhaseConst_nonneg hM'.le α
  set C : ℝ := Real.sqrt (K ^ 2 * Real.exp 2 + J ^ 2 * Real.exp 1)
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  have htend : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlt : ∀ᶠ n : ℕ in atTop, C / (n : ℝ) < ε := htend (gt_mem_nhds hε)
  set n₀ : ℕ := max (Nat.ceil (4 * M' / Real.pi)) (max (Nat.ceil K) 1)
  have hge : ∀ᶠ n : ℕ in atTop, n₀ ≤ n := eventually_ge_atTop n₀
  refine (hlt.and hge).mono fun n ⟨hn_eps, hn_ge⟩ x hx ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℕ) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
    exact_mod_cast h1
  have hn_pi : 4 * M' / Real.pi ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4 * M' / Real.pi) ≤ n := le_trans (le_max_left _ _) hn_ge
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hK_le_n : K ≤ (n : ℝ) := by
    have h1 : Nat.ceil K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
    exact (Nat.le_ceil K).trans (by exact_mod_cast h1)
  have hx_M' : |x| ≤ M' := (abs_le.mpr hx).trans (le_max_left M 1)
  have hbound := norm_superoscillatingSeq_sub_exp_le hM' α hn_pi hx_M'
  have hKn_le_one : K / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hK_le_n
  have hexp1 : Real.exp (K / (n : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hKn_le_one
  have hexp2 : Real.exp (2 * K / (n : ℝ)) ≤ Real.exp 2 := by
    apply Real.exp_le_exp.mpr
    rw [show 2 * K / (n : ℝ) = 2 * (K / (n : ℝ)) by ring]
    linarith
  have hn_sq_ge_one : 1 ≤ (n : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have h1 : (1 : ℕ) ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
      exact_mod_cast h1
    nlinarith
  have hJ_div : J ^ 2 / (n : ℝ) ^ 2 ≤ J ^ 2 := div_le_self (sq_nonneg J) hn_sq_ge_one
  have hinside :
      K ^ 2 * Real.exp (2 * K / (n : ℝ)) + J ^ 2 / (n : ℝ) ^ 2 * Real.exp (K / (n : ℝ)) ≤
        K ^ 2 * Real.exp 2 + J ^ 2 * Real.exp 1 := by
    have h1 : K ^ 2 * Real.exp (2 * K / (n : ℝ)) ≤ K ^ 2 * Real.exp 2 := by gcongr
    have h2 : J ^ 2 / (n : ℝ) ^ 2 * Real.exp (K / (n : ℝ)) ≤ J ^ 2 * Real.exp 1 := by
      calc
        J ^ 2 / (n : ℝ) ^ 2 * Real.exp (K / (n : ℝ))
            ≤ J ^ 2 * Real.exp (K / (n : ℝ)) := by gcongr
        _ ≤ J ^ 2 * Real.exp 1 := by gcongr
    exact add_le_add h1 h2
  have hsqrt_le :
      Real.sqrt (K ^ 2 * Real.exp (2 * K / (n : ℝ)) +
        J ^ 2 / (n : ℝ) ^ 2 * Real.exp (K / (n : ℝ))) ≤ C :=
    Real.sqrt_le_sqrt hinside
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖superoscillatingSeq n x α - exp (I * (α : ℂ) * (x : ℂ))‖
        ≤ (1 / (n : ℝ)) * Real.sqrt (K ^ 2 * Real.exp (2 * K / (n : ℝ)) +
            J ^ 2 / (n : ℝ) ^ 2 * Real.exp (K / (n : ℝ))) := hbound
    _ ≤ (1 / (n : ℝ)) * C := by gcongr
    _ = C / (n : ℝ) := by ring
    _ < ε := hn_eps

/-- Pointwise convergence $F_n(x; \alpha) \to e^{i\alpha x}$ as $n \to \infty$ for all
$x, \alpha \in \mathbb{R}$. -/
theorem tendsto_superoscillatingSeq (x α : ℝ) :
    Tendsto (fun n ↦ superoscillatingSeq n x α) atTop
      (𝓝 (exp (I * (α : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_superoscillatingSeq |x| α).tendsto_at ⟨neg_abs_le x, le_abs_self x⟩

/-! ### 3. Global approximation error for $W_N - \mathcal{W}_{N,n}$ -/

private lemma truncatedWeierstrass_sub_superWeierstrassApprox_eq
    (a b : ℝ) (N n : ℕ) (x : ℝ) :
    truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x =
      ∑ m ∈ Finset.range (N + 1),
        (a : ℂ) ^ m *
          (exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ)) -
            superoscillatingSeq n x (weierstrassFreq b m)) := by
  rw [truncatedWeierstrass_def, superWeierstrassApprox_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [weierstrassTerm_def, mul_sub]

/-- Explicit pointwise error bound for $W_N(x) - \mathcal{W}_{N,n}(x)$ on $[-M, M]$ in terms of
the closed-form sums $\mathcal{S}_1$ and $\mathcal{S}_2$ when $0 \le a < 1 < b$, $1 < ab$,
$M > 0$, and $n \ge \max(4M / \pi, K(\alpha_N))$. -/
theorem norm_truncatedWeierstrass_sub_superWeierstrassApprox_le
    {a b M : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hab : 1 < a * b)
    (hM : 0 < M) (N n : ℕ)
    (hn : max (4 * M / Real.pi) (carnotModConst M (weierstrassFreq b N)) ≤ n)
    {x : ℝ} (hx : |x| ≤ M) :
    ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖ ≤
      Real.exp 1 / (n : ℝ) * globalErrorS1 a b M N +
        Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * globalErrorS2 a b M N := by
  have hn_pi : 4 * M / Real.pi ≤ (n : ℝ) := le_of_max_le_left hn
  have hn_Kmax : carnotModConst M (weierstrassFreq b N) ≤ (n : ℝ) := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h4m : 0 < 4 * M / Real.pi := div_pos (mul_pos (by norm_num) hM) Real.pi_pos
    exact lt_of_lt_of_le h4m hn_pi
  have htri :
      ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖ ≤
        ∑ m ∈ Finset.range (N + 1),
          a ^ m *
            (Real.exp 1 / (n : ℝ) * carnotModConst M (weierstrassFreq b m) +
              Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 *
                carnotPhaseConst M (weierstrassFreq b m)) := by
    rw [truncatedWeierstrass_sub_superWeierstrassApprox_eq]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hnorm_a : ‖(a : ℂ) ^ m‖ = a ^ m := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0]
    rw [norm_mul, hnorm_a, norm_sub_rev]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha0 m)
    set Km : ℝ := carnotModConst M (weierstrassFreq b m)
    set Jm : ℝ := carnotPhaseConst M (weierstrassFreq b m)
    have hKm_nonneg : 0 ≤ Km := carnotModConst_nonneg M _
    have hJm_nonneg : 0 ≤ Jm := carnotPhaseConst_nonneg hM.le _
    have hcarnot := norm_superoscillatingSeq_sub_exp_le hM (weierstrassFreq b m) hn_pi hx
    set A : ℝ := Km * Real.exp (Km / (n : ℝ))
    set B : ℝ := (Jm / (n : ℝ)) * Real.sqrt (Real.exp (Km / (n : ℝ)))
    have hA_nonneg : 0 ≤ A := mul_nonneg hKm_nonneg (Real.exp_pos _).le
    have hB_nonneg : 0 ≤ B := mul_nonneg (div_nonneg hJm_nonneg hn_pos.le) (Real.sqrt_nonneg _)
    have hsqrt_split :
        Real.sqrt (Km ^ 2 * Real.exp (2 * Km / (n : ℝ)) +
          Jm ^ 2 / (n : ℝ) ^ 2 * Real.exp (Km / (n : ℝ))) ≤ A + B := by
      have hsq_eq :
          Km ^ 2 * Real.exp (2 * Km / (n : ℝ)) +
            Jm ^ 2 / (n : ℝ) ^ 2 * Real.exp (Km / (n : ℝ)) = A ^ 2 + B ^ 2 := by
        have hexp2 : (Real.exp (Km / (n : ℝ))) ^ 2 = Real.exp (2 * Km / (n : ℝ)) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        have hsqrt_sq : (Real.sqrt (Real.exp (Km / (n : ℝ)))) ^ 2 = Real.exp (Km / (n : ℝ)) :=
          Real.sq_sqrt (Real.exp_pos _).le
        dsimp [A, B]
        rw [mul_pow, hexp2, mul_pow, div_pow, hsqrt_sq]
      rw [hsq_eq]
      have hle_sq : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
      calc
        Real.sqrt (A ^ 2 + B ^ 2) ≤ Real.sqrt ((A + B) ^ 2) := Real.sqrt_le_sqrt hle_sq
        _ = A + B := Real.sqrt_sq (add_nonneg hA_nonneg hB_nonneg)
    have hKm_le_n : Km ≤ (n : ℝ) :=
      (carnotModConst_weierstrassFreq_mono hb.le M hm_le).trans hn_Kmax
    have hKmn_le_one : Km / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hKm_le_n
    have hexp_le : Real.exp (Km / (n : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hKmn_le_one
    have hsqrt_exp_le : Real.sqrt (Real.exp (Km / (n : ℝ))) ≤ Real.sqrt (Real.exp 1) :=
      Real.sqrt_le_sqrt hexp_le
    calc
      ‖superoscillatingSeq n x (weierstrassFreq b m) -
          exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ))‖
          ≤ (1 / (n : ℝ)) * Real.sqrt (Km ^ 2 * Real.exp (2 * Km / (n : ℝ)) +
              Jm ^ 2 / (n : ℝ) ^ 2 * Real.exp (Km / (n : ℝ))) := hcarnot
      _ ≤ (1 / (n : ℝ)) * (A + B) := by gcongr
      _ ≤ (1 / (n : ℝ)) * (Km * Real.exp 1 + (Jm / (n : ℝ)) * Real.sqrt (Real.exp 1)) := by
        dsimp [A, B]
        gcongr
      _ = Real.exp 1 / (n : ℝ) * Km + Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * Jm := by ring
  calc
    ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖
        ≤ ∑ m ∈ Finset.range (N + 1),
            a ^ m *
              (Real.exp 1 / (n : ℝ) * carnotModConst M (weierstrassFreq b m) +
                Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 *
                  carnotPhaseConst M (weierstrassFreq b m)) := htri
    _ = Real.exp 1 / (n : ℝ) *
          (∑ m ∈ Finset.range (N + 1), a ^ m * carnotModConst M (weierstrassFreq b m)) +
          Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 *
            (∑ m ∈ Finset.range (N + 1), a ^ m * carnotPhaseConst M (weierstrassFreq b m)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ = Real.exp 1 / (n : ℝ) * globalErrorS1 a b M N +
          Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * globalErrorS2 a b M N := by
      rw [← globalErrorS1_eq_sum ha1 hb hab M N, ← globalErrorS2_eq_sum hb hab M N]

/-- Boundedness above of the approximation error $\lVert W_N(x) - \mathcal{W}_{N,n}(x) \rVert$
on the compact interval $[-M, M]$. -/
theorem bddAbove_norm_truncatedWeierstrass_sub_superWeierstrassApprox
    (a b M : ℝ) (N n : ℕ) :
    BddAbove
      ((fun x ↦ ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖) ''
        Set.Icc (-M) M) := by
  have hcont : Continuous
      (fun x : ℝ ↦ ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖) :=
    ((continuous_truncatedWeierstrass a b N).sub (continuous_superWeierstrassApprox a b N n)).norm
  exact (isCompact_Icc.image hcont).bddAbove

/-- Global sup-norm error estimate on $[-M, M]$:
$\sup_{\lvert x \rvert \le M} \lvert W_N(x) - \mathcal{W}_{N,n}(x) \rvert \le
\frac{e}{n} \mathcal{S}_1(N) + \frac{\sqrt{e}}{n^2} \mathcal{S}_2(N)$
under $0 \le a < 1 < b$, $1 < ab$, $M > 0$, and $n \ge \max(4M/\pi, K(\alpha_N))$. -/
theorem sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le
    {a b M : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 1 < b) (hab : 1 < a * b)
    (hM : 0 < M) (N n : ℕ)
    (hn : max (4 * M / Real.pi) (carnotModConst M (weierstrassFreq b N)) ≤ n) :
    sSup
        ((fun x ↦ ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖) ''
          Set.Icc (-M) M) ≤
      Real.exp 1 / (n : ℝ) * globalErrorS1 a b M N +
        Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * globalErrorS2 a b M N := by
  refine csSup_le ⟨_, 0, ⟨by linarith, by linarith⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact norm_truncatedWeierstrass_sub_superWeierstrassApprox_le ha0 ha1 hb hab hM N n hn
    (abs_le.mpr hx)

/-- Global sup-norm error estimate under the standing Weierstrass assumptions: $0 < a < 1$,
$b$ an odd integer, and $ab > 1 + \frac{3}{2}\pi$. -/
theorem sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le_weierstrass
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {b : ℤ} (hb_odd : Odd b)
    (hab : 1 + 3 / 2 * Real.pi < a * b) {M : ℝ} (hM : 0 < M) (N n : ℕ)
    (hn : max (4 * M / Real.pi) (carnotModConst M (weierstrassFreq b N)) ≤ n) :
    sSup
        ((fun x ↦ ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖) ''
          Set.Icc (-M) M) ≤
      Real.exp 1 / (n : ℝ) * globalErrorS1 a b M N +
        Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * globalErrorS2 a b M N := by
  have hab_gt1 : 1 < a * (b : ℝ) := by linarith [Real.pi_pos]
  obtain ⟨k, rfl⟩ := hb_odd
  have hk_pos : (1 : ℤ) ≤ k := by
    by_contra hk_le
    have hk_le0 : k ≤ 0 := by omega
    have hb_le1 : ((2 * k + 1 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : 2 * k + 1 ≤ 1)
    have hmul_le : a * ((2 * k + 1 : ℤ) : ℝ) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left hb_le1 ha0.le
    linarith
  have hb_gt1 : (1 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) < 2 * k + 1)
  exact sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le ha0.le ha1 hb_gt1 hab_gt1
    hM N n hn

/-- Global sup-norm error estimate (Theorem 2.5) stated directly with the maximal modulus
constant $K_{\max} = \frac{(\alpha_N^2 - 1) M^2}{2}$ (`carnotMaxConst`) under the standing
Weierstrass assumptions $0 < a < 1$, $b$ an odd integer, and $ab > 1 + \frac{3}{2}\pi$. -/
theorem sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le_weierstrass_maxConst
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {b : ℤ} (hb_odd : Odd b)
    (hab : 1 + 3 / 2 * Real.pi < a * b) {M : ℝ} (hM : 0 < M) (N n : ℕ)
    (hn : max (4 * M / Real.pi) (carnotMaxConst b M N) ≤ n) :
    sSup
        ((fun x ↦ ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖) ''
          Set.Icc (-M) M) ≤
      Real.exp 1 / (n : ℝ) * globalErrorS1 a b M N +
        Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * globalErrorS2 a b M N := by
  have hab_gt1 : 1 < a * (b : ℝ) := by linarith [Real.pi_pos]
  obtain ⟨k, rfl⟩ := hb_odd
  have hk_pos : (1 : ℤ) ≤ k := by
    by_contra hk_le
    have hk_le0 : k ≤ 0 := by omega
    have hb_le1 : ((2 * k + 1 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : 2 * k + 1 ≤ 1)
    have hmul_le : a * ((2 * k + 1 : ℤ) : ℝ) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left hb_le1 ha0.le
    linarith
  have hb_gt1 : (1 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) < 2 * k + 1)
  rw [carnotMaxConst_eq_carnotModConst hb_gt1.le] at hn
  exact sSup_norm_truncatedWeierstrass_sub_superWeierstrassApprox_le ha0.le ha1 hb_gt1 hab_gt1
    hM N n hn

/-- Uniform convergence $\mathcal{W}_{N,n} \to W_N$ as $n \to \infty$ on any compact symmetric
interval $[-M, M]$ for fixed $a, b \in \mathbb{R}$ and truncation order $N \in \mathbb{N}$. -/
theorem tendstoUniformlyOn_superWeierstrassApprox (a b M : ℝ) (N : ℕ) :
    TendstoUniformlyOn (fun n x ↦ superWeierstrassApprox a b N n x)
      (truncatedWeierstrass a b N) atTop (Set.Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set A : ℝ := ∑ m ∈ Finset.range (N + 1), |a| ^ m + 1
  have hA_pos : 0 < A := by
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (N + 1), |a| ^ m :=
      Finset.sum_nonneg fun m _ ↦ pow_nonneg (abs_nonneg a) m
    linarith
  have hterm :
      ∀ m ∈ Finset.range (N + 1),
        ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc (-M) M,
          dist (exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ)))
            (superoscillatingSeq n x (weierstrassFreq b m)) < ε / A := by
    intro m _
    exact (Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_superoscillatingSeq M (weierstrassFreq b m))) (ε / A)
      (div_pos hε hA_pos)
  refine ((Finset.eventually_all (Finset.range (N + 1))).mpr hterm).mono fun n hn x hx ↦ ?_
  rw [dist_eq_norm, truncatedWeierstrass_sub_superWeierstrassApprox_eq]
  calc
    ‖∑ m ∈ Finset.range (N + 1),
        (a : ℂ) ^ m *
          (exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ)) -
            superoscillatingSeq n x (weierstrassFreq b m))‖
        ≤ ∑ m ∈ Finset.range (N + 1),
            ‖(a : ℂ) ^ m *
              (exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ)) -
                superoscillatingSeq n x (weierstrassFreq b m))‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (N + 1),
          |a| ^ m *
            dist (exp (I * (weierstrassFreq b m : ℂ) * (x : ℂ)))
              (superoscillatingSeq n x (weierstrassFreq b m)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, dist_eq_norm]
    _ ≤ ∑ m ∈ Finset.range (N + 1), |a| ^ m * (ε / A) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      exact mul_le_mul_of_nonneg_left (hn m hm x hx).le (pow_nonneg (abs_nonneg a) m)
    _ = (∑ m ∈ Finset.range (N + 1), |a| ^ m) * (ε / A) := (Finset.sum_mul _ _ _).symm
    _ < A * (ε / A) := by
      have hsum_lt : ∑ m ∈ Finset.range (N + 1), |a| ^ m < A := by linarith
      exact mul_lt_mul_of_pos_right hsum_lt (div_pos hε hA_pos)
    _ = ε := mul_div_cancel₀ ε hA_pos.ne'

/-- Pointwise convergence $\mathcal{W}_{N,n}(x) \to W_N(x)$ as $n \to \infty$ for fixed
$a, b \in \mathbb{R}$, $N \in \mathbb{N}$, and $x \in \mathbb{R}$. -/
theorem tendsto_superWeierstrassApprox (a b : ℝ) (N : ℕ) (x : ℝ) :
    Tendsto (fun n ↦ superWeierstrassApprox a b N n x) atTop
      (𝓝 (truncatedWeierstrass a b N x)) :=
  (tendstoUniformlyOn_superWeierstrassApprox a b |x| N).tendsto_at
    ⟨neg_abs_le x, le_abs_self x⟩

/-- Unconditional non-degenerate joint-hypothesis witness verifying that the standing Weierstrass
conditions ($0 < a < 1$, $b$ odd, $ab > 1 + \frac{3}{2}\pi$), the interval bound
$M > 0$ and $\lvert x \rvert \le M$, the Carnot threshold $n \ge 4M/\pi$ (for both
$n : \mathbb{N}$ and $(n : \mathbb{Z})$), and the Theorem 2.5 threshold
$n \ge \max(4M/\pi, K_{\max})$ are jointly satisfied at
$(a, b, M, N, n, x) = (1/2, 15, 1, 0, 50, 1/2)$. -/
theorem witness_carnot_and_global_error :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ Odd (15 : ℤ) ∧
      1 + 3 / 2 * Real.pi < (1 / 2 : ℝ) * ((15 : ℤ) : ℝ)) ∧
    ((0 : ℝ) < 1 ∧ |(1 / 2 : ℝ)| ≤ (1 : ℝ) ∧
      4 * (1 : ℝ) / Real.pi ≤ ((50 : ℕ) : ℝ) ∧
      4 * (1 : ℝ) / Real.pi ≤ ((50 : ℤ) : ℝ) ∧
      max (4 * (1 : ℝ) / Real.pi) (carnotMaxConst ((15 : ℤ) : ℝ) 1 0) ≤ ((50 : ℕ) : ℝ)) := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have h4pi : 4 * (1 : ℝ) / Real.pi ≤ ((50 : ℕ) : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    norm_num
    linarith
  have hkmax : carnotMaxConst ((15 : ℤ) : ℝ) 1 0 ≤ ((50 : ℕ) : ℝ) := by
    rw [carnotMaxConst_def, weierstrassFreq_def]
    norm_num
    nlinarith [Real.pi_pos]
  refine ⟨⟨by norm_num, by norm_num, ⟨7, by norm_num⟩, ?_⟩,
    ⟨by norm_num, ?_, h4pi, ?_, max_le h4pi hkmax⟩⟩
  · norm_num at *
    linarith
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  · simpa using h4pi

end Papers.arxiv_2603_05580
