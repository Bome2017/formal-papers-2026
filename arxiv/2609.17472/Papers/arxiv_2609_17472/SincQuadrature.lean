module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Infinite Sinc Quadrature and $L^r$ Tail Estimates for the Fractional Power Kernel

This module formalizes the complex-analytic strip representation, pointwise infinite sinc quadrature
aliasing bound, and $L^r(s, t)$ series convergence and exponential tail bounds for the fractional
power kernel $k_\gamma(t) = t^{-\gamma}$ ($\gamma > 0$, $t > 0$), together with the unique global
maximum bound for $x \mapsto x^\varepsilon e^{-s x}$ on $[0, \infty)$.

## Main declarations

* `expPowerProfile`, `hasDerivAt_expPowerProfile`, `rpow_mul_exp_neg_mul_eval_max`,
  `isMaxOn_expPowerProfile`, `rpow_mul_exp_neg_mul_le`, `rpow_mul_exp_neg_mul_lt_of_ne`,
  `rpow_mul_exp_neg_mul_eq_max_iff`: unique global maximum of $x^\varepsilon e^{-s x}$ on
  $[0, \infty)$.
* `fracPowerKernel`, `sincFracIntegrandC`, `sincFracIntegrand`,
  `laplace_integral_eq_fracPowerKernel`, `integral_sincFracIntegrand`: fractional power kernel and
  Laplace/real-line integral identities.
* `hasBiExpStripDecay_sincFracIntegrandC`, `stripBoundaryL1_sincFracIntegrandC`,
  `summable_sincFracIntegrand`, `abs_fracPowerKernel_sub_tsum_sincFracIntegrand_le`: strip decay,
  boundary $L^1$ norm, and pointwise infinite sinc quadrature error bound.
* `eLpNorm_sincFracIntegrand_Ioo_eq`, `eLpNorm_sincFracIntegrand_Ioo_le`,
  `summable_eLpNorm_sincFracIntegrand_Ioc`, `summable_eLpNorm_sincFracIntegrand_Icc`,
  `summable_eLpNorm_sincFracIntegrand_zero`, `sinc_tail_neg_eLpNorm_le`,
  `sinc_tail_pos_eLpNorm_le_of_pos`, `sinc_tail_pos_eLpNorm_le`: $L^r(s, t)$ norm formulas,
  absolute $L^r(s, t)$ summability, and negative/positive exponential tail bounds.

## Source correspondence

Formalizes Noé Corneille, Kristin Kirchner, and Pietro Pezzoli Frigerio, *Convergence in Hölder
norms for Markovian approximations of stochastic Volterra equations* (`arXiv:2609.17472v1`),
Subsections 4.1–4.2 and Appendix B.2 (`\label{lma:exponential_maximum_bound}`,
`\label{eq:fracker}`, `\label{eq:fracker_as_laplace}`, `\label{eq:def_g_fracker}`,
`\label{prop:error_term_full_sum}`, `\label{lma:sinc_quad_series_conv+tail}`,
`\label{eq:g_gamma_Lr_general}`, `\label{eq:g_gamma_Lr_beta}`, `\label{eq:sinc_tail_neg}`,
`\label{eq:sinc_tail_pos_s>0}`, `\label{eq:sinc_tail_pos}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_17472

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology Real

/-! ### Power-exponential profile $x \mapsto x^\varepsilon e^{-s x}$ on $[0, \infty)$ -/

/-- Power-exponential profile $f_{s, \varepsilon}(x) = x^\varepsilon e^{-s x}$ on $[0, \infty)$. -/
def expPowerProfile (s ε x : ℝ) : ℝ := x ^ ε * Real.exp (-s * x)

theorem expPowerProfile_def (s ε : ℝ) : expPowerProfile s ε = fun x ↦ x ^ ε * Real.exp (-s * x) :=
  rfl

@[simp, grind =] theorem expPowerProfile_apply (s ε x : ℝ) :
    expPowerProfile s ε x = x ^ ε * Real.exp (-s * x) := rfl

/-- On $(0, \infty)$, `expPowerProfile s ε` has derivative
$x^{\varepsilon - 1} e^{-s x} (\varepsilon - s x)$. -/
theorem hasDerivAt_expPowerProfile {s ε x : ℝ} (hx : 0 < x) :
    HasDerivAt (expPowerProfile s ε) (x ^ (ε - 1) * Real.exp (-s * x) * (ε - s * x)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ ε) (ε * x ^ (ε - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (Real.exp (-s * x) * (-s)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-s)).exp
  refine (h1.mul h2).congr_deriv ?_
  have hxpow : x ^ ε = x * x ^ (ε - 1) := by
    conv_lhs => rw [show ε = 1 + (ε - 1) by ring, Real.rpow_add hx, Real.rpow_one]
  rw [hxpow]; ring

/-- Evaluation of $x^\varepsilon e^{-s x}$ at $x = \varepsilon / s$: for $s > 0$ and
$\varepsilon > 0$, $(\varepsilon / s)^\varepsilon e^{-s (\varepsilon / s)} =
(\varepsilon / e)^\varepsilon s^{-\varepsilon}$. -/
theorem rpow_mul_exp_neg_mul_eval_max {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    (ε / s) ^ ε * Real.exp (-s * (ε / s)) = (ε / Real.exp 1) ^ ε * s ^ (-ε) := by
  have h_div_s : (ε / s) ^ ε = ε ^ ε * s ^ (-ε) := by
    rw [Real.div_rpow hε.le hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le]
  have h_div_e : (ε / Real.exp 1) ^ ε = ε ^ ε * Real.exp (-ε) := by
    rw [Real.div_rpow hε.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      div_eq_mul_inv, ← Real.exp_neg]
  rw [show -s * (ε / s) = -ε by field_simp [hs.ne'], h_div_s, h_div_e]; ring

/-- Wrapper evaluation of `expPowerProfile s ε` at $x = \varepsilon / s$. -/
theorem expPowerProfile_eval_max {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    expPowerProfile s ε (ε / s) = (ε / Real.exp 1) ^ ε * s ^ (-ε) :=
  rpow_mul_exp_neg_mul_eval_max hs hε

/-- Strict global maximum of $x \mapsto x^\varepsilon e^{-s x}$ on $[0, \infty)$ at
$x = \varepsilon / s$. -/
theorem rpow_mul_exp_neg_mul_lt_of_ne {s ε x : ℝ} (hs : 0 < s) (hε : 0 < ε) (hx : 0 ≤ x)
    (hne : x ≠ ε / s) :
    x ^ ε * Real.exp (-s * x) < (ε / s) ^ ε * Real.exp (-s * (ε / s)) := by
  have hmax_pos : 0 < (ε / s) ^ ε * Real.exp (-s * (ε / s)) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hε hs) _) (Real.exp_pos _)
  rcases hx.eq_or_lt with rfl | hx_pos
  · simpa [Real.zero_rpow hε.ne'] using hmax_pos
  · set u : ℝ := s * x / ε
    have hu_pos : 0 < u := div_pos (mul_pos hs hx_pos) hε
    have hu_ne : u - 1 ≠ 0 := fun h0 ↦ hne <| by
      have hu1 : s * x / ε = 1 := by linarith
      exact (eq_div_iff hs.ne').mpr (by linarith [(div_eq_one_iff_eq hε.ne').mp hu1])
    have hbase_lt : u * Real.exp (-u) < Real.exp (-1) := by
      have hmul := mul_lt_mul_of_pos_right
        (by linarith [Real.add_one_lt_exp hu_ne] : u < Real.exp (u - 1)) (Real.exp_pos (-u))
      rwa [← Real.exp_add, show u - 1 + -u = -1 by ring] at hmul
    have hrpow_lt : (u * Real.exp (-u)) ^ ε < (Real.exp (-1)) ^ ε :=
      Real.rpow_lt_rpow (mul_pos hu_pos (Real.exp_pos _)).le hbase_lt hε
    have hx_eq : x = (ε / s) * u := by dsimp [u]; field_simp [hs.ne', hε.ne']
    have hsx_eq : -s * x = (-u) * ε := by dsimp [u]; field_simp [hs.ne', hε.ne']
    rw [show x ^ ε * Real.exp (-s * x) = (ε / s) ^ ε * (u * Real.exp (-u)) ^ ε by
        rw [Real.mul_rpow hu_pos.le (Real.exp_pos _).le, ← Real.exp_mul, ← hsx_eq, ← mul_assoc,
          ← Real.mul_rpow (div_pos hε hs).le hu_pos.le, ← hx_eq],
      show (ε / s) ^ ε * Real.exp (-s * (ε / s)) = (ε / s) ^ ε * (Real.exp (-1)) ^ ε by
        rw [← Real.exp_mul]; congr 2; field_simp [hs.ne']]
    exact mul_lt_mul_of_pos_left hrpow_lt (Real.rpow_pos_of_pos (div_pos hε hs) _)

/-- Global upper bound: for $s, \varepsilon > 0$ and $x \ge 0$,
$x^\varepsilon e^{-s x} \le (\varepsilon / e)^\varepsilon s^{-\varepsilon}$. -/
theorem rpow_mul_exp_neg_mul_le {s ε x : ℝ} (hs : 0 < s) (hε : 0 < ε) (hx : 0 ≤ x) :
    x ^ ε * Real.exp (-s * x) ≤ (ε / Real.exp 1) ^ ε * s ^ (-ε) := by
  rw [← rpow_mul_exp_neg_mul_eval_max hs hε]
  rcases eq_or_ne x (ε / s) with rfl | hne
  · exact le_rfl
  · exact (rpow_mul_exp_neg_mul_lt_of_ne hs hε hx hne).le

/-- `expPowerProfile s ε` attains its global maximum over $[0, \infty)$ at $\varepsilon / s$. -/
theorem isMaxOn_expPowerProfile {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    IsMaxOn (expPowerProfile s ε) (Ici 0) (ε / s) := fun _ hx ↦
  (rpow_mul_exp_neg_mul_le hs hε hx).trans_eq (rpow_mul_exp_neg_mul_eval_max hs hε).symm

/-- Uniqueness of the maximum on $[0, \infty)$: $x^\varepsilon e^{-s x} =
(\varepsilon / e)^\varepsilon s^{-\varepsilon} \leftrightarrow x = \varepsilon / s$. -/
theorem rpow_mul_exp_neg_mul_eq_max_iff {s ε x : ℝ} (hs : 0 < s) (hε : 0 < ε) (hx : 0 ≤ x) :
    x ^ ε * Real.exp (-s * x) = (ε / Real.exp 1) ^ ε * s ^ (-ε) ↔ x = ε / s := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rpow_mul_exp_neg_mul_eval_max hs hε⟩
  exact (rpow_mul_exp_neg_mul_lt_of_ne hs hε hx hne).ne
    (heq.trans (rpow_mul_exp_neg_mul_eval_max hs hε).symm)

/-- Exponential substitution ($x = e^y$): for $s, \varepsilon > 0$ and $y \in \mathbb{R}$,
$e^{-s e^y + \varepsilon y} \le \varepsilon^\varepsilon e^{-\varepsilon} s^{-\varepsilon}$. -/
theorem exp_neg_mul_exp_add_mul_le {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (y : ℝ) :
    Real.exp (-s * Real.exp y + ε * y) ≤ ε ^ ε * Real.exp (-ε) * s ^ (-ε) := by
  rw [Real.exp_add, mul_comm (Real.exp (-s * Real.exp y)), mul_comm ε y, Real.exp_mul,
    show ε ^ ε * Real.exp (-ε) * s ^ (-ε) = (ε / Real.exp 1) ^ ε * s ^ (-ε) by
      rw [Real.div_rpow hε.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
        div_eq_mul_inv, ← Real.exp_neg]]
  exact rpow_mul_exp_neg_mul_le hs hε (Real.exp_pos y).le

/-! ### Fractional power kernel and complex/real sinc quadrature integrands -/

/-- Fractional power convolution kernel $k_\gamma(t) = t^{-\gamma}$. -/
def fracPowerKernel (γ t : ℝ) : ℝ := t ^ (-γ)

theorem fracPowerKernel_def (γ : ℝ) : fracPowerKernel γ = fun t ↦ t ^ (-γ) := rfl

@[simp, grind =] theorem fracPowerKernel_apply (γ t : ℝ) : fracPowerKernel γ t = t ^ (-γ) := rfl

/-- Positivity of `fracPowerKernel γ t` on $(0, \infty)$. -/
theorem fracPowerKernel_pos (γ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < fracPowerKernel γ t :=
  Real.rpow_pos_of_pos ht (-γ)

/-- Classical derivative $k_\gamma'(t) = -\gamma k_{\gamma + 1}(t)$ on $(0, \infty)$. -/
theorem hasDerivAt_fracPowerKernel (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fracPowerKernel γ) (-γ * fracPowerKernel (γ + 1) t) t := by
  rw [fracPowerKernel_def]
  refine (Real.hasDerivAt_rpow_const (x := t) (p := -γ) (Or.inl ht.ne')).congr_deriv ?_
  rw [fracPowerKernel_apply, show -γ - 1 = -(γ + 1) by ring]

/-- Complex sinc integrand $g_\gamma(t, z) = \Gamma(\gamma)^{-1} \exp(-t e^z + \gamma z)$. -/
def sincFracIntegrandC (γ t : ℝ) (z : ℂ) : ℂ :=
  ((Real.Gamma γ)⁻¹ : ℂ) * Complex.exp (-(t : ℂ) * Complex.exp z + (γ : ℂ) * z)

theorem sincFracIntegrandC_def (γ t : ℝ) : sincFracIntegrandC γ t =
    fun z ↦ ((Real.Gamma γ)⁻¹ : ℂ) * Complex.exp (-(t : ℂ) * Complex.exp z + (γ : ℂ) * z) := rfl

theorem sincFracIntegrandC_apply (γ t : ℝ) (z : ℂ) : sincFracIntegrandC γ t z =
    ((Real.Gamma γ)⁻¹ : ℂ) * Complex.exp (-(t : ℂ) * Complex.exp z + (γ : ℂ) * z) := rfl

/-- Real-line sinc integrand $g_\gamma(t, x) = \Gamma(\gamma)^{-1} \exp(-t e^x + \gamma x)$. -/
def sincFracIntegrand (γ t x : ℝ) : ℝ := (Real.Gamma γ)⁻¹ * Real.exp (-t * Real.exp x + γ * x)

theorem sincFracIntegrand_def (γ t : ℝ) :
    sincFracIntegrand γ t = fun x ↦ (Real.Gamma γ)⁻¹ * Real.exp (-t * Real.exp x + γ * x) := rfl

@[simp, grind =] theorem sincFracIntegrand_apply (γ t x : ℝ) :
    sincFracIntegrand γ t x = (Real.Gamma γ)⁻¹ * Real.exp (-t * Real.exp x + γ * x) := rfl

@[simp, grind =] theorem sincFracIntegrandC_ofReal (γ t x : ℝ) :
    sincFracIntegrandC γ t (x : ℂ) = (sincFracIntegrand γ t x : ℂ) := by
  rw [sincFracIntegrandC_apply, sincFracIntegrand_apply]; push_cast; rfl

@[grind =] theorem re_sincFracIntegrandC_ofReal (γ t x : ℝ) :
    (sincFracIntegrandC γ t (x : ℂ)).re = sincFracIntegrand γ t x := by
  rw [sincFracIntegrandC_ofReal, Complex.ofReal_re]

/-- Strict positivity of `sincFracIntegrand γ t x` for $\gamma > 0$ and $t, x \in \mathbb{R}$. -/
theorem sincFracIntegrand_pos {γ : ℝ} (hγ : 0 < γ) (t x : ℝ) : 0 < sincFracIntegrand γ t x :=
  mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)) (Real.exp_pos _)

/-- Modulus $\|g_\gamma(t, z)\| =
\Gamma(\gamma)^{-1} e^{-t e^{\mathrm{Re}\, z} \cos(\mathrm{Im}\, z) + \gamma \mathrm{Re}\, z}$ for
$\gamma > 0$. -/
theorem norm_sincFracIntegrandC {γ : ℝ} (hγ : 0 < γ) (t : ℝ) (z : ℂ) :
    ‖sincFracIntegrandC γ t z‖ =
      (Real.Gamma γ)⁻¹ * Real.exp (-t * Real.exp z.re * Real.cos z.im + γ * z.re) := by
  rw [sincFracIntegrandC_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos hγ).le, Complex.norm_exp]; congr 2
  simp only [add_re, mul_re, neg_re, ofReal_re, exp_re, neg_im, ofReal_im, exp_im]; ring

private lemma integral_exp_neg_mul_rpow_Ioi {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    ∫ ρ : ℝ in Ioi 0, Real.exp (-ρ * a) * ρ ^ (γ - 1) = Real.Gamma γ * a ^ (-γ) := by
  have hsub := integral_comp_mul_right_Ioi (fun u : ℝ ↦ Real.exp (-u) * u ^ (γ - 1)) 0 ha
  rw [zero_mul, ← Real.Gamma_eq_integral hγ, smul_eq_mul] at hsub
  have hcongr : ∫ ρ : ℝ in Ioi 0, Real.exp (-(ρ * a)) * (ρ * a) ^ (γ - 1) =
      (∫ ρ : ℝ in Ioi 0, Real.exp (-ρ * a) * ρ ^ (γ - 1)) * a ^ (γ - 1) := by
    rw [← MeasureTheory.integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
    rw [show -(ρ * a) = -ρ * a by ring, Real.mul_rpow hρ.le ha.le]; ring
  rw [hcongr] at hsub
  have ha_pow : a ^ (-1 : ℝ) * a ^ (1 - γ) = a ^ (-γ) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  have ha_cancel : a ^ (γ - 1) * a ^ (1 - γ) = 1 := by
    rw [← Real.rpow_add ha, show γ - 1 + (1 - γ) = 0 by ring, Real.rpow_zero]
  have hmul := congr_arg (· * a ^ (1 - γ)) hsub
  rw [mul_assoc, ha_cancel, mul_one, ← Real.rpow_neg_one,
    mul_right_comm (a ^ (-1 : ℝ)), ha_pow] at hmul
  exact hmul.trans (mul_comm _ _)

private lemma integral_exp_neg_mul_exp_add_mul {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    ∫ x : ℝ, Real.exp (-a * Real.exp x + γ * x) = Real.Gamma γ * a ^ (-γ) := by
  rw [← integral_exp_neg_mul_rpow_Ioi ha hγ,
    ← integral_comp_exp (fun ρ : ℝ ↦ Real.exp (-ρ * a) * ρ ^ (γ - 1))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- **Laplace integral representation**: for $\gamma, t > 0$,
$\Gamma(\gamma)^{-1} \int_0^\infty e^{-\rho t} \rho^{\gamma - 1}\,\mathrm{d}\rho = k_\gamma(t)$. -/
theorem laplace_integral_eq_fracPowerKernel {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    (Real.Gamma γ)⁻¹ * (∫ ρ : ℝ in Ioi 0, Real.exp (-ρ * t) * ρ ^ (γ - 1)) =
      fracPowerKernel γ t := by
  rw [integral_exp_neg_mul_rpow_Ioi ht hγ, fracPowerKernel_apply,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hγ).ne']

/-- **Real-line integral representation**: for $\gamma, t > 0$,
$\int_{\mathbb{R}} g_\gamma(t, x)\,\mathrm{d}x = k_\gamma(t)$. -/
theorem integral_sincFracIntegrand {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    (∫ x : ℝ, sincFracIntegrand γ t x) = fracPowerKernel γ t := by
  simp_rw [sincFracIntegrand_apply, MeasureTheory.integral_const_mul,
    integral_exp_neg_mul_exp_add_mul ht hγ, fracPowerKernel_apply,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hγ).ne']

/-! ### Pointwise error of the infinite sinc series on horizontal analytic strips -/

/-- **Bi-exponential closed-strip decay of `sincFracIntegrandC`** on $\overline{\mathcal{D}_d}$
for $\gamma, t > 0$ and $d \in (0, \pi / 2)$. -/
theorem hasBiExpStripDecay_sincFracIntegrandC {γ t d : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hd : d ∈ Ioo 0 (Real.pi / 2)) :
    Quadrature.HasBiExpStripDecay (sincFracIntegrandC γ t) d γ 1
      ((Real.Gamma γ)⁻¹ *
        max 1 (((γ + 1) / Real.exp 1) ^ (γ + 1) * (t * Real.cos d) ^ (-(γ + 1)))) := by
  have hG : 0 < (Real.Gamma γ)⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos hγ)
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hd.1], hd.2⟩
  have hcos_ge : ∀ z ∈ Quadrature.closedStrip d, Real.cos d ≤ Real.cos z.im := fun z hz ↦ by
    rw [← Real.cos_abs z.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos, hd.2])
      (Quadrature.mem_closedStrip_iff.mp hz)
  refine ⟨by rw [sincFracIntegrandC_def]; exact Differentiable.differentiableOn (by fun_prop),
    by rw [sincFracIntegrandC_def]; exact Continuous.continuousOn (by fun_prop), ?_, ?_⟩
  · intro z hz _
    rw [norm_sincFracIntegrandC hγ]
    have hprod : 0 < t * Real.exp z.re * Real.cos z.im :=
      mul_pos (mul_pos ht (Real.exp_pos z.re)) (hcos_d.trans_le (hcos_ge z hz))
    have hle : Real.exp (-t * Real.exp z.re * Real.cos z.im + γ * z.re) ≤
        1 * Real.exp (γ * z.re) := by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hle hG.le).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hG.le).trans_eq (by ring))
  · intro z hz _
    rw [norm_sincFracIntegrandC hγ]
    have hmul : (t * Real.cos d) * Real.exp z.re ≤ t * Real.exp z.re * Real.cos z.im :=
      (by ring : (t * Real.cos d) * Real.exp z.re = (t * Real.exp z.re) * Real.cos d).le.trans
        (mul_le_mul_of_nonneg_left (hcos_ge z hz) (by positivity))
    have hexp_dom : Real.exp (-t * Real.exp z.re * Real.cos z.im + γ * z.re) ≤
        Real.exp (-(t * Real.cos d) * Real.exp z.re + (γ + 1) * z.re) * Real.exp (-1 * z.re) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hpeak : Real.exp (-(t * Real.cos d) * Real.exp z.re + (γ + 1) * z.re) ≤
        ((γ + 1) / Real.exp 1) ^ (γ + 1) * (t * Real.cos d) ^ (-(γ + 1)) := by
      rw [Real.exp_add, mul_comm (Real.exp _), mul_comm (γ + 1) z.re, Real.exp_mul]
      exact rpow_mul_exp_neg_mul_le (mul_pos ht hcos_d) (by linarith) (Real.exp_pos z.re).le
    exact (mul_le_mul_of_nonneg_left
      (hexp_dom.trans (mul_le_mul_of_nonneg_right hpeak (Real.exp_pos _).le)) hG.le).trans
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) hG.le).trans_eq
        (by ring))

/-- **Exact strip boundary $L^1$ norm**: for $\gamma, t > 0$ and $d \in (0, \pi / 2)$,
$N_1(g_\gamma(t, \cdot), d) = 2 [\sin(\pi / 2 - d)]^{-\gamma} t^{-\gamma}$. -/
theorem stripBoundaryL1_sincFracIntegrandC {γ t d : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hd : d ∈ Ioo 0 (Real.pi / 2)) :
    Quadrature.stripBoundaryL1 (sincFracIntegrandC γ t) d =
      2 * (Real.sin (Real.pi / 2 - d)) ^ (-γ) * t ^ (-γ) := by
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hd.1], hd.2⟩
  have hline : ∀ σ : ℝ, |σ| = 1 →
      (∫ x : ℝ, ‖sincFracIntegrandC γ t ((x : ℂ) + (σ * d : ℝ) * I)‖) =
        (Real.sin (Real.pi / 2 - d)) ^ (-γ) * t ^ (-γ) := fun σ hσ ↦ by
    have hcos_eq : Real.cos (σ * d) = Real.cos d := by
      rw [← Real.cos_abs (σ * d), abs_mul, hσ, one_mul, abs_of_pos hd.1]
    have hfun : (fun x : ℝ ↦ ‖sincFracIntegrandC γ t ((x : ℂ) + (σ * d : ℝ) * I)‖) =
        fun x : ℝ ↦ (Real.Gamma γ)⁻¹ * Real.exp (-(t * Real.cos d) * Real.exp x + γ * x) := by
      ext x; rw [norm_sincFracIntegrandC hγ]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, mul_im, zero_add, hcos_eq]; congr 2; ring
    rw [hfun, MeasureTheory.integral_const_mul,
      integral_exp_neg_mul_exp_add_mul (mul_pos ht hcos_d) hγ,
      inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hγ).ne',
      Real.mul_rpow ht.le hcos_d.le, ← Real.sin_pi_div_two_sub, mul_comm]
  have hup : (∫ x : ℝ, ‖sincFracIntegrandC γ t ((x : ℂ) + (d : ℂ) * I)‖) =
      (Real.sin (Real.pi / 2 - d)) ^ (-γ) * t ^ (-γ) := by simpa using hline 1 (by norm_num)
  have hdn : (∫ x : ℝ, ‖sincFracIntegrandC γ t ((x : ℂ) - (d : ℂ) * I)‖) =
      (Real.sin (Real.pi / 2 - d)) ^ (-γ) * t ^ (-γ) := by
    simpa [sub_eq_add_neg] using hline (-1) (by norm_num)
  rw [Quadrature.stripBoundaryL1_def, hup, hdn]; ring

private lemma halfWidth_mem_Ioo {δ : ℝ} (hδ : δ ∈ Ioo 0 (Real.pi ^ 2)) :
    Real.pi / 2 - δ / (2 * Real.pi) ∈ Ioo 0 (Real.pi / 2) := by
  refine ⟨sub_pos.mpr ?_, sub_lt_self _ (div_pos hδ.1 (by positivity))⟩
  rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [hδ.2, Real.pi_pos]

/-- Strip boundary $L^1$ norm at $d = \pi / 2 - \delta / (2 \pi)$ for $\delta \in (0, \pi^2)$. -/
theorem stripBoundaryL1_sincFracIntegrandC_delta {γ t δ : ℝ} (hγ : 0 < γ) (ht : 0 < t)
    (hδ : δ ∈ Ioo 0 (Real.pi ^ 2)) :
    Quadrature.stripBoundaryL1 (sincFracIntegrandC γ t) (Real.pi / 2 - δ / (2 * Real.pi)) =
      2 * (Real.sin (δ / (2 * Real.pi))) ^ (-γ) * t ^ (-γ) := by
  rw [stripBoundaryL1_sincFracIntegrandC hγ ht (halfWidth_mem_Ioo hδ),
    show Real.pi / 2 - (Real.pi / 2 - δ / (2 * Real.pi)) = δ / (2 * Real.pi) by ring]

/-- Grid summability of `ℓ ↦ sincFracIntegrand γ t (ℓ * h)` for $\gamma, h, t > 0$. -/
theorem summable_sincFracIntegrand {γ h t : ℝ} (hγ : 0 < γ) (hh : 0 < h) (ht : 0 < t) :
    Summable (fun ℓ : ℤ ↦ sincFracIntegrand γ t (ℓ * h)) := by
  have hd : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact ((hasBiExpStripDecay_sincFracIntegrandC hγ ht hd).summable_re_sample
    hd.1.le hγ zero_lt_one hh).congr fun ℓ ↦ by
      simpa [ofReal_mul, ofReal_intCast] using re_sincFracIntegrandC_ofReal γ t (ℓ * h)

/-- Complex grid summability of `ℓ ↦ sincFracIntegrandC γ t (ℓ * h)` for $\gamma, h, t > 0$. -/
theorem summable_sincFracIntegrandC {γ h t : ℝ} (hγ : 0 < γ) (hh : 0 < h) (ht : 0 < t) :
    Summable (fun ℓ : ℤ ↦ sincFracIntegrandC γ t (ℓ * h)) := by
  have hd : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact (hasBiExpStripDecay_sincFracIntegrandC hγ ht hd).summable_sample hd.1.le hγ zero_lt_one hh

/-- **Pointwise infinite sinc quadrature error bound** for $k_\gamma(t) = t^{-\gamma}$: for
$\gamma, h, t > 0$ and $\delta \in (0, \pi^2)$,
$|k_\gamma(t) - h \sum_{\ell \in \mathbb{Z}} g_\gamma(t, \ell h)| \le
2 [\sin(\delta / (2 \pi))]^{-\gamma} \frac{e^{-(\pi^2 - \delta) / h}}{1 - e^{-(\pi^2 - \delta) / h}}
t^{-\gamma}$. -/
theorem abs_fracPowerKernel_sub_tsum_sincFracIntegrand_le {γ h δ t : ℝ}
    (hγ : 0 < γ) (hh : 0 < h) (hδ : δ ∈ Ioo 0 (Real.pi ^ 2)) (ht : 0 < t) :
    |fracPowerKernel γ t - h * ∑' ℓ : ℤ, sincFracIntegrand γ t (ℓ * h)| ≤
      2 * (Real.sin (δ / (2 * Real.pi))) ^ (-γ) *
        (Real.exp (-(Real.pi ^ 2 - δ) / h) / (1 - Real.exp (-(Real.pi ^ 2 - δ) / h))) *
        t ^ (-γ) := by
  set d : ℝ := Real.pi / 2 - δ / (2 * Real.pi)
  have hd : d ∈ Ioo 0 (Real.pi / 2) := halfWidth_mem_Ioo hδ
  have hg := hasBiExpStripDecay_sincFracIntegrandC hγ ht hd
  have hC : 0 ≤ (Real.Gamma γ)⁻¹ *
      max 1 (((γ + 1) / Real.exp 1) ^ (γ + 1) * (t * Real.cos d) ^ (-(γ + 1))) :=
    mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le) (zero_le_one.trans (le_max_left _ _))
  have halias := Quadrature.abs_integral_re_sub_sincQuadInf_le hg hd.1 hγ zero_lt_one hC hh
  simp_rw [re_sincFracIntegrandC_ofReal] at halias
  rw [integral_sincFracIntegrand hγ ht, Quadrature.sincQuadInf_def,
    stripBoundaryL1_sincFracIntegrandC_delta hγ ht hδ] at halias
  refine halias.trans_eq ?_
  set u : ℝ := (Real.pi ^ 2 - δ) / (2 * h)
  have hu : 0 < u := div_pos (sub_pos.mpr hδ.2) (by positivity)
  have hpid : Real.pi * d / h = u := by dsimp [d, u]; field_simp [Real.pi_ne_zero, hh.ne']
  have hsinh_eq : Real.exp (-Real.pi * d / h) / (2 * Real.sinh (Real.pi * d / h)) =
      Real.exp (-(Real.pi ^ 2 - δ) / h) / (1 - Real.exp (-(Real.pi ^ 2 - δ) / h)) := by
    have hlt1 : -u < u := by linarith
    have hlt2 : -2 * u < 0 := by linarith
    have hsinh_ne : Real.exp u - Real.exp (-u) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_strictMono hlt1).ne'
    have hden_ne : 1 - Real.exp (-2 * u) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr hlt2).ne'
    have hexp_inv : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show -Real.pi * d / h = -u by rw [neg_mul, neg_div, hpid], hpid,
      show -(Real.pi ^ 2 - δ) / h = -2 * u by dsimp [u]; field_simp [hh.ne'], Real.sinh_eq,
      div_eq_div_iff (mul_ne_zero two_ne_zero (div_ne_zero hsinh_ne two_ne_zero)) hden_ne,
      show Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) by rw [← Real.exp_add]; congr 1; ring]
    linear_combination -Real.exp (-u) * hexp_inv
  rw [hsinh_eq]; ring

/-- Complex-series counterpart of `abs_fracPowerKernel_sub_tsum_sincFracIntegrand_le`. -/
theorem norm_fracPowerKernel_sub_tsum_sincFracIntegrandC_le {γ h δ t : ℝ}
    (hγ : 0 < γ) (hh : 0 < h) (hδ : δ ∈ Ioo 0 (Real.pi ^ 2)) (ht : 0 < t) :
    ‖(fracPowerKernel γ t : ℂ) - (h : ℂ) * ∑' ℓ : ℤ, sincFracIntegrandC γ t (ℓ * h)‖ ≤
      2 * (Real.sin (δ / (2 * Real.pi))) ^ (-γ) *
        (Real.exp (-(Real.pi ^ 2 - δ) / h) / (1 - Real.exp (-(Real.pi ^ 2 - δ) / h))) *
        t ^ (-γ) := by
  have hsum : (∑' ℓ : ℤ, sincFracIntegrandC γ t (ℓ * h)) =
      ((∑' ℓ : ℤ, sincFracIntegrand γ t (ℓ * h) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun ℓ ↦ by
      simpa [ofReal_mul, ofReal_intCast] using sincFracIntegrandC_ofReal γ t ((ℓ : ℝ) * h))
  rw [show (fracPowerKernel γ t : ℂ) - (h : ℂ) * ∑' ℓ : ℤ, sincFracIntegrandC γ t (ℓ * h) =
    ((fracPowerKernel γ t - h * ∑' ℓ : ℤ, sincFracIntegrand γ t (ℓ * h) : ℝ) : ℂ) by
      rw [hsum]; push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  exact abs_fracPowerKernel_sub_tsum_sincFracIntegrand_le hγ hh hδ ht

/-! ### Series convergence and exponential tail estimates in $L^r(s, t)$ -/

/-- `u ↦ sincFracIntegrand γ u x` belongs to $L^p(s, t)$ for all $p \in [0, \infty]$ and
$s, t \in \mathbb{R}$. -/
theorem memLp_sincFracIntegrand_Ioo (γ x : ℝ) (p : ℝ≥0∞) (s t : ℝ) :
    MemLp (fun u ↦ sincFracIntegrand γ u x) p (volume.restrict (Ioo s t)) := by
  rcases le_or_gt t s with hts | _
  · simp [Ioo_eq_empty hts.not_gt]
  · have hcont : Continuous (fun u : ℝ ↦ sincFracIntegrand γ u x) := by
      unfold sincFracIntegrand; fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hcont).isBounded.subset_closedBall (0 : ℝ)
    have : IsFiniteMeasure (volume.restrict (Ioo s t)) := ⟨by simp [Real.volume_Ioo]⟩
    refine MemLp.of_bound hcont.aestronglyMeasurable (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (show ‖sincFracIntegrand γ u x‖ ≤ C by
      simpa using Metric.mem_closedBall.mp (hC ⟨u, Ioo_subset_Icc_self hu, rfl⟩)).trans
      (le_max_left C 0)

/-- **Exact $L^r(s, t)$ norm formula** for `u ↦ sincFracIntegrand γ u x` ($\gamma > 0$,
$1 \le r$, $s \le t$). -/
theorem eLpNorm_sincFracIntegrand_Ioo_eq {γ r s t : ℝ} (hγ : 0 < γ) (hr : 1 ≤ r)
    (hst : s ≤ t) (x : ℝ) :
    (eLpNorm (fun u ↦ sincFracIntegrand γ u x) (ENNReal.ofReal r)
        (volume.restrict (Ioo s t))).toReal =
      (Real.exp ((γ - 1 / r) * x) / (r ^ (1 / r) * Real.Gamma γ)) *
        Real.exp (-s * Real.exp x) * (1 - Real.exp (-r * (t - s) * Real.exp x)) ^ (1 / r) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp [Real.zero_rpow (inv_ne_zero hr_pos.ne')]
  have hmeas := (memLp_sincFracIntegrand_Ioo γ x (ENNReal.ofReal r) s t).aestronglyMeasurable
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp₀ ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hr_pos.le, ← one_div]
  set a : ℝ := r * Real.exp x
  have ha : 0 < a := mul_pos hr_pos (Real.exp_pos x)
  have hint_eq : (∫ u in Ioo s t, ‖sincFracIntegrand γ u x‖ ^ r) =
      ((Real.Gamma γ)⁻¹ * Real.exp (γ * x)) ^ r *
        (a⁻¹ * Real.exp (-a * s) * (1 - Real.exp (-a * (t - s)))) := by
    have hfun : (fun u : ℝ ↦ ‖sincFracIntegrand γ u x‖ ^ r) =
        fun u : ℝ ↦ ((Real.Gamma γ)⁻¹ * Real.exp (γ * x)) ^ r * Real.exp (-a * u) := by
      ext u
      rw [Real.norm_of_nonneg (sincFracIntegrand_pos hγ u x).le, sincFracIntegrand_apply,
        Real.exp_add, show (Real.Gamma γ)⁻¹ * (Real.exp (-u * Real.exp x) * Real.exp (γ * x)) =
          ((Real.Gamma γ)⁻¹ * Real.exp (γ * x)) * Real.exp (-u * Real.exp x) by ring,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; dsimp [a]; ring
    rw [hfun, MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hst]
    have hderiv : ∀ u ∈ uIcc s t,
        HasDerivAt (fun v : ℝ ↦ -a⁻¹ * Real.exp (-a * v)) (Real.exp (-a * u)) u := fun u _ ↦
      (((hasDerivAt_id u).const_mul (-a)).exp.const_mul (-a⁻¹)).congr_deriv
        (by simp only [id_eq]; field_simp [ha.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-a * v)).intervalIntegrable s t),
      show Real.exp (-a * t) = Real.exp (-a * s) * Real.exp (-a * (t - s)) by
        rw [← Real.exp_add]; congr 1; ring]
    ring
  have h1m_nn : 0 ≤ 1 - Real.exp (-a * (t - s)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sub_pos.mpr hst_lt]))
  have hc_pos : 0 < (Real.Gamma γ)⁻¹ * Real.exp (γ * x) := by positivity
  rw [hint_eq, Real.mul_rpow (by positivity) (mul_nonneg (by positivity) h1m_nn),
    Real.mul_rpow (by positivity) h1m_nn, ← Real.rpow_mul hc_pos.le,
    mul_one_div_cancel hr_pos.ne', Real.rpow_one,
    Real.mul_rpow (inv_pos.mpr ha).le (Real.exp_pos _).le, Real.inv_rpow ha.le, ← Real.exp_mul,
    show (-a * s) * (1 / r) = -s * Real.exp x by dsimp [a]; field_simp [hr_pos.ne'],
    show -a * (t - s) = -r * (t - s) * Real.exp x by dsimp [a]; ring,
    show a ^ (1 / r) = r ^ (1 / r) * Real.exp ((1 / r) * x) by
      dsimp [a]; rw [Real.mul_rpow hr_pos.le (Real.exp_pos x).le, ← Real.exp_mul, mul_comm x _],
    show Real.exp ((γ - 1 / r) * x) = Real.exp (γ * x) / Real.exp ((1 / r) * x) by
      rw [← Real.exp_sub]; congr 1; ring]
  field_simp [hG.ne', (Real.rpow_pos_of_pos hr_pos _).ne']

private lemma one_sub_exp_neg_le_rpow {z θ : ℝ} (hz : 0 ≤ z) (hθ : θ ∈ Icc 0 1) :
    1 - Real.exp (-z) ≤ z ^ θ := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simpa using Real.rpow_nonneg le_rfl θ
  rcases le_or_gt z 1 with hz1 | hz1
  · exact (by linarith [Real.add_one_le_exp (-z)] : 1 - Real.exp (-z) ≤ z).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_ge hz_pos hz1 hθ.2)
  · exact (by linarith [Real.exp_pos (-z)] : 1 - Real.exp (-z) ≤ 1).trans
      (Real.one_le_rpow hz1.le hθ.1)

/-- **Interpolated $L^r(s, t)$ upper bound** for `u ↦ sincFracIntegrand γ u x`. -/
theorem eLpNorm_sincFracIntegrand_Ioo_le_of_point {γ r s t β_tilde : ℝ}
    (hγ : 0 < γ) (hr : 1 ≤ r) (hs : s ∈ Icc 0 t) (hβ : β_tilde ∈ Icc 0 (1 / r)) (x : ℝ) :
    (eLpNorm (fun u ↦ sincFracIntegrand γ u x) (ENNReal.ofReal r)
        (volume.restrict (Ioo s t))).toReal ≤
      (Real.Gamma γ)⁻¹ * Real.exp (-s * Real.exp x) *
        Real.exp ((γ + β_tilde - 1 / r) * x) * (t - s) ^ β_tilde := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  rw [eLpNorm_sincFracIntegrand_Ioo_eq hγ hr hs.2 x]
  set z : ℝ := r * (t - s) * Real.exp x
  have hz : 0 ≤ z := by positivity
  have hθ : r * β_tilde ∈ Icc 0 1 :=
    ⟨mul_nonneg hr_pos.le hβ.1, (mul_le_mul_of_nonneg_left hβ.2 hr_pos.le).trans_eq
      (mul_one_div_cancel hr_pos.ne')⟩
  have h1m_nn : 0 ≤ 1 - Real.exp (-r * (t - s) * Real.exp x) := by
    rw [sub_nonneg, show -r * (t - s) * Real.exp x = -z by dsimp [z]; ring]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h_interp : (1 - Real.exp (-r * (t - s) * Real.exp x)) ^ (1 / r) ≤
      r ^ β_tilde * (t - s) ^ β_tilde * Real.exp (β_tilde * x) := by
    refine (Real.rpow_le_rpow h1m_nn
      (by simpa [z, neg_mul] using one_sub_exp_neg_le_rpow hz hθ)
      (one_div_nonneg.mpr hr_pos.le)).trans_eq ?_
    rw [← Real.rpow_mul hz, show r * β_tilde * (1 / r) = β_tilde by field_simp [hr_pos.ne']]
    dsimp [z]
    rw [Real.mul_rpow (mul_nonneg hr_pos.le hts) (Real.exp_pos x).le,
      Real.mul_rpow hr_pos.le hts, ← Real.exp_mul, mul_comm x β_tilde]
  have hr_le : r ^ β_tilde / r ^ (1 / r) ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hr_pos _)).mpr (Real.rpow_le_rpow_of_exponent_le hr hβ.2)
  have hexp_comb : Real.exp ((γ - 1 / r) * x) * Real.exp (β_tilde * x) =
      Real.exp ((γ + β_tilde - 1 / r) * x) := by rw [← Real.exp_add]; congr 1; ring
  refine (mul_le_mul_of_nonneg_left h_interp (by positivity)).trans ?_
  rw [show Real.exp ((γ - 1 / r) * x) / (r ^ (1 / r) * Real.Gamma γ) * Real.exp (-s * Real.exp x) *
      (r ^ β_tilde * (t - s) ^ β_tilde * Real.exp (β_tilde * x)) =
      (r ^ β_tilde / r ^ (1 / r)) * ((Real.Gamma γ)⁻¹ * Real.exp (-s * Real.exp x) *
        Real.exp ((γ + β_tilde - 1 / r) * x) * (t - s) ^ β_tilde) by
    rw [← hexp_comb]; field_simp [hG.ne', (Real.rpow_pos_of_pos hr_pos _).ne']]
  exact mul_le_of_le_one_left (by positivity) hr_le

/-- Grid-node $L^r(s, t)$ membership and interpolated upper bound for
`u ↦ sincFracIntegrand γ u (ℓ * h)`. -/
theorem eLpNorm_sincFracIntegrand_Ioo_le {γ h r s t β_tilde : ℝ}
    (hγ : 0 < γ) (hr : 1 ≤ r) (hs : s ∈ Icc 0 t) (hβ : β_tilde ∈ Icc 0 (1 / r)) (ℓ : ℤ) :
    MemLp (fun u ↦ sincFracIntegrand γ u (ℓ * h)) (ENNReal.ofReal r)
        (volume.restrict (Ioo s t)) ∧
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (ℓ * h)) (ENNReal.ofReal r)
        (volume.restrict (Ioo s t))).toReal ≤
        (Real.Gamma γ)⁻¹ * Real.exp (-s * Real.exp (ℓ * h)) *
          Real.exp ((γ + β_tilde - 1 / r) * (ℓ * h)) * (t - s) ^ β_tilde :=
  ⟨memLp_sincFracIntegrand_Ioo γ (ℓ * h) (ENNReal.ofReal r) s t,
    eLpNorm_sincFracIntegrand_Ioo_le_of_point hγ hr hs hβ (ℓ * h)⟩

private lemma summable_exp_neg_nat {α h : ℝ} (hα : 0 < α) (hh : 0 < h) :
    Summable (fun n : ℕ ↦ Real.exp (-α * ((n : ℝ) * h))) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hα hh)))).congr fun n ↦ by
      rw [← Real.exp_nat_mul]; congr 1; ring

private lemma tsum_exp_tail_le_div {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (M : ℕ) :
    h * ∑' n : ℕ, Real.exp (-α * ((M + 1 + n : ℕ) : ℝ) * h) ≤
      (1 / α) * Real.exp (-α * (M : ℝ) * h) := by
  rw [← tsum_mul_left]
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  have hstep : ∀ n : ℕ, h * Real.exp (-α * ((M + 1 + n : ℕ) : ℝ) * h) ≤
      (Real.exp (-α * ((M + n : ℕ) : ℝ) * h) -
        Real.exp (-α * ((M + 1 + n : ℕ) : ℝ) * h)) / α := fun n ↦ by
    have hexp_h : α * h ≤ Real.exp (α * h) - 1 := by linarith [Real.add_one_le_exp (α * h)]
    have hmul := mul_le_mul_of_nonneg_right hexp_h
      (div_nonneg (Real.exp_pos (-α * ((M + 1 + n : ℕ) : ℝ) * h)).le hα.le)
    refine (le_of_eq (by field_simp [hα.ne'])).trans (hmul.trans_eq ?_)
    rw [← mul_div_assoc, sub_mul, one_mul, ← Real.exp_add]
    congr 2; congr 1; push_cast; ring
  refine (Finset.sum_le_sum fun n _ ↦ hstep n).trans ?_
  have htel : ∑ n ∈ Finset.range N,
      (Real.exp (-α * ((M + n : ℕ) : ℝ) * h) -
        Real.exp (-α * ((M + 1 + n : ℕ) : ℝ) * h)) / α =
      (Real.exp (-α * (M : ℝ) * h) - Real.exp (-α * ((M + N : ℕ) : ℝ) * h)) / α := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih,
        show ((M + (m + 1) : ℕ) : ℝ) = ((M + 1 + m : ℕ) : ℝ) by push_cast; ring]; ring
  rw [htel, sub_div, one_div_mul_eq_div]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hα.le)

private lemma summable_and_mul_tsum_le_of_exp_tail {a : ℕ → ℝ} {K α h : ℝ} (M : ℕ)
    (ha_nn : ∀ n, 0 ≤ a n) (hK : 0 ≤ K) (hα : 0 < α) (hh : 0 < h)
    (h_pt : ∀ n : ℕ, a n ≤ K * Real.exp (-α * ((M + 1 + n : ℕ) : ℝ) * h)) :
    Summable a ∧ h * ∑' n : ℕ, a n ≤ (K / α) * Real.exp (-α * (M : ℝ) * h) := by
  have hmaj : Summable (fun n : ℕ ↦ Real.exp (-α * ((M + 1 + n : ℕ) : ℝ) * h)) :=
    ((summable_exp_neg_nat hα hh).mul_left (Real.exp (-α * ((M + 1 : ℕ) : ℝ) * h))).congr
      fun n ↦ by rw [← Real.exp_add]; congr 1; push_cast; ring
  have hsum := Summable.of_nonneg_of_le ha_nn h_pt (hmaj.mul_left K)
  refine ⟨hsum, ?_⟩
  have hle := mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum h_pt hsum (hmaj.mul_left K)) hh.le
  rw [tsum_mul_left, mul_left_comm h] at hle
  exact hle.trans
    ((mul_le_mul_of_nonneg_left (tsum_exp_tail_le_div hα hh M) hK).trans_eq (by ring))

/-- **Negative-tail $L^r(s, t)$ bound**: for $\gamma, h > 0$, $1 \le r$, $s \in [0, t]$, and
$M_- \in \mathbb{N}$, $h \sum_{n = 0}^\infty \|g_\gamma(\cdot, -(M_- + 1 + n) h)\|_{L^r(s, t)} \le
\Gamma(\gamma + 1)^{-1} e^{-\gamma M_- h} (t - s)^{1 / r}$. -/
theorem sinc_tail_neg_eLpNorm_le {γ h r s t : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    (hr : 1 ≤ r) (hs : s ∈ Icc 0 t) (M_neg : ℕ) :
    Summable (fun n : ℕ ↦
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (-((M_neg + 1 + n : ℕ) : ℝ) * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal) ∧
    h * ∑' n : ℕ,
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (-((M_neg + 1 + n : ℕ) : ℝ) * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤
      (Real.Gamma (γ + 1))⁻¹ * Real.exp (-γ * (M_neg : ℝ) * h) * (t - s) ^ (1 / r) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hβ : (1 / r : ℝ) ∈ Icc 0 (1 / r) := ⟨by positivity, le_rfl⟩
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hts_nn : 0 ≤ (t - s) ^ (1 / r) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
  have hres := summable_and_mul_tsum_le_of_exp_tail (K := (Real.Gamma γ)⁻¹ * (t - s) ^ (1 / r))
    M_neg (fun _ ↦ ENNReal.toReal_nonneg) (mul_nonneg (inv_nonneg.mpr hG.le) hts_nn) hγ hh
    fun n ↦ by
      set x : ℝ := -((M_neg + 1 + n : ℕ) : ℝ) * h
      have hb := eLpNorm_sincFracIntegrand_Ioo_le_of_point hγ hr hs hβ x
      have hs_exp : Real.exp (-s * Real.exp x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1, Real.exp_pos x])
      refine hb.trans ?_
      rw [show Real.exp ((γ + 1 / r - 1 / r) * x) =
        Real.exp (-γ * ((M_neg + 1 + n : ℕ) : ℝ) * h) by dsimp [x]; congr 1; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs_exp (by positivity)) (Real.exp_pos _).le)
        hts_nn).trans_eq (by ring)
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  rw [Real.Gamma_add_one hγ.ne']; field_simp [hγ.ne', hG.ne']

/-- **Positive-tail $L^r(s, t)$ bound on $(0, t]$**: for $\gamma, h > 0$, $1 \le r$,
$s \in (0, t]$, $\widetilde{\beta} \in [0, 1 / r]$,
$\varepsilon > \max(0, \gamma + \widetilde{\beta} - 1 / r)$, and $M_+ \in \mathbb{N}$. -/
theorem sinc_tail_pos_eLpNorm_le_of_pos {γ h r s t β_tilde ε : ℝ}
    (hγ : 0 < γ) (hh : 0 < h) (hr : 1 ≤ r) (hs : s ∈ Ioc 0 t)
    (hβ : β_tilde ∈ Icc 0 (1 / r)) (hε : max 0 (γ + β_tilde - 1 / r) < ε) (M_pos : ℕ) :
    Summable (fun n : ℕ ↦
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (((M_pos + 1 + n : ℕ) : ℝ) * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal) ∧
    h * ∑' n : ℕ,
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (((M_pos + 1 + n : ℕ) : ℝ) * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤
      (ε ^ ε * Real.exp (-ε) / ((1 / r - γ - β_tilde + ε) * Real.Gamma γ)) *
        Real.exp (-(1 / r - γ - β_tilde + ε) * (M_pos : ℝ) * h) *
        s ^ (-ε) * (t - s) ^ β_tilde := by
  have hε_pos : 0 < ε := (le_max_left 0 _).trans_lt hε
  set α : ℝ := 1 / r - γ - β_tilde + ε
  have hα : 0 < α := by dsimp [α]; linarith [(le_max_right 0 _).trans_lt hε]
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  set K : ℝ := (Real.Gamma γ)⁻¹ * (ε ^ ε * Real.exp (-ε) * s ^ (-ε)) * (t - s) ^ β_tilde
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _)))
    (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hres := summable_and_mul_tsum_le_of_exp_tail (K := K) M_pos
    (fun _ ↦ ENNReal.toReal_nonneg) hK hα hh fun n ↦ by
      set x : ℝ := ((M_pos + 1 + n : ℕ) : ℝ) * h
      have hb := eLpNorm_sincFracIntegrand_Ioo_le_of_point hγ hr ⟨hs.1.le, hs.2⟩ hβ x
      have hsplit : Real.exp (-s * Real.exp x) * Real.exp ((γ + β_tilde - 1 / r) * x) =
          Real.exp (-s * Real.exp x + ε * x) * Real.exp (-α * x) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [α]; ring
      refine hb.trans ?_
      rw [mul_assoc (Real.Gamma γ)⁻¹, hsplit]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (exp_neg_mul_exp_add_mul_le hs.1 hε_pos x)
          (Real.exp_pos _).le) (by positivity))
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans_eq ?_
      rw [show -α * x = -α * ((M_pos + 1 + n : ℕ) : ℝ) * h by dsimp [x]; ring]
      dsimp [K]; ring
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  dsimp [K, α]; field_simp [hα.ne', hG.ne']

/-- **Positive-tail $L^r(s, t)$ bound on $[0, t]$ for $\gamma \in (0, 1)$**: for
$\gamma \in (0, 1)$, $h > 0$, $r \in [1, \gamma^{-1})$, $\beta \in [0, 1 / r - \gamma)$,
$s \in [0, t]$, and $M_+ \in \mathbb{N}$. -/
theorem sinc_tail_pos_eLpNorm_le {γ h r s t β : ℝ}
    (hγ : γ ∈ Ioo 0 1) (hh : 0 < h) (hr : r ∈ Ico 1 γ⁻¹)
    (hβ : β ∈ Ico 0 (1 / r - γ)) (hs : s ∈ Icc 0 t) (M_pos : ℕ) :
    Summable (fun n : ℕ ↦
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (((M_pos + 1 + n : ℕ) : ℝ) * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal) ∧
    h * ∑' n : ℕ,
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (((M_pos + 1 + n : ℕ) : ℝ) * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤
      (Real.exp (-s * Real.exp ((M_pos : ℝ) * h)) / ((1 / r - γ - β) * Real.Gamma γ)) *
        Real.exp (-(1 / r - γ - β) * (M_pos : ℝ) * h) * (t - s) ^ β := by
  set α : ℝ := 1 / r - γ - β
  have hα : 0 < α := sub_pos.mpr hβ.2
  have hβ_Icc : β ∈ Icc 0 (1 / r) := ⟨hβ.1, by linarith [hγ.1, hβ.2]⟩
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ.1
  set K : ℝ := (Real.Gamma γ)⁻¹ * Real.exp (-s * Real.exp ((M_pos : ℝ) * h)) * (t - s) ^ β
  have hK : 0 ≤ K := mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hres := summable_and_mul_tsum_le_of_exp_tail (K := K) M_pos
    (fun _ ↦ ENNReal.toReal_nonneg) hK hα hh fun n ↦ by
      set x : ℝ := ((M_pos + 1 + n : ℕ) : ℝ) * h
      have hb := eLpNorm_sincFracIntegrand_Ioo_le_of_point hγ.1 hr.1 hs hβ_Icc x
      have hx_ge : (M_pos : ℝ) * h ≤ x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M_pos ≤ M_pos + 1 + n)) hh.le
      have hs_exp : Real.exp (-s * Real.exp x) ≤ Real.exp (-s * Real.exp ((M_pos : ℝ) * h)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1, Real.exp_le_exp.mpr hx_ge])
      refine hb.trans ?_
      rw [show Real.exp ((γ + β - 1 / r) * x) = Real.exp (-α * x) by congr 1; dsimp [α]; ring]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs_exp (by positivity)) (Real.exp_pos _).le)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans_eq ?_
      rw [show -α * x = -α * ((M_pos + 1 + n : ℕ) : ℝ) * h by dsimp [x]; ring]
      dsimp [K]; ring
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  dsimp [K, α]; field_simp [hα.ne', hG.ne']

/-- **Absolute $L^r(s, t)$ summability on $(0, t]$**: for $\gamma, h > 0$, $1 \le r$, and
$s \in (0, t]$, `ℓ ↦ ‖g_γ(·, ℓ h)‖_{L^r(s, t)}` is summable over $\mathbb{Z}$. -/
theorem summable_eLpNorm_sincFracIntegrand_Ioc {γ h r s t : ℝ}
    (hγ : 0 < γ) (hh : 0 < h) (hr : 1 ≤ r) (hs : s ∈ Ioc 0 t) :
    Summable (fun ℓ : ℤ ↦
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (ℓ * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal) := by
  have hε_gt : max 0 (γ + 1 / r - 1 / r) < γ + 1 := max_lt (by linarith) (by linarith)
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · exact (sinc_tail_pos_eLpNorm_le_of_pos hγ hh hr hs
      (β_tilde := 1 / r) ⟨by positivity, le_rfl⟩ (ε := γ + 1) hε_gt 0).1.congr fun n ↦ by
      congr 2; ext u; congr 1; push_cast; ring
  · exact (sinc_tail_neg_eLpNorm_le hγ hh hr ⟨hs.1.le, hs.2⟩ 0).1.congr fun n ↦ by
      congr 2; ext u; congr 1; push_cast; ring

/-- **Absolute $L^r(s, t)$ summability on $[0, t]$ for $\gamma \in (0, 1)$**: for
$\gamma \in (0, 1)$, $h > 0$, $r \in [1, \gamma^{-1})$, and $s \in [0, t]$,
`ℓ ↦ ‖g_γ(·, ℓ h)‖_{L^r(s, t)}` is summable over $\mathbb{Z}$. -/
theorem summable_eLpNorm_sincFracIntegrand_Icc {γ h r s t : ℝ}
    (hγ : γ ∈ Ioo 0 1) (hh : 0 < h) (hr : r ∈ Ico 1 γ⁻¹) (hs : s ∈ Icc 0 t) :
    Summable (fun ℓ : ℤ ↦
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (ℓ * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
  have h1r : 0 < 1 / r - γ :=
    sub_pos.mpr ((one_div r).symm ▸ (lt_inv_comm₀ hr_pos hγ.1).mp hr.2)
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · exact (sinc_tail_pos_eLpNorm_le hγ hh hr (β := 0) ⟨le_rfl, h1r⟩ hs 0).1.congr fun n ↦ by
      congr 2; ext u; congr 1; push_cast; ring
  · exact (sinc_tail_neg_eLpNorm_le hγ.1 hh hr.1 hs 0).1.congr fun n ↦ by
      congr 2; ext u; congr 1; push_cast; ring

/-- Specialization of `summable_eLpNorm_sincFracIntegrand_Icc` to $s = 0$ on $L^r(0, t)$. -/
theorem summable_eLpNorm_sincFracIntegrand_zero {γ h r t : ℝ}
    (hγ : γ ∈ Ioo 0 1) (hh : 0 < h) (ht : 0 < t) (hr : r ∈ Ico 1 γ⁻¹) :
    Summable (fun ℓ : ℤ ↦
      (eLpNorm (fun u ↦ sincFracIntegrand γ u (ℓ * h))
        (ENNReal.ofReal r) (volume.restrict (Ioo 0 t))).toReal) :=
  summable_eLpNorm_sincFracIntegrand_Icc hγ hh hr ⟨le_rfl, ht.le⟩

end Papers.arxiv_2609_17472

end
