module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu Thi Hue, Bao Quoc Tang, Do Duc Thuan,
   "Two-sided estimates of Lyapunov exponents for Milstein schemes of non-autonomous stochastic
   differential equations", arXiv:2608.09756v1, https://arxiv.org/abs/2608.09756v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_09756/README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2608_09756.NonlinearPMoment

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Nonlinear Conditional-Dependence Counterexample and Section 5 Benchmarks

Complete formalization under standard Lean axioms of the Section 4 conditional-dependence
counterexample on canonical filtered Wiener space, the Section 5 nonlinear non-autonomous
simulation benchmark and joint intended-domain non-vacuity witness, and the nonlinear
stabilization-by-noise benchmark, following Hue, Tang, and Thuan (`arXiv:2608.09756v1`).

## Main declarations

* `Papers.arxiv_2608_09756.counterexampleDiffusion`,
  `Papers.arxiv_2608_09756.satisfiesAssumptionF_counterexampleDiffusion`,
  `Papers.arxiv_2608_09756.exists_nonlinearN_not_indep_and_integral_prod_ne`: genuine filtered
  Wiener-space (`stdWienerInfinitePi`, `gluedWienerProcess`) counterexample satisfying all standing
  assumptions (`HasFiniteDriftLyapunov`, `SatisfiesDriftBound`, `SatisfiesAssumptionF`, `x₀ ≠ 0`)
  where `nonlinearN ... 0` and `nonlinearN ... 1` have strictly positive covariance (hence fail
  `IndepFun`) and unconditional product $p$-moment factorization fails with strict inequality for
  every $p \in (0, 1)$ and sufficiently small $h > 0$.
* `Papers.arxiv_2608_09756.nonlinearSimDrift`,
  `Papers.arxiv_2608_09756.nonlinearSimDiffusion`,
  `Papers.arxiv_2608_09756.satisfiesDriftBound_nonlinearSimDrift`,
  `Papers.arxiv_2608_09756.tendsto_time_avg_nonlinearSimDrift`,
  `Papers.arxiv_2608_09756.satisfiesAssumptionF_nonlinearSimDiffusion`,
  `Papers.arxiv_2608_09756.joint_intended_domain_nonvacuity_nonlinear`: Section 5 nonlinear
  simulation model ($a(t) = 3 + \sin^2 t$,
  $f(t, x) = \alpha \frac{(2+t^2)(1+x^2)x}{(1+t^2)(2+x^2)}$) and simultaneous non-vacuity
  instantiation of `thm3_nonlinear_as_lyapunov_bounds` and
  `thm4_nonlinear_pmoment_lyapunov_bounds` on canonical filtered Wiener space.
* `Papers.arxiv_2608_09756.nonlinearStabilizationDiffusion`,
  `Papers.arxiv_2608_09756.satisfiesAssumptionF_nonlinearStabilizationDiffusion`,
  `Papers.arxiv_2608_09756.nonlinearStabilization_benchmark`: genuinely nonlinear non-autonomous
  diffusion stabilizing the unstable deterministic drift $a(t) = 3 + \sin^2 t$ almost surely via
  `thm3_nonlinear_as_lyapunov_bounds`.

## Source correspondence

* Section 1 (`HTT_ArXiv.tex`, line 316) and Section 5 (`\label{sec:num}`, `HTT_ArXiv.tex`, lines
  1940–1950): `nonlinearSimDrift`, `nonlinearSimDiffusion`, `satisfiesDriftBound_nonlinearSimDrift`,
  `tendsto_time_avg_nonlinearSimDrift`, `satisfiesAssumptionF_nonlinearSimDiffusion`,
  `joint_intended_domain_nonvacuity_nonlinear`, `nonlinearStabilizationDiffusion`,
  `nonlinearStabilization_benchmark`.
* Section 4 (`HTT_ArXiv.tex`, lines 1478, 1534, 1547, 1624–1627):
  `counterexampleDiffusion`, `exists_nonlinearN_not_indep_and_integral_prod_ne`.

## Formalization Notes

* In Section 4 (`HTT_ArXiv.tex`, lines 1478, 1534, 1547, 1624–1627), the proofs invoke independent
  Kolmogorov SLLN and unconditional product expectation
  $\mathbb{E}|X_h(t_n)|^p = |x_0|^p \prod_{k=0}^{n-1} \mathbb{E}[((1+\Delta A_k)^2 +
  \mathcal{N}_k)^{p/2}]$ on the state-dependent steps $\mathcal{N}_k$. Theorem
  `exists_nonlinearN_not_indep_and_integral_prod_ne` refutes both unconditional properties on
  canonical Wiener space under all standing hypotheses; conditioning on $\mathcal{G}_k =
  \mathcal{F}_{kh}$ in `NonlinearLyapunov.lean` and `NonlinearPMoment.lean` repairs the proofs
  without altering Theorems 1.3 or 1.4. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2608_09756

/-! ### 1. Filtered Wiener-Space Counterexample to Unconditional Step Independence -/

section ConditionalDependenceCounterexample

/-- Smooth autonomous nonlinear diffusion $f(t, x) = \frac{(1 + 2x^2) x}{1 + x^2}$ satisfying
standing assumption `(F)` with $\gamma_* = 0$, $f_* = 1$, $f^* = 2$, and $g^* = 2$. -/
def counterexampleDiffusion (_t x : ℝ) : ℝ :=
  (1 + 2 * x ^ 2) * x / (1 + x ^ 2)

theorem counterexampleDiffusion_def (t x : ℝ) :
    counterexampleDiffusion t x = (1 + 2 * x ^ 2) * x / (1 + x ^ 2) := rfl

@[simp, grind =]
theorem counterexampleDiffusion_apply (t x : ℝ) :
    counterexampleDiffusion t x = (1 + 2 * x ^ 2) * x / (1 + x ^ 2) := rfl

private lemma hasDerivAt_counterexampleDiffusion (t x : ℝ) :
    HasDerivAt (counterexampleDiffusion t)
      ((1 + 5 * x ^ 2 + 2 * x ^ 4) / (1 + x ^ 2) ^ 2) x := by
  have h1x2 : 0 < 1 + x ^ 2 := by positivity
  have heq : counterexampleDiffusion t = fun y : ℝ ↦ 2 * y - y / (1 + y ^ 2) := by
    ext y
    have hy : (1 + y ^ 2) ≠ 0 := by positivity
    rw [counterexampleDiffusion_apply]
    field_simp [hy]; ring
  rw [heq]
  have hd_lin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hd_den : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have hd_quo : HasDerivAt (fun y : ℝ ↦ y / (1 + y ^ 2))
      ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
    (hasDerivAt_id x).div hd_den h1x2.ne'
  refine (hd_lin.sub hd_quo).congr_deriv ?_
  field_simp [h1x2.ne']; ring

/-- `counterexampleDiffusion` satisfies standing assumption `(F)` with $\gamma_* = 0$, $f_* = 1$,
$f^* = 2$, and $g^* = 2$. -/
theorem satisfiesAssumptionF_counterexampleDiffusion :
    SatisfiesAssumptionF counterexampleDiffusion 0 1 2 2 := by
  refine ⟨fun t x ↦ (hasDerivAt_counterexampleDiffusion t x).differentiableAt, zero_lt_one,
    fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  · have h1x2 : 0 < 1 + x ^ 2 := by positivity
    have hdiv : counterexampleDiffusion t x / x = (1 + 2 * x ^ 2) / (1 + x ^ 2) := by
      rw [counterexampleDiffusion_apply]; field_simp [hx, h1x2.ne']
    rw [hdiv]
    exact ⟨(le_div_iff₀ h1x2).mpr (by nlinarith [sq_nonneg x]),
      (div_le_iff₀ h1x2).mpr (by nlinarith [sq_nonneg x])⟩
  · have h1x2 : 0 < 1 + x ^ 2 := by positivity
    have h12x2 : 0 < 1 + 2 * x ^ 2 := by positivity
    rw [(hasDerivAt_counterexampleDiffusion t x).deriv, counterexampleDiffusion_apply]
    have hel : x * ((1 + 5 * x ^ 2 + 2 * x ^ 4) / (1 + x ^ 2) ^ 2) /
          ((1 + 2 * x ^ 2) * x / (1 + x ^ 2)) =
        (1 + 5 * x ^ 2 + 2 * x ^ 4) / ((1 + x ^ 2) * (1 + 2 * x ^ 2)) := by
      field_simp [hx, h1x2.ne', h12x2.ne']
    rw [hel]
    have hden_pos : 0 < (1 + x ^ 2) * (1 + 2 * x ^ 2) := mul_pos h1x2 h12x2
    have hmax : max (1 / 2 : ℝ) (2 / (3 + 2 * (0 : ℝ))) = 2 / 3 := by norm_num
    rw [hmax]
    exact ⟨(div_le_div_iff₀ zero_lt_three hden_pos).mpr
        (by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]),
      (div_le_iff₀ hden_pos).mpr (by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)])⟩

private def ceG1 (s : ℝ) : ℝ := (1 + 2 * s) / (1 + s)

private def ceG2 (s : ℝ) : ℝ := (1 + 2 * s) * (1 + 5 * s + 2 * s ^ 2) / (1 + s) ^ 3

private lemma ceG1_and_ceG2_props {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    let d1 := ceG1 s₂ - ceG1 s₁
    let d2 := ceG2 s₂ - ceG2 s₁
    (1 ≤ ceG1 s₁ ∧ ceG1 s₁ ≤ 2) ∧ (1 ≤ ceG2 s₁ ∧ ceG2 s₁ ≤ 4) ∧
      0 < d1 ∧ 0 ≤ d2 ∧ d2 ≤ 10 * d1 := by
  dsimp only
  have u1 : 0 < 1 + s₁ := by linarith
  have u2 : 0 < 1 + s₂ := by linarith
  have hg1_b : 1 ≤ ceG1 s₁ ∧ ceG1 s₁ ≤ 2 := by
    dsimp only [ceG1]
    exact ⟨(le_div_iff₀ u1).mpr (by linarith), (div_le_iff₀ u1).mpr (by linarith)⟩
  have hg2_b : 1 ≤ ceG2 s₁ ∧ ceG2 s₁ ≤ 4 := by
    dsimp only [ceG2]
    exact ⟨(le_div_iff₀ (pow_pos u1 3)).mpr (by nlinarith [sq_nonneg s₁]),
      (div_le_iff₀ (pow_pos u1 3)).mpr (by nlinarith [sq_nonneg s₁, pow_nonneg hs₁ 3])⟩
  have hd1_eq : ceG1 s₂ - ceG1 s₁ = (s₂ - s₁) / ((1 + s₁) * (1 + s₂)) := by
    dsimp only [ceG1]; field_simp [u1.ne', u2.ne']; ring
  have hd1_pos : 0 < ceG1 s₂ - ceG1 s₁ := by
    rw [hd1_eq]; exact div_pos (by linarith) (mul_pos u1 u2)
  have hd2_id : ceG2 s₁ = 4 - 5 / (1 + s₁) ^ 2 + 2 / (1 + s₁) ^ 3 := by
    dsimp only [ceG2]; field_simp [u1.ne']; ring
  have hd2_id2 : ceG2 s₂ = 4 - 5 / (1 + s₂) ^ 2 + 2 / (1 + s₂) ^ 3 := by
    dsimp only [ceG2]; field_simp [u2.ne']; ring
  have hd2_eq : ceG2 s₂ - ceG2 s₁ =
      (s₂ - s₁) * (5 * (1 + s₁) * (1 + s₂) * (2 + s₁ + s₂) -
        2 * ((1 + s₁) ^ 2 + (1 + s₁) * (1 + s₂) + (1 + s₂) ^ 2)) /
        ((1 + s₁) ^ 3 * (1 + s₂) ^ 3) := by
    rw [hd2_id, hd2_id2]; field_simp [u1.ne', u2.ne']; ring
  have hnum_nn : 0 ≤ 5 * (1 + s₁) * (1 + s₂) * (2 + s₁ + s₂) -
      2 * ((1 + s₁) ^ 2 + (1 + s₁) * (1 + s₂) + (1 + s₂) ^ 2) := by
    nlinarith [sq_nonneg s₁, sq_nonneg s₂, mul_nonneg hs₁ (hs₁.trans hlt.le)]
  have hnum_le : 5 * (1 + s₁) * (1 + s₂) * (2 + s₁ + s₂) -
      2 * ((1 + s₁) ^ 2 + (1 + s₁) * (1 + s₂) + (1 + s₂) ^ 2) ≤
      10 * (1 + s₁) ^ 2 * (1 + s₂) ^ 2 := by
    have hp1 : 0 ≤ (1 + s₁) * (1 + s₂) := mul_nonneg u1.le u2.le
    have hlin : 2 + s₁ + s₂ ≤ 2 * (1 + s₁) * (1 + s₂) := by
      nlinarith [mul_nonneg hs₁ (hs₁.trans hlt.le)]
    have hmul := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 5 * (1 + s₁) * (1 + s₂) by positivity)
    have hsq_sum : 0 ≤ (1 + s₁) ^ 2 + (1 + s₁) * (1 + s₂) + (1 + s₂) ^ 2 := by positivity
    nlinarith
  have hd2_nn : 0 ≤ ceG2 s₂ - ceG2 s₁ := by
    rw [hd2_eq]; exact div_nonneg (mul_nonneg (by linarith) hnum_nn) (by positivity)
  have hd2_le : ceG2 s₂ - ceG2 s₁ ≤ 10 * (ceG1 s₂ - ceG1 s₁) := by
    rw [hd2_eq, hd1_eq]
    have hden3 : 0 < (1 + s₁) ^ 3 * (1 + s₂) ^ 3 := by positivity
    calc (s₂ - s₁) * (5 * (1 + s₁) * (1 + s₂) * (2 + s₁ + s₂) -
            2 * ((1 + s₁) ^ 2 + (1 + s₁) * (1 + s₂) + (1 + s₂) ^ 2)) /
            ((1 + s₁) ^ 3 * (1 + s₂) ^ 3)
        ≤ (s₂ - s₁) * (10 * (1 + s₁) ^ 2 * (1 + s₂) ^ 2) /
            ((1 + s₁) ^ 3 * (1 + s₂) ^ 3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by linarith)) hden3.le
      _ = 10 * ((s₂ - s₁) / ((1 + s₁) * (1 + s₂))) := by
          field_simp [u1.ne', u2.ne']
  exact ⟨hg1_b, hg2_b, hd1_pos, hd2_nn, hd2_le⟩

private lemma ceStep_ge_quarter {s h : ℝ} (hs : 0 ≤ s) (hh : h ≤ 1 / 8) (w : ℝ) :
    (1 / 4 : ℝ) ≤ 1 + nonlinearStepNoise h ((ceG1 s, ceG2 s), w) := by
  have u : 0 < 1 + s := by linarith
  have hg2_pos : 0 < ceG2 s := by
    dsimp only [ceG2]; exact div_pos (by positivity) (pow_pos u 3)
  have hg2_le4 : ceG2 s ≤ 4 := by
    dsimp only [ceG2]
    exact (div_le_iff₀ (pow_pos u 3)).mpr (by nlinarith [sq_nonneg s, pow_nonneg hs 3])
  have hratio : ceG1 s ^ 2 ≤ ceG2 s := by
    dsimp only [ceG1, ceG2]
    rw [div_pow, le_div_iff₀ (pow_pos u 3)]
    have hmul : (1 + 2 * s) ^ 2 / (1 + s) ^ 2 * (1 + s) ^ 3 = (1 + 2 * s) ^ 2 * (1 + s) := by
      field_simp [u.ne']
    rw [hmul]; nlinarith [sq_nonneg s]
  have hsq_id : 1 + nonlinearStepNoise h ((ceG1 s, ceG2 s), w) =
      (1 / 2 : ℝ) * ceG2 s * (w + ceG1 s / ceG2 s) ^ 2 +
        (1 - ceG1 s ^ 2 / (2 * ceG2 s) - (1 / 2 : ℝ) * ceG2 s * h) := by
    rw [nonlinearStepNoise_def]; field_simp [hg2_pos.ne']; ring
  have hq_le : ceG1 s ^ 2 / (2 * ceG2 s) ≤ 1 / 2 :=
    (div_le_div_iff₀ (mul_pos two_pos hg2_pos) two_pos).mpr (by linarith)
  have hnn : 0 ≤ (1 / 2 : ℝ) * ceG2 s * (w + ceG1 s / ceG2 s) ^ 2 := by positivity
  rw [hsq_id]; nlinarith

private lemma rpow_sub_le_deriv {y₁ y₂ p : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 ≤ y₂)
    (hp : p ∈ Set.Ioo 0 1) :
    y₂ ^ p - y₁ ^ p ≤ p * y₁ ^ (p - 1) * (y₂ - y₁) := by
  have ht_nn : 0 ≤ y₂ / y₁ := div_nonneg hy₂ hy₁.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hp.1.le (by linarith [hp.2] : 0 ≤ 1 - p)
    ht_nn zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  have hmul := mul_le_mul_of_nonneg_right hamgm (Real.rpow_nonneg hy₁.le p)
  have hlhs : (y₂ / y₁) ^ p * y₁ ^ p = y₂ ^ p := by
    rw [← Real.mul_rpow ht_nn hy₁.le, div_mul_cancel₀ _ hy₁.ne']
  have hy_p : y₁ ^ (p - 1) * y₁ = y₁ ^ p := by
    nth_rw 2 [← Real.rpow_one y₁]
    rw [← Real.rpow_add hy₁, sub_add_cancel]
  have hrhs : (p * (y₂ / y₁) + (1 - p)) * y₁ ^ p = y₁ ^ p + p * y₁ ^ (p - 1) * (y₂ - y₁) := by
    rw [← hy_p]
    calc (p * (y₂ / y₁) + (1 - p)) * (y₁ ^ (p - 1) * y₁)
        = p * y₁ ^ (p - 1) * ((y₂ / y₁) * y₁) + (1 - p) * (y₁ ^ (p - 1) * y₁) := by ring
      _ = p * y₁ ^ (p - 1) * y₂ + (1 - p) * (y₁ ^ (p - 1) * y₁) := by
          rw [div_mul_cancel₀ _ hy₁.ne']
      _ = (y₁ ^ (p - 1) * y₁) + p * y₁ ^ (p - 1) * (y₂ - y₁) := by ring
  linarith

private lemma abs_rpow_neg_linear_approx_le {z p : ℝ} (hz : 1 / 4 ≤ z) (hp : p ∈ Set.Ioo 0 1) :
    |z ^ (p - 1) - (1 - (1 - p) * (z - 1))| ≤ 128 * (z - 1) ^ 2 := by
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith [hp.2]
  have hr1 : r < 1 := by dsimp only [r]; linarith [hp.1]
  let g : ℝ → ℝ := fun x ↦ x ^ (-r) - 1 + r * (x - 1)
  let g' : ℝ → ℝ := fun x ↦ (-r) * x ^ (-r - 1) + r
  let g'' : ℝ → ℝ := fun x ↦ (-r) * (-r - 1) * x ^ (-r - 2)
  have hs_conv : Convex ℝ (Set.Ici (1 / 4 : ℝ)) := convex_Ici _
  have h1_mem : (1 : ℝ) ∈ Set.Ici (1 / 4 : ℝ) := by norm_num
  have hd1 : ∀ x ∈ Set.Ici (1 / 4 : ℝ), HasDerivWithinAt g (g' x) (Set.Ici (1 / 4 : ℝ)) x :=
    fun x hx ↦ by
      have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
      have hd_a : HasDerivAt (fun y : ℝ ↦ y ^ (-r) - 1) (-r * x ^ (-r - 1)) x :=
        (Real.hasDerivAt_rpow_const (x := x) (p := -r) (Or.inl hx_pos.ne')).sub_const 1
      have hd_b : HasDerivAt (fun y : ℝ ↦ r * (y - 1)) (r * 1) x :=
        ((hasDerivAt_id' x).sub_const 1).const_mul r
      have hf_eq : (fun y : ℝ ↦ y ^ (-r) - 1) + (fun y : ℝ ↦ r * (y - 1)) = g := by
        ext y; simp [g]
      have hd_g : HasDerivAt g (g' x) x := by
        rw [← hf_eq]
        exact (hd_a.add hd_b).congr_deriv (by dsimp only [g']; ring)
      exact hd_g.hasDerivWithinAt
  have hd2 : ∀ x ∈ Set.Ici (1 / 4 : ℝ), HasDerivWithinAt g' (g'' x) (Set.Ici (1 / 4 : ℝ)) x :=
    fun x hx ↦ by
      have hx_pos : 0 < x := by linarith [Set.mem_Ici.mp hx]
      have hd := ((Real.hasDerivAt_rpow_const (x := x) (p := -r - 1)
        (Or.inl hx_pos.ne')).const_mul (-r)).add_const r
      have hd_g' : HasDerivAt g' (g'' x) x := hd.congr_deriv (by
        dsimp only [g'']
        have hexp : -r - 1 - 1 = -r - 2 := by ring
        rw [hexp]; ring)
      exact hd_g'.hasDerivWithinAt
  have hb2 : ∀ x ∈ Set.Ici (1 / 4 : ℝ), ‖g'' x‖ ≤ 128 := fun x hx ↦ by
    have hx_ge : (1 / 4 : ℝ) ≤ x := hx
    have hx_pos : 0 < x := by linarith
    have hcoeff : 0 < (-r) * (-r - 1) := by nlinarith
    have hcoeff_le : (-r) * (-r - 1) ≤ 2 := by nlinarith
    have hrpow_le : x ^ (-r - 2) ≤ 64 := by
      have h1 : x ^ (-r - 2) ≤ (1 / 4 : ℝ) ^ (-r - 2) := by
        have hexp : -r - 2 = -(r + 2) := by ring
        rw [hexp, Real.rpow_neg hx_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) hx_ge (by linarith))
      have h2 : (1 / 4 : ℝ) ^ (-r - 2) ≤ 64 := by
        have h4 : (1 / 4 : ℝ) ^ (-r - 2) = (4 : ℝ) ^ (r + 2) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_neg (by norm_num)]
          congr 1; ring
        rw [h4]
        calc (4 : ℝ) ^ (r + 2) ≤ (4 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 64 := by norm_num
      exact h1.trans h2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoeff.le (Real.rpow_nonneg hx_pos.le _))]
    nlinarith [Real.rpow_nonneg hx_pos.le (-r - 2)]
  have hs_sub : Set.uIcc 1 z ⊆ Set.Ici (1 / 4 : ℝ) :=
    fun x hx ↦ le_trans (le_min (by norm_num) hz) hx.1
  have h_uIcc_conv : Convex ℝ (Set.uIcc 1 z) := convex_uIcc 1 z
  have hg'1 : g' 1 = 0 := by simp [g']
  have hb1 : ∀ x ∈ Set.uIcc 1 z, ‖g' x‖ ≤ 128 * |z - 1| := fun x hx ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hd2 y (hs_sub hy)).mono hs_sub) (fun y hy ↦ hb2 y (hs_sub hy))
      h_uIcc_conv left_mem_uIcc hx
    rw [hg'1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hx_dist : |x - 1| ≤ |z - 1| := by
      rcases le_total 1 z with h1z | hz1
      · rw [Set.uIcc_of_le h1z] at hx
        rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
        linarith [hx.2]
      · rw [Set.uIcc_of_ge hz1] at hx
        rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]
        linarith [hx.1]
    exact hmv.trans (mul_le_mul_of_nonneg_left hx_dist (by norm_num))
  have hmv0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ (hd1 y (hs_sub hy)).mono hs_sub) hb1 h_uIcc_conv left_mem_uIcc right_mem_uIcc
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv0
  have hgoal_eq : z ^ (p - 1) - (1 - (1 - p) * (z - 1)) = g z := by
    dsimp only [g, r]
    have hexp : p - 1 = -(1 - p) := by ring
    rw [hexp]; ring
  rw [hgoal_eq]
  exact hmv0.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

private lemma integral_nonlinearStepNoise_bilinear (u d : ℝ × ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ w, nonlinearStepNoise h (u, w) * nonlinearStepNoise h (d, w)
        ∂gaussianReal 0 (Real.toNNReal h) =
      u.1 * d.1 * h + (1 / 2 : ℝ) * u.2 * d.2 * h ^ 2 := by
  set v := Real.toNNReal h
  have hpol : ∀ w, nonlinearStepNoise h (u, w) * nonlinearStepNoise h (d, w) =
      (1 / 4 : ℝ) * (nonlinearStepNoise h ((u.1 + d.1, u.2 + d.2), w) ^ 2 -
        nonlinearStepNoise h ((u.1 - d.1, u.2 - d.2), w) ^ 2) := fun w ↦ by
    simp only [nonlinearStepNoise_def]; ring
  simp_rw [hpol]
  rw [integral_const_mul, integral_sub (integrable_nonlinearStepNoise_pow v h _ 2)
    (integrable_nonlinearStepNoise_pow v h _ 2),
    (integral_nonlinearStepNoise_moments hh).2, (integral_nonlinearStepNoise_moments hh).2]
  ring

private lemma exists_poly_envelope_gaussian_bound :
    ∃ K_rem > (0 : ℝ), ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      Integrable (fun w : ℝ ↦ |w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2)
          (gaussianReal 0 (Real.toNNReal h)) ∧
        ∫ w, (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2)
            ∂gaussianReal 0 (Real.toNNReal h) ≤
          (K_rem / (128 * 384)) * h ^ (3 / 2 : ℝ) := by
  let c3 := (2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma 2 / Real.sqrt Real.pi
  let c4 := (2 : ℝ) ^ ((4 : ℝ) / 2) * Real.Gamma (((4 : ℝ) + 1) / 2) / Real.sqrt Real.pi
  let c5 := (2 : ℝ) ^ ((5 : ℝ) / 2) * Real.Gamma (((5 : ℝ) + 1) / 2) / Real.sqrt Real.pi
  let c6 := (2 : ℝ) ^ ((6 : ℝ) / 2) * Real.Gamma (((6 : ℝ) + 1) / 2) / Real.sqrt Real.pi
  have hc_nn : 0 ≤ c3 + c4 + c5 + c6 := by
    dsimp only [c3, c4, c5, c6]
    have h2 : 0 < Real.Gamma 2 := Real.Gamma_pos_of_pos (by norm_num)
    have h52 : 0 < Real.Gamma (((4 : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have h3 : 0 < Real.Gamma (((5 : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have h72 : 0 < Real.Gamma (((6 : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  let K_rem : ℝ := 128 * 384 * (1 + c3 + c4 + c5 + c6 + 10)
  have hK_pos : 0 < K_rem := by dsimp only [K_rem]; positivity
  refine ⟨K_rem, hK_pos, fun {h} hh_pos hh1 ↦ ?_⟩
  have hh0 : 0 ≤ h := hh_pos.le
  set v := Real.toNNReal h
  have hi_abs : ∀ m : ℕ, Integrable (fun w : ℝ ↦ |w| ^ m) (gaussianReal 0 v) := fun m ↦ by
    have hm_meas : Measurable (fun w : ℝ ↦ |w| ^ m) := by fun_prop
    have hdom : Integrable (fun w : ℝ ↦ 1 + w ^ (2 * m)) (gaussianReal 0 v) :=
      (integrable_const 1).add (TauCeti.integrable_pow_gaussianReal 0 v (2 * m))
    refine hdom.mono' hm_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg w) m)]
    rcases le_or_gt |w| 1 with hw1 | hw1
    · linarith [pow_le_one₀ (abs_nonneg w) hw1 (n := m), Even.pow_nonneg ⟨m, two_mul m⟩ w]
    · have h2m : |w| ^ m ≤ |w| ^ (2 * m) := pow_le_pow_right₀ hw1.le (by omega)
      have hev : |w| ^ (2 * m) = w ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      linarith
  have hi34 : Integrable (fun w : ℝ ↦ |w| ^ 3 + |w| ^ 4) (gaussianReal 0 v) :=
    (hi_abs 3).add (hi_abs 4)
  have hi345 : Integrable (fun w : ℝ ↦ |w| ^ 3 + |w| ^ 4 + |w| ^ 5) (gaussianReal 0 v) :=
    hi34.add (hi_abs 5)
  have hi3456 : Integrable (fun w : ℝ ↦ |w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6)
      (gaussianReal 0 v) := hi345.add (hi_abs 6)
  have hi_all : Integrable (fun w : ℝ ↦ |w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2)
      (gaussianReal 0 v) := hi3456.add (integrable_const (10 * h ^ 2))
  refine ⟨hi_all, ?_⟩
  have hsplit : ∫ w, (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2) ∂gaussianReal 0 v =
      (∫ w, |w| ^ 3 ∂gaussianReal 0 v) + (∫ w, |w| ^ 4 ∂gaussianReal 0 v) +
        (∫ w, |w| ^ 5 ∂gaussianReal 0 v) + (∫ w, |w| ^ 6 ∂gaussianReal 0 v) + 10 * h ^ 2 := by
    rw [integral_add hi3456 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_add hi345 (hi_abs 6), integral_add hi34 (hi_abs 5),
      integral_add (hi_abs 3) (hi_abs 4)]
  rw [hsplit]
  have hb3 : ∫ w, |w| ^ 3 ∂gaussianReal 0 v = c3 * h ^ (3 / 2 : ℝ) := by
    rw [show ∫ w, |w| ^ 3 ∂gaussianReal 0 v = ∫ w, |w - 0| ^ 3 ∂gaussianReal 0 v by simp,
      TauCeti.Probability.integral_abs_sub_pow_gaussianReal, Real.coe_toNNReal h hh0,
      show (((3 : ℕ) + 1 : ℝ) / 2) = (2 : ℝ) by norm_num,
      show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num, Real.mul_rpow zero_le_two hh0]
    dsimp only [c3]; ring
  have hh2_le : h ^ 2 ≤ h ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast h 2]
    exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh1 (by norm_num)
  have hb4 := (integral_abs_pow_gaussianReal_le_h_sq 4 (by omega) hh0 hh1).trans
    (mul_le_mul_of_nonneg_left hh2_le (by dsimp [c4]; positivity))
  have hb5 := (integral_abs_pow_gaussianReal_le_h_sq 5 (by omega) hh0 hh1).trans
    (mul_le_mul_of_nonneg_left hh2_le (by dsimp [c5]; positivity))
  have hb6 := (integral_abs_pow_gaussianReal_le_h_sq 6 (by omega) hh0 hh1).trans
    (mul_le_mul_of_nonneg_left hh2_le (by dsimp [c6]; positivity))
  rw [hb3, show K_rem / (128 * 384) = 1 + c3 + c4 + c5 + c6 + 10 by dsimp [K_rem]; ring]
  have hh32_nn : 0 ≤ h ^ (3 / 2 : ℝ) := Real.rpow_nonneg hh0 _
  dsimp only [c4, c5, c6] at hb4 hb5 hb6 ⊢
  linarith

private lemma ceStep_rpow_integrable {p h s : ℝ} (hp : p ∈ Set.Ioo 0 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hs : 0 ≤ s) :
    Integrable (fun w ↦ |1 + nonlinearStepNoise h ((ceG1 s, ceG2 s), w)| ^ p)
      (gaussianReal 0 (Real.toNNReal h)) := by
  set v := Real.toNNReal h
  have hm1 : Measurable (fun w : ℝ ↦ 1 + nonlinearStepNoise h ((ceG1 s, ceG2 s), w)) := by
    simp only [nonlinearStepNoise_def]; fun_prop
  have hm : Measurable (fun w : ℝ ↦ |1 + nonlinearStepNoise h ((ceG1 s, ceG2 s), w)| ^ p) :=
    (measurable_norm.comp hm1).pow_const p
  have hdom : Integrable (fun w : ℝ ↦ 5 * (1 + w ^ 2)) (gaussianReal 0 v) :=
    ((integrable_const (1 : ℝ)).add (TauCeti.integrable_pow_gaussianReal 0 v 2)).const_mul 5
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have u_pos : 0 < 1 + s := by linarith
  have hg1_nn : 0 ≤ ceG1 s := by dsimp [ceG1]; positivity
  have hg1_le2 : ceG1 s ≤ 2 := (div_le_iff₀ u_pos).mpr (by linarith)
  have hg2_nn : 0 ≤ ceG2 s := by dsimp [ceG2]; positivity
  have hg2_le4 : ceG2 s ≤ 4 :=
    (div_le_iff₀ (pow_pos u_pos 3)).mpr (by nlinarith [sq_nonneg s, pow_nonneg hs 3])
  set z := |1 + nonlinearStepNoise h ((ceG1 s, ceG2 s), w)|
  have hz_rpow : z ^ p ≤ 1 + z := by
    rcases le_or_gt z 1 with hz1 | hz1
    · linarith [Real.rpow_le_one (abs_nonneg _) hz1 hp.1.le, abs_nonneg (1 +
        nonlinearStepNoise h ((ceG1 s, ceG2 s), w))]
    · have hle := (Real.rpow_le_rpow_of_exponent_le hz1.le hp.2.le).trans_eq (Real.rpow_one z)
      linarith
  have hz_le : z ≤ 4 + 3 * w ^ 2 := by
    dsimp only [z]
    rw [nonlinearStepNoise_def]
    dsimp only
    have h1 : |ceG1 s * w| ≤ 1 + w ^ 2 := by
      rw [abs_mul, abs_of_nonneg hg1_nn]
      have h2w : ceG1 s * |w| ≤ 2 * |w| := mul_le_mul_of_nonneg_right hg1_le2 (abs_nonneg w)
      nlinarith [sq_nonneg (|w| - 1), sq_abs w]
    have h2 : |(1 / 2 : ℝ) * ceG2 s * (w ^ 2 - h)| ≤ 2 * (w ^ 2 + 1) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hg2_nn]
      have hw2h : |w ^ 2 - h| ≤ w ^ 2 + h :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg w), abs_of_nonneg hh0])
      nlinarith [sq_nonneg w]
    have htri := (abs_add_le (1 : ℝ) (ceG1 s * w + (1 / 2 : ℝ) * ceG2 s * (w ^ 2 - h))).trans
      (add_le_add (by rw [abs_one])
        ((abs_add_le (ceG1 s * w) ((1 / 2 : ℝ) * ceG2 s * (w ^ 2 - h))).trans (add_le_add h1 h2)))
    linarith
  linarith [sq_nonneg w]

private lemma ceStep_rpow_pointwise_diff_le {p h s₁ s₂ : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hh0 : 0 ≤ h) (hh18 : h ≤ 1 / 8) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hlt : s₁ < s₂) (w : ℝ) :
    let u1 : ℝ × ℝ := (ceG1 s₁, ceG2 s₁)
    let d : ℝ × ℝ := (ceG1 s₂ - ceG1 s₁, ceG2 s₂ - ceG2 s₁)
    |1 + nonlinearStepNoise h ((ceG1 s₂, ceG2 s₂), w)| ^ p -
        |1 + nonlinearStepNoise h (u1, w)| ^ p ≤
      p * ((1 - (1 - p) * nonlinearStepNoise h (u1, w)) * nonlinearStepNoise h (d, w) +
        128 * 384 * d.1 * (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2)) := by
  dsimp only
  obtain ⟨hg1_b, hg2_b, hd1_pos, hd2_nn, hd2_le⟩ := ceG1_and_ceG2_props hs₁ hlt
  let u1 : ℝ × ℝ := (ceG1 s₁, ceG2 s₁)
  let d : ℝ × ℝ := (ceG1 s₂ - ceG1 s₁, ceG2 s₂ - ceG2 s₁)
  let F1 : ℝ := 1 + nonlinearStepNoise h (u1, w)
  let F2 : ℝ := 1 + nonlinearStepNoise h ((ceG1 s₂, ceG2 s₂), w)
  have hF1_q : 1 / 4 ≤ F1 := ceStep_ge_quarter hs₁ hh18 w
  have hF2_q : 1 / 4 ≤ F2 := ceStep_ge_quarter hs₂ hh18 w
  have hdiff_F : F2 - F1 = nonlinearStepNoise h (d, w) := by
    dsimp only [F1, F2, u1, d]; simp only [nonlinearStepNoise_def]; ring
  have hpw : |F2| ^ p - |F1| ^ p ≤
      p * ((1 - (1 - p) * nonlinearStepNoise h (u1, w)) * nonlinearStepNoise h (d, w) +
        128 * nonlinearStepNoise h (u1, w) ^ 2 * |nonlinearStepNoise h (d, w)|) := by
    have hF1_pos : 0 < F1 := by linarith
    have hF2_pos : 0 < F2 := by linarith
    rw [abs_of_pos hF1_pos, abs_of_pos hF2_pos]
    have h1 := rpow_sub_le_deriv hF1_pos hF2_pos.le hp
    rw [hdiff_F] at h1
    have h2 := abs_rpow_neg_linear_approx_le hF1_q hp
    have hF1_sub : F1 - 1 = nonlinearStepNoise h (u1, w) := by dsimp only [F1]; ring
    rw [hF1_sub] at h2
    have hprod_le : (F1 ^ (p - 1) - (1 - (1 - p) * nonlinearStepNoise h (u1, w))) *
          nonlinearStepNoise h (d, w) ≤
        128 * nonlinearStepNoise h (u1, w) ^ 2 * |nonlinearStepNoise h (d, w)| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))
    have hp_mul := mul_le_mul_of_nonneg_left hprod_le hp.1.le
    linarith
  have henv : 128 * nonlinearStepNoise h (u1, w) ^ 2 * |nonlinearStepNoise h (d, w)| ≤
      128 * 384 * d.1 * (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2) := by
    have hu_abs : |nonlinearStepNoise h (u1, w)| ≤ 2 * (|w| + w ^ 2 + h) := by
      simp only [nonlinearStepNoise_def, u1]
      have h1 : |ceG1 s₁ * w| ≤ 2 * |w| := by
        rw [abs_mul, abs_of_nonneg (by linarith [hg1_b.1])]
        exact mul_le_mul_of_nonneg_right hg1_b.2 (abs_nonneg w)
      have h2 : |(1 / 2 : ℝ) * ceG2 s₁ * (w ^ 2 - h)| ≤ 2 * (w ^ 2 + h) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (by linarith [hg2_b.1])]
        have hw2h : |w ^ 2 - h| ≤ w ^ 2 + h :=
          (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg w), abs_of_nonneg hh0])
        nlinarith [hg2_b.2, hw2h]
      linarith [abs_add_le (ceG1 s₁ * w) ((1 / 2 : ℝ) * ceG2 s₁ * (w ^ 2 - h))]
    have hd_abs : |nonlinearStepNoise h (d, w)| ≤ 5 * d.1 * (|w| + w ^ 2 + h) := by
      simp only [nonlinearStepNoise_def, d]
      have h1 : |(ceG1 s₂ - ceG1 s₁) * w| ≤ (ceG1 s₂ - ceG1 s₁) * |w| := by
        rw [abs_mul, abs_of_pos hd1_pos]
      have h2 : |(1 / 2 : ℝ) * (ceG2 s₂ - ceG2 s₁) * (w ^ 2 - h)| ≤
          5 * (ceG1 s₂ - ceG1 s₁) * (w ^ 2 + h) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hd2_nn]
        have hw2h : |w ^ 2 - h| ≤ w ^ 2 + h :=
          (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg w), abs_of_nonneg hh0])
        nlinarith [hd2_le, hw2h, sq_nonneg w]
      have hsum := abs_add_le ((ceG1 s₂ - ceG1 s₁) * w)
        ((1 / 2 : ℝ) * (ceG2 s₂ - ceG2 s₁) * (w ^ 2 - h))
      nlinarith [abs_nonneg w, sq_nonneg w, hd1_pos]
    have hprod : nonlinearStepNoise h (u1, w) ^ 2 * |nonlinearStepNoise h (d, w)| ≤
        20 * d.1 * (|w| + w ^ 2 + h) ^ 3 := by
      rw [← sq_abs (nonlinearStepNoise h (u1, w))]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      have hm := mul_le_mul hsq hd_abs (abs_nonneg _) (by positivity)
      exact hm.trans_eq (by ring)
    have hcube : (|w| + w ^ 2 + h) ^ 3 ≤
        19 * (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2) := by
      have hw2 : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      rw [hw2]
      set t := |w|
      have ht : 0 ≤ t := abs_nonneg w
      have hcauchy : (t + t ^ 2 + h) ^ 3 ≤ 9 * (t ^ 3 + t ^ 6 + h ^ 3) := by
        have hdiff : 9 * (t ^ 3 + t ^ 6 + h ^ 3) - (t + t ^ 2 + h) ^ 3 =
            3 * (t + t ^ 2) * (t - t ^ 2) ^ 2 + 3 * (t + h) * (t - h) ^ 2 +
              3 * (t ^ 2 + h) * (t ^ 2 - h) ^ 2 +
              (t + t ^ 2 + h) * ((t - t ^ 2) ^ 2 + (t - h) ^ 2 + (t ^ 2 - h) ^ 2) := by ring
        have hnn : 0 ≤ 3 * (t + t ^ 2) * (t - t ^ 2) ^ 2 + 3 * (t + h) * (t - h) ^ 2 +
            3 * (t ^ 2 + h) * (t ^ 2 - h) ^ 2 +
            (t + t ^ 2 + h) * ((t - t ^ 2) ^ 2 + (t - h) ^ 2 + (t ^ 2 - h) ^ 2) := by positivity
        linarith
      have hh3_le : h ^ 3 ≤ h ^ 2 := by nlinarith [hh18]
      linarith [pow_nonneg ht 3, pow_nonneg ht 4, pow_nonneg ht 5, pow_nonneg ht 6, sq_nonneg h]
    have h19 : 128 * (20 * d.1 * (|w| + w ^ 2 + h) ^ 3) ≤
        128 * 384 * d.1 * (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 20 * d.1)
      nlinarith [hd1_pos, pow_nonneg (abs_nonneg w) 3, pow_nonneg (abs_nonneg w) 4,
        pow_nonneg (abs_nonneg w) 5, pow_nonneg (abs_nonneg w) 6, sq_nonneg h]
    linarith
  exact hpw.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl henv) hp.1.le)

private lemma ceStep_rpow_strictAnti {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ h_anti ∈ Set.Ioo (0 : ℝ) (1 / 8), ∀ {h : ℝ}, h ∈ Set.Ioo 0 h_anti →
      StrictAntiOn (fun s : ℝ ↦
        ∫ w, |1 + nonlinearStepNoise h ((ceG1 s, ceG2 s), w)| ^ p
          ∂gaussianReal 0 (Real.toNNReal h)) (Set.Ici 0) := by
  obtain ⟨K_rem, hK_pos, hpoly_env⟩ := exists_poly_envelope_gaussian_bound
  let h_anti : ℝ := min (1 / 16 : ℝ) (((1 - p) / (2 * K_rem)) ^ 2)
  have hh_anti_pos : 0 < h_anti := by
    have h1p : 0 < 1 - p := by linarith [hp.2]
    dsimp only [h_anti]; positivity
  have hh_anti_lt : h_anti < 1 / 8 := by
    have hle : h_anti ≤ 1 / 16 := min_le_left _ _
    linarith
  refine ⟨h_anti, ⟨hh_anti_pos, hh_anti_lt⟩, fun {h} hh s₁ hs₁ s₂ hs₂ hlt ↦ ?_⟩
  have hh0 : 0 ≤ h := hh.1.le
  have hh18 : h ≤ 1 / 8 := by
    have : h_anti ≤ 1 / 16 := min_le_left _ _
    linarith [hh.2]
  have hh1 : h ≤ 1 := by linarith
  set v := Real.toNNReal h
  obtain ⟨hg1_b, hg2_b, hd1_pos, hd2_nn, _⟩ := ceG1_and_ceG2_props hs₁ hlt
  obtain ⟨hi_base, hbase_le⟩ := hpoly_env hh.1 hh1
  let u1 : ℝ × ℝ := (ceG1 s₁, ceG2 s₁)
  let d : ℝ × ℝ := (ceG1 s₂ - ceG1 s₁, ceG2 s₂ - ceG2 s₁)
  have hi_s1 := ceStep_rpow_integrable hp hh0 hh1 hs₁
  have hi_s2 := ceStep_rpow_integrable hp hh0 hh1 hs₂
  have hbil_int : Integrable (fun w ↦ nonlinearStepNoise h (u1, w) * nonlinearStepNoise h (d, w))
      (gaussianReal 0 v) := by
    have hpol : (fun w ↦ nonlinearStepNoise h (u1, w) * nonlinearStepNoise h (d, w)) =
        fun w ↦ (1 / 4 : ℝ) * (nonlinearStepNoise h ((u1.1 + d.1, u1.2 + d.2), w) ^ 2 -
          nonlinearStepNoise h ((u1.1 - d.1, u1.2 - d.2), w) ^ 2) := by
      ext w; simp only [nonlinearStepNoise_def]; ring
    rw [hpol]
    exact ((integrable_nonlinearStepNoise_pow v h _ 2).sub
      (integrable_nonlinearStepNoise_pow v h _ 2)).const_mul _
  have hi_lin : Integrable
      (fun w ↦ (1 - (1 - p) * nonlinearStepNoise h (u1, w)) * nonlinearStepNoise h (d, w))
      (gaussianReal 0 v) := by
    have heq : (fun w ↦ (1 - (1 - p) * nonlinearStepNoise h (u1, w)) *
        nonlinearStepNoise h (d, w)) =
        fun w ↦ nonlinearStepNoise h (d, w) -
          (1 - p) * (nonlinearStepNoise h (u1, w) * nonlinearStepNoise h (d, w)) := by
      ext w; ring
    rw [heq]
    exact (integrable_nonlinearStepNoise_pow v h d 1 |>.congr (ae_of_all _ fun _ ↦ pow_one _)).sub
      (hbil_int.const_mul (1 - p))
  have hi_poly_env : Integrable
      (fun w : ℝ ↦ 128 * 384 * d.1 * (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2))
      (gaussianReal 0 v) := hi_base.const_mul (128 * 384 * d.1)
  have hdiff_le := integral_mono (hi_s2.sub hi_s1) ((hi_lin.add hi_poly_env).const_mul p)
    fun w ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply]
      exact ceStep_rpow_pointwise_diff_le hp hh0 hh18 hs₁ hs₂ hlt w
  simp only [Pi.sub_apply, Pi.add_apply] at hdiff_le
  rw [integral_sub hi_s2 hi_s1, integral_const_mul, integral_add hi_lin hi_poly_env] at hdiff_le
  have hlin_val : ∫ w, (1 - (1 - p) * nonlinearStepNoise h (u1, w)) * nonlinearStepNoise h (d, w)
      ∂gaussianReal 0 v =
      -(1 - p) * (u1.1 * d.1 * h + (1 / 2 : ℝ) * u1.2 * d.2 * h ^ 2) := by
    have heq : (fun w ↦ (1 - (1 - p) * nonlinearStepNoise h (u1, w)) *
        nonlinearStepNoise h (d, w)) =
        fun w ↦ nonlinearStepNoise h (d, w) -
          (1 - p) * (nonlinearStepNoise h (u1, w) * nonlinearStepNoise h (d, w)) := by
      ext w; ring
    rw [heq, integral_sub
      (integrable_nonlinearStepNoise_pow v h d 1 |>.congr (ae_of_all _ fun _ ↦ pow_one _))
      (hbil_int.const_mul (1 - p)),
      (integral_nonlinearStepNoise_moments hh0).1, integral_const_mul,
      integral_nonlinearStepNoise_bilinear u1 d hh0]
    ring
  have hlin_le : ∫ w, (1 - (1 - p) * nonlinearStepNoise h (u1, w)) * nonlinearStepNoise h (d, w)
      ∂gaussianReal 0 v ≤ -(1 - p) * d.1 * h := by
    rw [hlin_val]
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have h1 : d.1 * h ≤ u1.1 * d.1 * h := by
      dsimp only [u1, d]
      nlinarith [hg1_b.1, mul_nonneg hd1_pos.le hh0]
    have h2 : 0 ≤ (1 / 2 : ℝ) * u1.2 * d.2 * h ^ 2 := by
      dsimp only [u1, d]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hg2_b.1])) hd2_nn)
        (sq_nonneg h)
    nlinarith
  have hpoly_val : ∫ w, 128 * 384 * d.1 * (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2)
      ∂gaussianReal 0 v ≤ K_rem * d.1 * h ^ (3 / 2 : ℝ) := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hbase_le (by positivity)).trans_eq (by ring)
  have hsqrt_lt : K_rem * Real.sqrt h < (1 - p) / 2 := by
    have hh_lt : h < ((1 - p) / (2 * K_rem)) ^ 2 := hh.2.trans_le (min_le_right _ _)
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hsq_lt := Real.sqrt_lt_sqrt hh0 hh_lt
    rw [Real.sqrt_sq (by positivity)] at hsq_lt
    have hmul := mul_lt_mul_of_pos_left hsq_lt hK_pos
    field_simp [hK_pos.ne'] at hmul ⊢; linarith
  have hh32_eq : h ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hh0 (by norm_num)]
    congr 1; norm_num
  have hneg_bracket : (∫ w, (1 - (1 - p) * nonlinearStepNoise h (u1, w)) *
        nonlinearStepNoise h (d, w) ∂gaussianReal 0 v) +
      (∫ w, 128 * 384 * d.1 * (|w| ^ 3 + |w| ^ 4 + |w| ^ 5 + |w| ^ 6 + 10 * h ^ 2)
        ∂gaussianReal 0 v) < 0 := by
    have h1p : 0 < 1 - p := by linarith [hp.2]
    rw [hh32_eq] at hpoly_val
    have hprod_lt : K_rem * d.1 * (h * Real.sqrt h) < (1 - p) / 2 * d.1 * h := by
      have hm := mul_lt_mul_of_pos_right hsqrt_lt (mul_pos hd1_pos hh.1)
      linarith [show K_rem * Real.sqrt h * (d.1 * h) = K_rem * d.1 * (h * Real.sqrt h) by ring,
        show (1 - p) / 2 * (d.1 * h) = (1 - p) / 2 * d.1 * h by ring]
    have hd1h_pos : 0 < (1 - p) * d.1 * h := mul_pos (mul_pos h1p hd1_pos) hh.1
    linarith
  have hp_neg := mul_neg_of_pos_of_neg hp.1 hneg_bracket
  dsimp only
  linarith

private lemma strict_covariance_of_strictMono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} (hS_nn : ∀ ω, 0 ≤ S ω)
    {E₁ E₂ : Set Ω} (hE₁_m : MeasurableSet E₁) (hE₂_m : MeasurableSet E₂)
    (hE₁_pos : 0 < P.real E₁) (hE₂_pos : 0 < P.real E₂)
    (hS_E₁ : ∀ ω ∈ E₁, S ω ≤ 1) (hS_E₂ : ∀ ω ∈ E₂, 9 ≤ S ω)
    {g k : ℝ → ℝ} (hg_mono : StrictMonoOn g (Set.Ici 0)) (hk_mono : StrictMonoOn k (Set.Ici 0))
    {s₀ : ℝ} (hs₀_nn : 0 ≤ s₀) (hg_s₀ : g s₀ = ∫ ω, g (S ω) ∂P)
    (hg_int : Integrable (fun ω ↦ g (S ω)) P) (hk_int : Integrable (fun ω ↦ k (S ω)) P)
    (hgk_int : Integrable (fun ω ↦ g (S ω) * k (S ω)) P) :
    (∫ ω, g (S ω) ∂P) * (∫ ω, k (S ω) ∂P) < ∫ ω, g (S ω) * k (S ω) ∂P := by
  let H : Ω → ℝ := fun ω ↦ (g (S ω) - g s₀) * (k (S ω) - k s₀)
  have hH_eq : ∀ ω, H ω = g (S ω) * k (S ω) - k s₀ * g (S ω) - g s₀ * k (S ω) +
      g s₀ * k s₀ := fun ω ↦ by dsimp only [H]; ring
  have hH_int : Integrable H P := by
    rw [show H = fun ω ↦ ((g (S ω) * k (S ω) - k s₀ * g (S ω)) - g s₀ * k (S ω)) +
        g s₀ * k s₀ by ext ω; exact hH_eq ω]
    exact (((hgk_int.sub (hg_int.const_mul _)).sub (hk_int.const_mul _)).add
      (integrable_const _))
  have hH_integral : ∫ ω, H ω ∂P =
      (∫ ω, g (S ω) * k (S ω) ∂P) - (∫ ω, g (S ω) ∂P) * (∫ ω, k (S ω) ∂P) := by
    have h1 : Integrable (fun ω ↦ g (S ω) * k (S ω) - k s₀ * g (S ω)) P :=
      hgk_int.sub (hg_int.const_mul _)
    have h2 : Integrable (fun ω ↦ g (S ω) * k (S ω) - k s₀ * g (S ω) - g s₀ * k (S ω)) P :=
      h1.sub (hk_int.const_mul _)
    simp_rw [hH_eq]
    rw [integral_add h2 (integrable_const _), integral_sub h1 (hk_int.const_mul _),
      integral_sub hgk_int (hg_int.const_mul _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hg_s₀]
    ring
  have hH_nn : ∀ ω, 0 ≤ H ω := fun ω ↦ by
    dsimp only [H]
    rcases lt_trichotomy (S ω) s₀ with hlt | heq | hgt
    · have h1 : g (S ω) < g s₀ := hg_mono (hS_nn ω) hs₀_nn hlt
      have h2 : k (S ω) < k s₀ := hk_mono (hS_nn ω) hs₀_nn hlt
      nlinarith
    · simp [heq]
    · have h1 : g s₀ < g (S ω) := hg_mono hs₀_nn (hS_nn ω) hgt
      have h2 : k s₀ < k (S ω) := hk_mono hs₀_nn (hS_nn ω) hgt
      nlinarith
  suffices hpos : 0 < ∫ ω, H ω ∂P by linarith
  rcases le_or_gt s₀ 5 with hs5 | hs5
  · have hg59 : g 5 < g 9 := hg_mono (by norm_num) (by norm_num) (by norm_num)
    have hk59 : k 5 < k 9 := hk_mono (by norm_num) (by norm_num) (by norm_num)
    let δ : ℝ := (g 9 - g 5) * (k 9 - k 5)
    have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hg59) (sub_pos.mpr hk59)
    have hind_le : E₂.indicator (fun _ ↦ δ) ≤ H := fun ω ↦ by
      by_cases hω : ω ∈ E₂
      · rw [Set.indicator_of_mem hω]
        have hS9 := hS_E₂ ω hω
        have hg9 : g 9 ≤ g (S ω) :=
          (eq_or_lt_of_le hS9).elim (fun h ↦ by rw [← h]) (fun h ↦ (hg_mono (by norm_num)
            (hS_nn ω) h).le)
        have hk9 : k 9 ≤ k (S ω) :=
          (eq_or_lt_of_le hS9).elim (fun h ↦ by rw [← h]) (fun h ↦ (hk_mono (by norm_num)
            (hS_nn ω) h).le)
        have hg5 : g s₀ ≤ g 5 :=
          (eq_or_lt_of_le hs5).elim (fun h ↦ by rw [h]) fun h ↦
            (hg_mono hs₀_nn (by norm_num) h).le
        have hk5 : k s₀ ≤ k 5 :=
          (eq_or_lt_of_le hs5).elim (fun h ↦ by rw [h]) fun h ↦
            (hk_mono hs₀_nn (by norm_num) h).le
        dsimp only [H, δ]
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      · rw [Set.indicator_of_notMem hω]; exact hH_nn ω
    have hint_ind : Integrable (E₂.indicator (fun _ ↦ δ)) P :=
      (integrable_const δ).indicator hE₂_m
    have hle := integral_mono hint_ind hH_int hind_le
    rw [integral_indicator_const _ hE₂_m, smul_eq_mul] at hle
    exact (mul_pos hE₂_pos hδ_pos).trans_le hle
  · have hg15 : g 1 < g 5 := hg_mono (by norm_num) (by norm_num) (by norm_num)
    have hk15 : k 1 < k 5 := hk_mono (by norm_num) (by norm_num) (by norm_num)
    let δ : ℝ := (g 5 - g 1) * (k 5 - k 1)
    have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hg15) (sub_pos.mpr hk15)
    have hind_le : E₁.indicator (fun _ ↦ δ) ≤ H := fun ω ↦ by
      by_cases hω : ω ∈ E₁
      · rw [Set.indicator_of_mem hω]
        have hS1 := hS_E₁ ω hω
        have hg1 : g (S ω) ≤ g 1 :=
          (eq_or_lt_of_le hS1).elim (fun h ↦ by rw [h]) fun h ↦
            (hg_mono (hS_nn ω) (by norm_num) h).le
        have hk1 : k (S ω) ≤ k 1 :=
          (eq_or_lt_of_le hS1).elim (fun h ↦ by rw [h]) fun h ↦
            (hk_mono (hS_nn ω) (by norm_num) h).le
        have hg5 : g 5 < g s₀ := hg_mono (by norm_num) hs₀_nn hs5
        have hk5 : k 5 < k s₀ := hk_mono (by norm_num) hs₀_nn hs5
        have hH_flip : H ω = (g s₀ - g (S ω)) * (k s₀ - k (S ω)) := by dsimp only [H]; ring
        rw [hH_flip]; dsimp only [δ]
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      · rw [Set.indicator_of_notMem hω]; exact hH_nn ω
    have hint_ind : Integrable (E₁.indicator (fun _ ↦ δ)) P :=
      (integrable_const δ).indicator hE₁_m
    have hle := integral_mono hint_ind hH_int hind_le
    rw [integral_indicator_const _ hE₁_m, smul_eq_mul] at hle
    exact (mul_pos hE₁_pos hδ_pos).trans_le hle

/-- **Genuine filtered Wiener-space counterexample to unconditional step independence and product
$p$-moment factorization**: on `(stdWienerInfinitePi, gluedWienerProcess)` with $a \equiv 0$,
$f = \text{counterexampleDiffusion}$, and $x_0 = 1 \neq 0$, all standing assumptions hold, yet for
every $p \in (0, 1)$ there exists $h^\sharp > 0$ such that for every $h \in (0, h^\sharp)$:
1. $\mathbb{E}[\mathcal{N}_0 \mathcal{N}_1] > \mathbb{E}[\mathcal{N}_0]\mathbb{E}[\mathcal{N}_1]$,
   hence $\neg (\mathcal{N}_0 \perp_{\mathbb{P}} \mathcal{N}_1)$;
2. $\mathbb{E}|X_h(t_2)|^p < |x_0|^p \prod_{k=0}^1 \mathbb{E}[((1+\Delta A_k)^2 +
   \mathcal{N}_k)^{p/2}]$, refuting unconditional product factorization across steps. -/
theorem exists_nonlinearN_not_indep_and_integral_prod_ne :
    let a : ℝ → ℝ := fun _ ↦ 0
    let f := counterexampleDiffusion
    let x₀ : ℝ := 1
    let P := stdWienerInfinitePi
    let W := gluedWienerProcess
    HasFiniteDriftLyapunov a ∧ SatisfiesDriftBound a 1 0 0 ∧
      SatisfiesAssumptionF f 0 1 2 2 ∧ x₀ ≠ 0 ∧
      ∀ {p : ℝ}, p ∈ Set.Ioo 0 1 →
        ∃ h_sharp ∈ Set.Ioo (0 : ℝ) 1, ∀ h ∈ Set.Ioo 0 h_sharp,
          (∫ ω, nonlinearN a f x₀ W h 0 ω ∂P) * (∫ ω, nonlinearN a f x₀ W h 1 ω ∂P) <
              ∫ ω, nonlinearN a f x₀ W h 0 ω * nonlinearN a f x₀ W h 1 ω ∂P ∧
            ¬ IndepFun (nonlinearN a f x₀ W h 0) (nonlinearN a f x₀ W h 1) P ∧
            ∫ ω, |nonlinearMilsteinGrid a f x₀ W h 2 ω| ^ p ∂P <
              |x₀| ^ p * ∏ k ∈ Finset.range 2,
                ∫ ω, ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2) ∂P := by
  dsimp only
  let a : ℝ → ℝ := fun _ ↦ 0
  let f := counterexampleDiffusion
  let x₀ : ℝ := 1
  let P := stdWienerInfinitePi
  let W := gluedWienerProcess
  let ℱ := Filtration.natural W fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha : SatisfiesDriftBound a 1 0 0 :=
    ⟨continuous_const.continuousOn.locallyIntegrableOn measurableSet_Ici, zero_lt_one, by norm_num,
      fun h _ k ↦ by dsimp [a]; rw [driftIncrement_const, zero_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  have hf := satisfiesAssumptionF_counterexampleDiffusion
  have hx₀ : x₀ ≠ 0 := one_ne_zero
  refine ⟨ha.hasFiniteDriftLyapunov, ha, hf, hx₀, fun {p} hp ↦ ?_⟩
  obtain ⟨h_anti, hh_anti_mem, hB_anti⟩ := ceStep_rpow_strictAnti hp
  obtain ⟨_, _, _, _, _, _, hmom⟩ := condExp_and_lem4_2_nonlinearN_moments hW ha hf hx₀
  refine ⟨h_anti, ⟨hh_anti_mem.1, hh_anti_mem.2.trans (by norm_num)⟩, fun h hh ↦ ?_⟩
  have hh0 : 0 ≤ h := hh.1.le
  have hh18 : h ≤ 1 / 8 := (hh.2.trans hh_anti_mem.2).le
  have hh1 : h < 1 := by linarith
  have hh_min1 : h ∈ Set.Ioo 0 (min 1 1) := ⟨hh.1, by simp [hh1]⟩
  let 𝒢 := gridFiltration ℱ h hh0
  let w₀ := brownianIncrement W h 0
  let X₁ := nonlinearMilsteinGrid a f x₀ W h 1
  let S := fun ω ↦ X₁ ω ^ 2
  have hf1 : ∀ t, f t 1 = 3 / 2 := fun t ↦ by dsimp [f]; norm_num
  have hdf1 : ∀ t, deriv (f t) 1 = 2 := fun t ↦ by
    rw [(hasDerivAt_counterexampleDiffusion t 1).deriv]; norm_num
  have hX₁_eq : ∀ ω, X₁ ω = (3 / 2 : ℝ) * (w₀ ω + 1 / 2) ^ 2 + (5 / 8 - (3 / 2 : ℝ) * h) :=
    fun ω ↦ by
      dsimp only [X₁, w₀, x₀]
      rw [nonlinearMilsteinGrid_succ, nonlinearMilsteinGrid_zero]
      have hd0 : driftIncrement a h 0 = 0 := by dsimp [a]; rw [driftIncrement_const, zero_mul]
      rw [hd0, hf1, hdf1]; ring
  have hX₁_pos : ∀ ω, 7 / 16 ≤ X₁ ω := fun ω ↦ by
    rw [hX₁_eq ω]; nlinarith [sq_nonneg (w₀ ω + 1 / 2), hh18]
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ sq_nonneg _
  have hS_pos : ∀ ω, 0 < S ω := fun ω ↦ sq_pos_of_pos (by linarith [hX₁_pos ω])
  have hN0_eq : ∀ ω, nonlinearN a f x₀ W h 0 ω = S ω - 1 := fun ω ↦ by
    have hd0 : driftIncrement a h 0 = 0 := by dsimp [a]; rw [driftIncrement_const, zero_mul]
    have hsucc := nonlinearMilsteinGrid_succ_eq_mul_of_ne_zero a f x₀ W h 0 (ω := ω)
      (by rw [nonlinearMilsteinGrid_zero]; exact hx₀)
    have hsq := nonlinearStepFactor_sq a f x₀ W h 0 ω
    rw [nonlinearMilsteinGrid_zero, one_mul] at hsucc
    dsimp only [S, X₁]; rw [hsucc, hsq, hd0]; ring
  have hg1_eq : ∀ ω, gamma1 a f x₀ W h 1 ω = ceG1 (S ω) := fun ω ↦ by
    have hne : X₁ ω ≠ 0 := by linarith [hX₁_pos ω]
    dsimp only [ceG1, S, X₁, f] at hne ⊢
    rw [gamma1_apply, counterexampleDiffusion_apply]
    field_simp [hne]
  have hg2_eq : ∀ ω, gamma2 a f x₀ W h 1 ω = ceG2 (S ω) := fun ω ↦ by
    have hne : X₁ ω ≠ 0 := by linarith [hX₁_pos ω]
    have h1x : 1 + X₁ ω ^ 2 ≠ 0 := by positivity
    dsimp only [ceG2, S, X₁, f] at hne h1x ⊢
    rw [gamma2_apply, counterexampleDiffusion_apply,
      (hasDerivAt_counterexampleDiffusion (gridTime h 1)
        (nonlinearMilsteinGrid a counterexampleDiffusion x₀ W h 1 ω)).deriv]
    field_simp [hne, h1x]
  have hw₀_law := hasLaw_brownianIncrement hW.toIsPreBrownianReal hh0 0
  have hw₀_meas : Measurable w₀ :=
    ((stronglyMeasurable_and_indep_brownianIncrement_gridFiltration hW hh0 0).1.mono
      (𝒢.le 1)).measurable
  have hv_ne : Real.toNNReal h ≠ 0 := (Real.toNNReal_pos.mpr hh.1).ne'
  let E₁ := w₀ ⁻¹' Set.Ioo (-1 / 2 : ℝ) 0
  let E₂ := w₀ ⁻¹' Set.Ioo 1 2
  have hE₁_m : MeasurableSet E₁ := hw₀_meas measurableSet_Ioo
  have hE₂_m : MeasurableSet E₂ := hw₀_meas measurableSet_Ioo
  have hE₁_pos : 0 < P.real E₁ := by
    have hmap : P.real E₁ = (gaussianReal 0 (Real.toNNReal h)).real (Set.Ioo (-1 / 2 : ℝ) 0) := by
      rw [Measure.real, Measure.real, ← Measure.map_apply hw₀_meas measurableSet_Ioo,
        hw₀_law.map_eq]
    rw [hmap]
    exact TauCeti.Probability.measureReal_gaussianReal_pos 0 hv_ne
      (EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 / 2 : ℝ) < 0)) fun x hx ↦
        ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
  have hE₂_pos : 0 < P.real E₂ := by
    have hmap : P.real E₂ = (gaussianReal 0 (Real.toNNReal h)).real (Set.Ioo (1 : ℝ) 2) := by
      rw [Measure.real, Measure.real, ← Measure.map_apply hw₀_meas measurableSet_Ioo,
        hw₀_law.map_eq]
    rw [hmap]
    exact TauCeti.Probability.measureReal_gaussianReal_pos 0 hv_ne
      (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2)) fun x hx ↦
        ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
  have hS_E₁ : ∀ ω ∈ E₁, S ω ≤ 1 := fun ω hω ↦ by
    have hx_pos : 0 < X₁ ω := by linarith [hX₁_pos ω]
    have hx_le : X₁ ω ≤ 1 := by
      rw [hX₁_eq ω]
      have hw_sq : (w₀ ω + 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hω.1, hω.2]
      linarith [hh.1]
    dsimp only [S]; nlinarith
  have hS_E₂ : ∀ ω ∈ E₂, 9 ≤ S ω := fun ω hω ↦ by
    have hx_ge : 3 ≤ X₁ ω := by
      rw [hX₁_eq ω]
      have hw_sq : (9 / 4 : ℝ) ≤ (w₀ ω + 1 / 2) ^ 2 := by nlinarith [hω.1]
      linarith [hh18]
    dsimp only [S]; nlinarith
  obtain ⟨h0_L2, _, _, _, _⟩ := hmom hh0 hh_min1 0
  obtain ⟨h1_L2, hce_N1, _, _, _⟩ := hmom hh0 hh_min1 1
  have hN0_L2 : MemLp (nonlinearN a f x₀ W h 0) 2 P := by
    simpa only [pow_one] using (h0_L2 1 (by omega)).1
  have hN1_L2 : MemLp (nonlinearN a f x₀ W h 1) 2 P := by
    simpa only [pow_one] using (h1_L2 1 (by omega)).1
  have hN0_int : Integrable (nonlinearN a f x₀ W h 0) P := hN0_L2.integrable one_le_two
  have hN1_int : Integrable (nonlinearN a f x₀ W h 1) P := hN1_L2.integrable one_le_two
  have hN01_int : Integrable (fun ω ↦ nonlinearN a f x₀ W h 0 ω * nonlinearN a f x₀ W h 1 ω) P :=
    hN0_L2.integrable_mul hN1_L2
  have hN0_sm : StronglyMeasurable[𝒢 1] (nonlinearN a f x₀ W h 0) :=
    stronglyMeasurable_nonlinearN hW a hf.measurable x₀ hh0 0
  let Φ₁ : ℝ → ℝ := fun s ↦ ceG1 s ^ 2 * h + (1 / 2 : ℝ) * ceG2 s ^ 2 * h ^ 2
  have hce_N1_Φ : P[nonlinearN a f x₀ W h 1 | 𝒢 1] =ᵐ[P] fun ω ↦ Φ₁ (S ω) := by
    filter_upwards [hce_N1] with ω hω
    rw [hω, hg1_eq ω, hg2_eq ω]
  have hΦ_mono : StrictMonoOn Φ₁ (Set.Ici 0) := fun s₁ hs₁ s₂ _ hlt ↦ by
    obtain ⟨hg1_b, hg2_b, hd1_pos, hd2_nn, _⟩ := ceG1_and_ceG2_props hs₁ hlt
    dsimp only [Φ₁]
    have hg1_lt : ceG1 s₁ ^ 2 < ceG1 s₂ ^ 2 := by nlinarith [hg1_b.1, hd1_pos]
    have hg2_le : ceG2 s₁ ^ 2 ≤ ceG2 s₂ ^ 2 := by nlinarith [hg2_b.1, hd2_nn]
    have ht1 : ceG1 s₁ ^ 2 * h < ceG1 s₂ ^ 2 * h := mul_lt_mul_of_pos_right hg1_lt hh.1
    have ht2 : (1 / 2 : ℝ) * ceG2 s₁ ^ 2 * h ^ 2 ≤ (1 / 2 : ℝ) * ceG2 s₂ ^ 2 * h ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg2_le (by norm_num)) (sq_nonneg h)
    linarith
  have hΦ_int : Integrable (fun ω ↦ Φ₁ (S ω)) P :=
    (integrable_condExp (μ := P) (m := 𝒢 1) (f := nonlinearN a f x₀ W h 1)).congr hce_N1_Φ
  have hN0_Φ_int : Integrable (fun ω ↦ (S ω - 1) * Φ₁ (S ω)) P := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hN0_sm hN01_int hN1_int
    have hcongr : (nonlinearN a f x₀ W h 0 * P[nonlinearN a f x₀ W h 1 | 𝒢 1]) =ᵐ[P]
        fun ω ↦ (S ω - 1) * Φ₁ (S ω) := by
      filter_upwards [hce_N1_Φ] with ω hω
      dsimp only [Pi.mul_apply]
      rw [hN0_eq ω, hω]
    exact (integrable_condExp (μ := P) (m := 𝒢 1)
      (f := fun ω ↦ nonlinearN a f x₀ W h 0 ω * nonlinearN a f x₀ W h 1 ω)).congr
        (hpull.trans hcongr)
  have hS_int : Integrable S P := by
    have heq : S = fun ω ↦ nonlinearN a f x₀ W h 0 ω + 1 := by ext ω; linarith [hN0_eq ω]
    rw [heq]; exact hN0_int.add (integrable_const 1)
  have hcov_pos : (∫ ω, nonlinearN a f x₀ W h 0 ω ∂P) * (∫ ω, nonlinearN a f x₀ W h 1 ω ∂P) <
      ∫ ω, nonlinearN a f x₀ W h 0 ω * nonlinearN a f x₀ W h 1 ω ∂P := by
    have hE_N0 : ∫ ω, nonlinearN a f x₀ W h 0 ω ∂P = ∫ ω, (S ω - 1) ∂P :=
      integral_congr_ae (ae_of_all _ hN0_eq)
    have hE_N1 : ∫ ω, nonlinearN a f x₀ W h 1 ω ∂P = ∫ ω, Φ₁ (S ω) ∂P := by
      rw [← integral_condExp (𝒢.le 1)]; exact integral_congr_ae hce_N1_Φ
    have hE_prod : ∫ ω, nonlinearN a f x₀ W h 0 ω * nonlinearN a f x₀ W h 1 ω ∂P =
        ∫ ω, (S ω - 1) * Φ₁ (S ω) ∂P := by
      rw [← integral_condExp (𝒢.le 1)]
      have hpull := condExp_mul_of_stronglyMeasurable_left hN0_sm hN01_int hN1_int
      refine integral_congr_ae (hpull.trans ?_)
      filter_upwards [hce_N1_Φ] with ω hω
      dsimp only [Pi.mul_apply]
      rw [hN0_eq ω, hω]
    rw [hE_N0, hE_N1, hE_prod]
    let s₀ := ∫ ω, S ω ∂P
    have hs₀_nn : 0 ≤ s₀ := integral_nonneg hS_nn
    have hg_s₀ : s₀ - 1 = ∫ ω, (S ω - 1) ∂P := by
      rw [integral_sub hS_int (integrable_const 1), integral_const, probReal_univ, one_smul]
    exact strict_covariance_of_strictMono hS_nn hE₁_m hE₂_m hE₁_pos hE₂_pos hS_E₁ hS_E₂
      (fun _ _ _ _ hlt ↦ sub_lt_sub_right hlt 1) hΦ_mono hs₀_nn hg_s₀
      (hS_int.sub (integrable_const 1)) hΦ_int hN0_Φ_int
  have hnot_indep : ¬ IndepFun (nonlinearN a f x₀ W h 0) (nonlinearN a f x₀ W h 1) P :=
    fun hind ↦ (hind.integral_mul_eq_mul_integral
      hN0_int.aestronglyMeasurable hN1_int.aestronglyMeasurable).not_gt hcov_pos
  have hprod_lt : ∫ ω, |nonlinearMilsteinGrid a f x₀ W h 2 ω| ^ p ∂P <
      |x₀| ^ p * ∏ k ∈ Finset.range 2,
        ∫ ω, ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2) ∂P := by
    have hd0 : driftIncrement a h 0 = 0 := by dsimp [a]; rw [driftIncrement_const, zero_mul]
    have hd1 : driftIncrement a h 1 = 0 := by dsimp [a]; rw [driftIncrement_const, zero_mul]
    obtain ⟨hstep1_int, hce_step1, hce_X2⟩ :=
      condExp_abs_nonlinearMilsteinGrid_rpow_succ hW ha hf hx₀ hp.1 hp.2 hh0 hh1.le
        ⟨hh.1, hh1⟩ 1
    let B : ℝ → ℝ := fun s ↦ ∫ w, |1 + nonlinearStepNoise h ((ceG1 s, ceG2 s), w)| ^ p
      ∂gaussianReal 0 (Real.toNNReal h)
    have hce_B : P[fun ω ↦ ((1 + driftIncrement a h 1) ^ 2 + nonlinearN a f x₀ W h 1 ω) ^ (p / 2) |
        𝒢 1] =ᵐ[P] fun ω ↦ B (S ω) := by
      filter_upwards [hce_step1] with ω hω
      rw [hω, hd1, add_zero, one_pow, hg1_eq ω, hg2_eq ω]
      dsimp only [B]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only
      have hsq : 1 + nonlinearStepPerturb 1 h ((ceG1 (S ω), ceG2 (S ω)), w) =
          (1 + nonlinearStepNoise h ((ceG1 (S ω), ceG2 (S ω)), w)) ^ 2 := by
        rw [nonlinearStepPerturb_def]; ring
      rw [hsq, ← sq_abs (1 + nonlinearStepNoise h ((ceG1 (S ω), ceG2 (S ω)), w)),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        show (2 : ℝ) * (p / 2) = p by ring]
    have hSp_eq : ∀ ω, |X₁ ω| ^ p = S ω ^ (p / 2) := fun ω ↦ by
      dsimp only [S]
      rw [← sq_abs (X₁ ω), ← Real.rpow_natCast |X₁ ω| 2, ← Real.rpow_mul (abs_nonneg _),
        Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring]
    have hstep0_eq : ∀ ω,
        ((1 + driftIncrement a h 0) ^ 2 + nonlinearN a f x₀ W h 0 ω) ^ (p / 2) = S ω ^ (p / 2) :=
      fun ω ↦ by rw [hd0, add_zero, one_pow, hN0_eq ω, add_sub_cancel]
    have hE_X2 : ∫ ω, |nonlinearMilsteinGrid a f x₀ W h 2 ω| ^ p ∂P =
        ∫ ω, S ω ^ (p / 2) * B (S ω) ∂P := by
      rw [← integral_condExp (𝒢.le 1)]
      refine integral_congr_ae (hce_X2.trans ?_)
      filter_upwards [hce_B] with ω hω
      rw [hSp_eq ω, hω]
    have hE_rhs : |x₀| ^ p * (∏ k ∈ Finset.range 2,
          ∫ ω, ((1 + driftIncrement a h k) ^ 2 + nonlinearN a f x₀ W h k ω) ^ (p / 2) ∂P) =
        (∫ ω, S ω ^ (p / 2) ∂P) * (∫ ω, B (S ω) ∂P) := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      have hx0_one : |x₀| ^ p = 1 := by dsimp [x₀]; simp
      have h0 : ∫ ω, ((1 + driftIncrement a h 0) ^ 2 + nonlinearN a f x₀ W h 0 ω) ^ (p / 2) ∂P =
          ∫ ω, S ω ^ (p / 2) ∂P := integral_congr_ae (ae_of_all _ hstep0_eq)
      have h1 : ∫ ω, ((1 + driftIncrement a h 1) ^ 2 + nonlinearN a f x₀ W h 1 ω) ^ (p / 2) ∂P =
          ∫ ω, B (S ω) ∂P := by
        rw [← integral_condExp (𝒢.le 1)]; exact integral_congr_ae hce_B
      rw [hx0_one, one_mul, h0, h1]
    rw [hE_X2, hE_rhs]
    have hSp_int : Integrable (fun ω ↦ S ω ^ (p / 2)) P :=
      (integrable_abs_nonlinearMilsteinGrid_rpow hW ha hf x₀ hp.1.le hp.2.le hh0 hh1.le
        ⟨hh.1, hh1⟩ 1).congr (ae_of_all _ hSp_eq)
    have hB_int : Integrable (fun ω ↦ B (S ω)) P :=
      (integrable_condExp (μ := P) (m := 𝒢 1)
        (f := fun ω ↦ ((1 + driftIncrement a h 1) ^ 2 +
          nonlinearN a f x₀ W h 1 ω) ^ (p / 2))).congr hce_B
    have hSpB_int : Integrable (fun ω ↦ S ω ^ (p / 2) * B (S ω)) P := by
      refine (integrable_condExp (μ := P) (m := 𝒢 1)
        (f := fun ω ↦ |nonlinearMilsteinGrid a f x₀ W h 2 ω| ^ p)).congr (hce_X2.trans ?_)
      filter_upwards [hce_B] with ω hω
      rw [hSp_eq ω, hω]
    have hE_Sp_nn : 0 ≤ ∫ ω, S ω ^ (p / 2) ∂P :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (hS_nn ω) _
    let s₀ : ℝ := (∫ ω, S ω ^ (p / 2) ∂P) ^ (2 / p)
    have hs₀_nn : 0 ≤ s₀ := Real.rpow_nonneg hE_Sp_nn _
    have hp_ne : p ≠ 0 := hp.1.ne'
    have hg_s₀ : s₀ ^ (p / 2) = ∫ ω, S ω ^ (p / 2) ∂P := by
      dsimp only [s₀]
      rw [← Real.rpow_mul hE_Sp_nn, show (2 / p) * (p / 2) = 1 by field_simp [hp_ne],
        Real.rpow_one]
    have hSp_negB_int : Integrable (fun ω ↦ S ω ^ (p / 2) * (-B (S ω))) P :=
      hSpB_int.neg.congr (ae_of_all _ fun ω ↦ (mul_neg (S ω ^ (p / 2)) (B (S ω))).symm)
    have hstrict := strict_covariance_of_strictMono hS_nn hE₁_m hE₂_m hE₁_pos hE₂_pos
      hS_E₁ hS_E₂ (fun a ha b _ hab ↦ Real.rpow_lt_rpow ha hab (half_pos hp.1))
      (fun a ha b hb hab ↦ neg_lt_neg (hB_anti hh ha hb hab)) hs₀_nn hg_s₀
      hSp_int (hB_int.neg.congr (ae_of_all _ fun _ ↦ rfl)) hSp_negB_int
    simp only [integral_neg, mul_neg] at hstrict
    linarith
  exact ⟨hcov_pos, hnot_indep, hprod_lt⟩

end ConditionalDependenceCounterexample

/-! ### 2. Section 5 Nonlinear Simulation Benchmark and Joint Intended-Domain Non-Vacuity -/

section NonlinearSimulationBenchmark

private lemma satisfiesAssumptionF_rationalFamily {α q : ℝ} (hα : 0 < α) (hq : 1 ≤ q) :
    SatisfiesAssumptionF
      (fun t x ↦ α * ((q + 1 + t ^ 2) * (q + x ^ 2) * x / ((q + t ^ 2) * (q + 1 + x ^ 2))))
      0 (q / (q + 1) * α) ((q + 1) / q * α) 2 := by
  let F : ℝ → ℝ → ℝ :=
    fun t x ↦ α * ((q + 1 + t ^ 2) * (q + x ^ 2) * x / ((q + t ^ 2) * (q + 1 + x ^ 2)))
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hq1_pos : 0 < q + 1 := by linarith
  have hderiv : ∀ t x, HasDerivAt (F t)
      (α * (q + 1 + t ^ 2) / (q + t ^ 2) *
        ((x ^ 4 + (2 * q + 3) * x ^ 2 + q * (q + 1)) / (q + 1 + x ^ 2) ^ 2)) x := fun t x ↦ by
    let c : ℝ := α * (q + 1 + t ^ 2) / (q + t ^ 2)
    have hqt : 0 < q + t ^ 2 := by positivity
    have hqx1 : 0 < q + 1 + x ^ 2 := by positivity
    have heq : F t = fun y : ℝ ↦ c * (y - y / (q + 1 + y ^ 2)) := by
      ext y
      have hqy : q + 1 + y ^ 2 ≠ 0 := by positivity
      dsimp only [F, c]; field_simp [hqt.ne', hqy]; ring
    rw [heq]
    have hd_den : HasDerivAt (fun y : ℝ ↦ q + 1 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add (q + 1))
    have hd_quo : HasDerivAt (fun y : ℝ ↦ y / (q + 1 + y ^ 2))
        ((1 * (q + 1 + x ^ 2) - x * (2 * x)) / (q + 1 + x ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div hd_den hqx1.ne'
    refine (((hasDerivAt_id x).sub hd_quo).const_mul c).congr_deriv ?_
    dsimp only [c]; field_simp [hqx1.ne']; ring
  refine ⟨fun t x ↦ (hderiv t x).differentiableAt, by positivity, fun t x hx ↦ ?_,
    fun t x hx ↦ ?_⟩
  · have hqt : 0 < q + t ^ 2 := by positivity
    have hqx1 : 0 < q + 1 + x ^ 2 := by positivity
    have hdiv : F t x / x =
        α * ((q + 1 + t ^ 2) / (q + t ^ 2)) * ((q + x ^ 2) / (q + 1 + x ^ 2)) := by
      dsimp only [F]; field_simp [hx, hqt.ne', hqx1.ne']
    rw [hdiv]
    have ht_b : 1 ≤ (q + 1 + t ^ 2) / (q + t ^ 2) ∧
        (q + 1 + t ^ 2) / (q + t ^ 2) ≤ (q + 1) / q :=
      ⟨(le_div_iff₀ hqt).mpr (by linarith),
        (div_le_div_iff₀ hqt hq_pos).mpr (by nlinarith [sq_nonneg t])⟩
    have hx_b : q / (q + 1) ≤ (q + x ^ 2) / (q + 1 + x ^ 2) ∧
        (q + x ^ 2) / (q + 1 + x ^ 2) ≤ 1 :=
      ⟨(div_le_div_iff₀ hq1_pos hqx1).mpr (by nlinarith [sq_nonneg x]),
        (div_le_iff₀ hqx1).mpr (by linarith)⟩
    refine ⟨?_, ?_⟩
    · calc q / (q + 1) * α = α * 1 * (q / (q + 1)) := by ring
        _ ≤ α * ((q + 1 + t ^ 2) / (q + t ^ 2)) * ((q + x ^ 2) / (q + 1 + x ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_b.1 hα.le) hx_b.1
              (by positivity) (by positivity)
    · calc α * ((q + 1 + t ^ 2) / (q + t ^ 2)) * ((q + x ^ 2) / (q + 1 + x ^ 2))
          ≤ α * ((q + 1) / q) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht_b.2 hα.le) hx_b.2
              (by positivity) (by positivity)
        _ = (q + 1) / q * α := by ring
  · have hqt : 0 < q + t ^ 2 := by positivity
    have hqt1 : 0 < q + 1 + t ^ 2 := by positivity
    have hqx : 0 < q + x ^ 2 := by positivity
    have hqx1 : 0 < q + 1 + x ^ 2 := by positivity
    rw [(hderiv t x).deriv]
    have hel : x * (α * (q + 1 + t ^ 2) / (q + t ^ 2) *
          ((x ^ 4 + (2 * q + 3) * x ^ 2 + q * (q + 1)) / (q + 1 + x ^ 2) ^ 2)) / F t x =
        (x ^ 4 + (2 * q + 3) * x ^ 2 + q * (q + 1)) / ((q + x ^ 2) * (q + 1 + x ^ 2)) := by
      dsimp only [F]; field_simp [hx, hα.ne', hqt.ne', hqt1.ne', hqx.ne', hqx1.ne']
    rw [hel]
    have hden_pos : 0 < (q + x ^ 2) * (q + 1 + x ^ 2) := mul_pos hqx hqx1
    have hmax : max (1 / 2 : ℝ) (2 / (3 + 2 * (0 : ℝ))) = 2 / 3 := by norm_num
    rw [hmax]
    exact ⟨(div_le_div_iff₀ zero_lt_three hden_pos).mpr
        (by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]),
      (div_le_iff₀ hden_pos).mpr (by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)])⟩

/-- Oscillatory positive non-autonomous drift $a(t) = 3 + \sin^2 t$. -/
def nonlinearSimDrift (t : ℝ) : ℝ :=
  3 + Real.sin t ^ 2

theorem nonlinearSimDrift_def (t : ℝ) : nonlinearSimDrift t = 3 + Real.sin t ^ 2 := rfl

@[simp, grind =]
theorem nonlinearSimDrift_apply (t : ℝ) : nonlinearSimDrift t = 3 + Real.sin t ^ 2 := rfl

/-- Rational nonlinear non-autonomous diffusion
$f(\alpha, t, x) = \alpha \frac{(2 + t^2)(1 + x^2) x}{(1 + t^2)(2 + x^2)}$. -/
def nonlinearSimDiffusion (α t x : ℝ) : ℝ :=
  α * ((2 + t ^ 2) * (1 + x ^ 2) * x / ((1 + t ^ 2) * (2 + x ^ 2)))

theorem nonlinearSimDiffusion_def (α t x : ℝ) :
    nonlinearSimDiffusion α t x =
      α * ((2 + t ^ 2) * (1 + x ^ 2) * x / ((1 + t ^ 2) * (2 + x ^ 2))) := rfl

@[simp, grind =]
theorem nonlinearSimDiffusion_apply (α t x : ℝ) :
    nonlinearSimDiffusion α t x =
      α * ((2 + t ^ 2) * (1 + x ^ 2) * x / ((1 + t ^ 2) * (2 + x ^ 2))) := rfl

/-- `nonlinearSimDrift` satisfies `SatisfiesDriftBound` with $h_0 = 1$, $\gamma_* = 0$, and
$\gamma^* = 4$, and satisfies `3 * h ≤ driftIncrement nonlinearSimDrift h k ≤ 4 * h` for every
$h \ge 0$. -/
theorem satisfiesDriftBound_nonlinearSimDrift :
    SatisfiesDriftBound nonlinearSimDrift 1 0 4 ∧
      ∀ {h : ℝ}, 0 ≤ h → ∀ k : ℕ,
        3 * h ≤ driftIncrement nonlinearSimDrift h k ∧
          driftIncrement nonlinearSimDrift h k ≤ 4 * h := by
  have hcont : Continuous nonlinearSimDrift := by unfold nonlinearSimDrift; fun_prop
  have hstep : ∀ {h : ℝ}, 0 ≤ h → ∀ k : ℕ,
      3 * h ≤ driftIncrement nonlinearSimDrift h k ∧
        driftIncrement nonlinearSimDrift h k ≤ 4 * h := fun {h} hh k ↦ by
    rw [driftIncrement_def]
    have hle := gridTime_mono hh (Nat.le_succ k)
    have hlow := intervalIntegral.integral_mono_on (μ := volume) hle
      ((continuous_const : Continuous fun _ : ℝ ↦ (3 : ℝ)).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun s _ ↦ by
        rw [nonlinearSimDrift_apply]; linarith [sq_nonneg (Real.sin s)]
    have hhigh := intervalIntegral.integral_mono_on (μ := volume) hle
      (hcont.intervalIntegrable _ _)
      ((continuous_const : Continuous fun _ : ℝ ↦ (4 : ℝ)).intervalIntegrable _ _) fun s _ ↦ by
        rw [nonlinearSimDrift_apply]; linarith [Real.sin_sq_le_one s]
    have hlen : gridTime h (k + 1) - gridTime h k = h := by rw [gridTime_succ]; ring
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul] at hlow hhigh
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hcont.continuousOn.locallyIntegrableOn measurableSet_Ici, zero_lt_one, by norm_num,
    fun h hh k ↦ ?_⟩, hstep⟩
  obtain ⟨hl, hu⟩ := hstep hh.1.le k
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- Deterministic Lyapunov exponent $\lim_{t \to \infty} \frac{1}{t} \int_0^t (3 + \sin^2 s)\,ds =
\frac{7}{2} > 0$ for `nonlinearSimDrift`. -/
theorem tendsto_time_avg_nonlinearSimDrift :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, nonlinearSimDrift s) atTop (𝓝 (7 / 2)) := by
  have hcont : Continuous nonlinearSimDrift := by unfold nonlinearSimDrift; fun_prop
  have hprim : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ (7 / 2 : ℝ) * u - (1 / 4 : ℝ) * Real.sin (2 * u))
        (nonlinearSimDrift s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ (7 / 2 : ℝ) * u) (7 / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (7 / 2 : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * u))
        ((1 / 2 : ℝ) * Real.cos (2 * s)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      exact ((Real.hasDerivAt_sin (2 * s)).comp s hlin).const_mul (1 / 4 : ℝ) |>.congr_deriv
        (by ring)
    refine (hd1.sub hd2).congr_deriv ?_
    rw [nonlinearSimDrift_apply, Real.cos_two_mul,
      show Real.cos s ^ 2 = 1 - Real.sin s ^ 2 by linarith [Real.sin_sq_add_cos_sq s]]
    ring
  have hint_eq : ∀ t : ℝ,
      ∫ s in (0 : ℝ)..t, nonlinearSimDrift s = (7 / 2 : ℝ) * t - (1 / 4 : ℝ) * Real.sin (2 * t) :=
    fun t ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
        (hcont.intervalIntegrable _ _)]
      simp
  have hrem_zero : Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * t) * t⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      (by simpa using (tendsto_inv_atTop_zero.const_mul (1 / 4 : ℝ)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos (inv_pos.mpr ht)]
    nlinarith [Real.abs_sin_le_one (2 * t), inv_pos.mpr ht]
  have hlim : Tendsto (fun t : ℝ ↦ (7 / 2 : ℝ) - (1 / 4 : ℝ) * Real.sin (2 * t) * t⁻¹)
      atTop (𝓝 (7 / 2)) := by
    simpa using tendsto_const_nhds.sub hrem_zero
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ ?_)
  dsimp only
  rw [hint_eq t]; field_simp [ht.ne']

/-- For every $\alpha > 0$, `nonlinearSimDiffusion α` satisfies standing assumption `(F)` with
$\gamma_* = 0$, $f_* = \alpha / 2$, $f^* = 2\alpha$, and $g^* = 2$. -/
theorem satisfiesAssumptionF_nonlinearSimDiffusion {α : ℝ} (hα : 0 < α) :
    SatisfiesAssumptionF (nonlinearSimDiffusion α) 0 (α / 2) (2 * α) 2 := by
  have h := satisfiesAssumptionF_rationalFamily hα (le_rfl : (1 : ℝ) ≤ 1)
  have heq : (fun t x : ℝ ↦ α * ((1 + 1 + t ^ 2) * (1 + x ^ 2) * x /
      ((1 + t ^ 2) * (1 + 1 + x ^ 2)))) = nonlinearSimDiffusion α := by
    ext t x; rw [nonlinearSimDiffusion_apply]; norm_num
  rw [heq, show (1 : ℝ) / (1 + 1) * α = α / 2 by ring,
    show (1 + 1 : ℝ) / 1 * α = 2 * α by ring] at h
  exact h

/-- **Simultaneous intended-domain non-vacuity of the nonlinear almost-sure and $p$-moment
Milstein Lyapunov bounds** on canonical filtered Wiener space
`(stdWienerInfinitePi, gluedWienerProcess)` for `nonlinearSimDrift` and
`nonlinearSimDiffusion α`. -/
theorem joint_intended_domain_nonvacuity_nonlinear {α : ℝ} (hα : 0 < α) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    let a := nonlinearSimDrift
    let f := nonlinearSimDiffusion α
    let P := stdWienerInfinitePi
    let W := gluedWienerProcess
    HasFiniteDriftLyapunov a ∧ SatisfiesDriftBound a 1 0 4 ∧
      SatisfiesAssumptionF f 0 (α / 2) (2 * α) 2 ∧
      ∃ h_joint ∈ Set.Ioo (0 : ℝ) 1,
        ∃ C_as ≥ (0 : ℝ), ∃ D_as ≥ (0 : ℝ),
        ∃ C_in ≥ (0 : ℝ), ∃ C_out ≥ (0 : ℝ), ∃ D_in ≥ (0 : ℝ), ∃ D_out ≥ (0 : ℝ),
          ∀ h ∈ Set.Ioo 0 h_joint,
            (∀ᵐ ω ∂P,
              erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
                  Real.log |nonlinearMilsteinGrid a f x₀ W h n ω|) atTop ≤
                ((Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
                    Real.log |1 + driftIncrement a h k| / h) atTop +
                  ((2 * α) ^ 2 / 2) * Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
                    ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop -
                  (α / 2) ^ 2 * Filter.liminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
                    ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop +
                  C_as * h : ℝ) : EReal) ∧
              ((Filter.liminf (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
                    Real.log |1 + driftIncrement a h k| / h) atTop +
                  ((α / 2) ^ 2 / 2) * Filter.liminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
                    ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop -
                  (2 * α) ^ 2 * Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
                    ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement a h k) ^ 2) atTop -
                  D_as * Real.sqrt h : ℝ) : EReal) ≤
                erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
                  Real.log |nonlinearMilsteinGrid a f x₀ W h n ω|) atTop) ∧
            erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
                Real.log (∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P)) atTop ≤
              erealLimsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
                (∑ k ∈ Finset.range n, (1 / h) * Real.log ((1 + driftIncrement a h k) ^ p +
                  (p / 2) * ((2 * α) ^ 2 - (3 - 2 * p) * (α / 2) ^ 2) * h /
                    (1 + driftIncrement a h k) ^ (2 - p) + C_in * h ^ 2) +
                ∑ k ∈ Finset.range n,
                  (p * (1 - p) * (α / 2) ^ 2) /
                  (2 * (1 + driftIncrement a h k) ^ 2 +
                    p * ((2 * α) ^ 2 - (3 - 2 * p) * (α / 2) ^ 2) * h +
                    2 * (1 + driftIncrement a h k) ^ (2 - p) * C_in * h ^ 2))) atTop +
                ((C_out * h : ℝ) : EReal) ∧
            erealLiminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
                (∑ k ∈ Finset.range n, (1 / h) * Real.log ((1 + driftIncrement a h k) ^ p +
                  (p / 2) * ((α / 2) ^ 2 - (3 - 2 * p) * (2 * α) ^ 2) * h /
                    (1 + driftIncrement a h k) ^ (2 - p) -
                  D_in * h ^ (3 / 2 : ℝ) / (1 + driftIncrement a h k) ^ (3 - p)) +
                ∑ k ∈ Finset.range n,
                  (p * (1 - p) * (1 + driftIncrement a h k) * (2 * α) ^ 2) /
                  (2 * (1 + driftIncrement a h k) ^ 3 +
                    p * (1 + driftIncrement a h k) * ((α / 2) ^ 2 - (3 - 2 * p) * (2 * α) ^ 2) * h -
                    2 * D_in * h ^ (3 / 2 : ℝ)))) atTop -
                ((D_out * h : ℝ) : EReal) ≤
              erealLiminf (fun n : ℕ ↦ (1 / gridTime h n) *
                Real.log (∫ ω, |nonlinearMilsteinGrid a f x₀ W h n ω| ^ p ∂P)) atTop := by
  dsimp only
  let ℱ := Filtration.natural gluedWienerProcess
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ gluedWienerProcess
      stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have ha := satisfiesDriftBound_nonlinearSimDrift.1
  have hf := satisfiesAssumptionF_nonlinearSimDiffusion hα
  obtain ⟨h3, hh3, C_as, hCas, D_as, hDas, hthm3⟩ :=
    thm3_nonlinear_as_lyapunov_bounds hW ha hf hx₀
  obtain ⟨h4, hh4, C_in, hCin, C_out, hCout, D_in, hDin, D_out, hDout, hthm4⟩ :=
    thm4_nonlinear_pmoment_lyapunov_bounds hW ha hf hx₀ hp
  refine ⟨ha.hasFiniteDriftLyapunov, ha, hf, min h3 h4,
    ⟨lt_min hh3.1 hh4.1, (min_le_left _ _).trans_lt hh3.2⟩,
    C_as, hCas, D_as, hDas, C_in, hCin, C_out, hCout, D_in, hDin, D_out, hDout, fun h hh ↦ ?_⟩
  have hh_3 : h ∈ Set.Ioo 0 h3 := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hh_4 : h ∈ Set.Ioo 0 h4 := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
  exact ⟨((hthm3 h hh_3).mono fun _ hω ↦ ⟨hω.1, hω.2.1⟩),
    (hthm4 h hh_4).2.1, (hthm4 h hh_4).2.2⟩

end NonlinearSimulationBenchmark

/-! ### 3. Genuine Nonlinear Stabilization-by-Noise Benchmark -/

section NonlinearStabilizationBenchmark

/-- Genuinely nonlinear non-autonomous diffusion
$f_\alpha(t, x) = \alpha \frac{(10 + t^2)(9 + x^2) x}{(9 + t^2)(10 + x^2)}$ with sector ratio
$f_* = \frac{9}{10}\alpha$, $f^* = \frac{10}{9}\alpha$ satisfying
$\frac{1}{2} f^{*2} - f_*^2 = -\frac{1561}{8100}\alpha^2 < 0$. -/
def nonlinearStabilizationDiffusion (α t x : ℝ) : ℝ :=
  α * ((10 + t ^ 2) * (9 + x ^ 2) * x / ((9 + t ^ 2) * (10 + x ^ 2)))

theorem nonlinearStabilizationDiffusion_def (α t x : ℝ) :
    nonlinearStabilizationDiffusion α t x =
      α * ((10 + t ^ 2) * (9 + x ^ 2) * x / ((9 + t ^ 2) * (10 + x ^ 2))) := rfl

@[simp, grind =]
theorem nonlinearStabilizationDiffusion_apply (α t x : ℝ) :
    nonlinearStabilizationDiffusion α t x =
      α * ((10 + t ^ 2) * (9 + x ^ 2) * x / ((9 + t ^ 2) * (10 + x ^ 2))) := rfl

/-- For every $\alpha > 0$, `nonlinearStabilizationDiffusion α` satisfies standing assumption `(F)`
with $\gamma_* = 0$, $f_* = \frac{9}{10}\alpha$, $f^* = \frac{10}{9}\alpha$, and $g^* = 2$. -/
theorem satisfiesAssumptionF_nonlinearStabilizationDiffusion {α : ℝ} (hα : 0 < α) :
    SatisfiesAssumptionF (nonlinearStabilizationDiffusion α)
      0 ((9 / 10 : ℝ) * α) ((10 / 9 : ℝ) * α) 2 := by
  have h := satisfiesAssumptionF_rationalFamily hα (by norm_num : (1 : ℝ) ≤ 9)
  have heq : (fun t x : ℝ ↦ α * ((9 + 1 + t ^ 2) * (9 + x ^ 2) * x /
      ((9 + t ^ 2) * (9 + 1 + x ^ 2)))) = nonlinearStabilizationDiffusion α := by
    ext t x; rw [nonlinearStabilizationDiffusion_apply]; norm_num
  rw [heq, show (9 : ℝ) / (9 + 1) * α = (9 / 10 : ℝ) * α by ring,
    show (9 + 1 : ℝ) / 9 * α = (10 / 9 : ℝ) * α by ring] at h
  exact h

/-- **Nonlinear stabilization by noise** on canonical filtered Wiener space: although the
deterministic non-autonomous drift `nonlinearSimDrift` ($a(t) = 3 + \sin^2 t$) has strictly
positive Lyapunov exponent $\frac{7}{2} > 0$, for every noise intensity $\alpha \ge 10$ and initial
value $x_0 \neq 0$ there exists $h_{\mathrm{stab}} > 0$ such that for every $h \in (0,
h_{\mathrm{stab}})$ the nonlinear Milstein trajectory driven by `nonlinearStabilizationDiffusion α`
is almost surely exponentially stable (`erealLimsup < 0`). -/
theorem nonlinearStabilization_benchmark {α : ℝ} (hα : 10 ≤ α) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, nonlinearSimDrift s) atTop (𝓝 (7 / 2)) ∧
      ∃ h_stab > 0, ∀ h ∈ Set.Ioo 0 h_stab, ∀ᵐ ω ∂stdWienerInfinitePi,
        erealLimsup (fun n : ℕ ↦ (1 / gridTime h n) *
          Real.log |nonlinearMilsteinGrid nonlinearSimDrift
            (nonlinearStabilizationDiffusion α) x₀ gluedWienerProcess h n ω|) atTop <
          (0 : EReal) := by
  refine ⟨tendsto_time_avg_nonlinearSimDrift, ?_⟩
  have hα_pos : 0 < α := by linarith
  let ℱ := Filtration.natural gluedWienerProcess
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ gluedWienerProcess
      stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  obtain ⟨ha, hstep_a⟩ := satisfiesDriftBound_nonlinearSimDrift
  have hf := satisfiesAssumptionF_nonlinearStabilizationDiffusion hα_pos
  obtain ⟨h_star, hh_star, C_up, hCup_nn, _, _, hthm3⟩ :=
    thm3_nonlinear_as_lyapunov_bounds hW ha hf hx₀
  let h_stab : ℝ := min (min h_star (1 / 40 : ℝ)) (1 / (2 * (C_up + 1)))
  have hh_stab_pos : 0 < h_stab :=
    lt_min (lt_min hh_star.1 (by norm_num)) (div_pos one_pos (by positivity))
  refine ⟨h_stab, hh_stab_pos, fun h hh ↦ ?_⟩
  have hh_s : h ∈ Set.Ioo 0 h_star :=
    ⟨hh.1, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hh40 : h ≤ 1 / 40 := (hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hh_C : C_up * h < 1 / 2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * (C_up + 1))).mp
      (hh.2.trans_le (min_le_right _ _))
    nlinarith [hh.1]
  have havg_bdd : ∀ {d : ℕ → ℝ} {L U : ℝ}, (∀ k, L ≤ d k ∧ d k ≤ U) →
      ∀ᶠ n : ℕ in atTop, L ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d k ∧
        (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d k ≤ U :=
    fun {d L U} hLU ↦ (eventually_gt_atTop 0).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlow : (n : ℝ) * L ≤ ∑ k ∈ Finset.range n, d k := by
        simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ (hLU k).1
      have hhigh : ∑ k ∈ Finset.range n, d k ≤ (n : ℝ) * U := by
        simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) ↦ (hLU k).2
      refine ⟨?_, ?_⟩
      · calc L = (1 / (n : ℝ)) * ((n : ℝ) * L) := by field_simp [hn_pos.ne']
          _ ≤ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d k :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
      · calc (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, d k
            ≤ (1 / (n : ℝ)) * ((n : ℝ) * U) := mul_le_mul_of_nonneg_left hhigh (by positivity)
          _ = U := by field_simp [hn_pos.ne']
  have hlog_le4 : Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
      Real.log |1 + driftIncrement nonlinearSimDrift h k| / h) atTop ≤ 4 := by
    have hterm : ∀ k, 0 ≤ Real.log |1 + driftIncrement nonlinearSimDrift h k| / h ∧
        Real.log |1 + driftIncrement nonlinearSimDrift h k| / h ≤ 4 := fun k ↦ by
      obtain ⟨hl, hu⟩ := hstep_a hh.1.le k
      have hpos : 1 ≤ 1 + driftIncrement nonlinearSimDrift h k := by linarith [hh.1]
      rw [abs_of_pos (by linarith)]
      refine ⟨div_nonneg (Real.log_nonneg hpos) hh.1.le, (div_le_iff₀ hh.1).mpr ?_⟩
      exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hbdd := havg_bdd hterm
    exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_bdd ⟨0, 4, hbdd⟩)
      (hbdd.mono fun _ h ↦ h.2)
  have hinv_bds : ∀ k, (100 / 121 : ℝ) ≤ 1 / (1 + driftIncrement nonlinearSimDrift h k) ^ 2 ∧
      1 / (1 + driftIncrement nonlinearSimDrift h k) ^ 2 ≤ 1 := fun k ↦ by
    obtain ⟨hl, hu⟩ := hstep_a hh.1.le k
    have hge1 : 1 ≤ 1 + driftIncrement nonlinearSimDrift h k := by linarith [hh.1]
    have hle11 : 1 + driftIncrement nonlinearSimDrift h k ≤ 11 / 10 := by linarith
    refine ⟨?_, (div_le_one (by positivity)).mpr (by nlinarith)⟩
    have hsq_le : (1 + driftIncrement nonlinearSimDrift h k) ^ 2 ≤ 121 / 100 := by nlinarith
    exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
  have hinv_avg := havg_bdd hinv_bds
  have hls_inv : Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.range n,
      1 / (1 + driftIncrement nonlinearSimDrift h k) ^ 2) atTop ≤ 1 :=
    Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_bdd ⟨100 / 121, 1, hinv_avg⟩)
      (hinv_avg.mono fun _ h ↦ h.2)
  have hli_inv : (100 / 121 : ℝ) ≤ Filter.liminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement nonlinearSimDrift h k) ^ 2) atTop :=
    Filter.le_liminf_of_le (isCoboundedUnder_ge_of_eventually_bdd ⟨100 / 121, 1, hinv_avg⟩)
      (hinv_avg.mono fun _ h ↦ h.1)
  refine (hthm3 h hh_s).mono fun ω hω ↦ hω.1.trans_lt (EReal.coe_neg'.mpr ?_)
  have hα_sq : 100 ≤ α ^ 2 := by nlinarith
  have ht_high : (((10 / 9 : ℝ) * α) ^ 2 / 2) * Filter.limsup (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement nonlinearSimDrift h k) ^ 2) atTop ≤
      (50 / 81 : ℝ) * α ^ 2 :=
    (mul_le_mul_of_nonneg_left hls_inv (by positivity)).trans_eq (by ring)
  have ht_low : (81 / 121 : ℝ) * α ^ 2 ≤ ((9 / 10 : ℝ) * α) ^ 2 *
      Filter.liminf (fun n : ℕ ↦ (1 / (n : ℝ)) *
        ∑ k ∈ Finset.range n, 1 / (1 + driftIncrement nonlinearSimDrift h k) ^ 2) atTop :=
    (show (81 / 121 : ℝ) * α ^ 2 = ((9 / 10 : ℝ) * α) ^ 2 * (100 / 121 : ℝ) by ring).trans_le
      (mul_le_mul_of_nonneg_left hli_inv (by positivity))
  linarith

end NonlinearStabilizationBenchmark

end Papers.arxiv_2608_09756

end
