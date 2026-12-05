module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Virginia Worf, "MA(1)
   processes with Laplace innovations conditioned to stay positive", arXiv:2609.08794v1,
   https://arxiv.org/abs/2609.08794v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08794.InvariantAndAsymptotics
public import Papers.arxiv_2609_08794.PosThetaGF

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Persistence Asymptotics and Limiting Process for $0 < \theta < 1$

Formalizes Section 3.2 of `arXiv:2609.08794`, covering the small positive regime $0 < \theta < 1$
and $\xi \in [0, 1)$ with persistence rate $\lambda = (1 - \xi)(1 - \theta)$:

- `tendsto_persistenceProbStarted_div_of_lt_one_of_pos`, `asymptotic_pos_theta_pos_y`:
  started persistence asymptotics for $y > 0$ (and $y \ge 0$) (Lemma 3.4).
- `posSmallV`, `differentiable_posSmallV`, `posSmallV_eq_qExp_inv_mul`,
  `singularities_pos_theta`: entire analytic continuation of $v_y(z)$ for $y \le 0$ (Lemma 3.5).
- `hPosSmall`, `continuous_hPosSmall`, `isRightEigenfunction_hPosSmall`, `hPosSmall_pos`:
  the candidate right eigenfunction $h_{\theta, \xi}$, verification of the right eigenfunction
  equation, and strict positivity on $\mathbb{R}$ (Lemma 3.6).
- `posSmallF`, `analyticOnNhd_posSmallF`, `gf_pos_theta_le1`: analytic continuation and dominant
  simple pole of $\hat{P}_{\xi, y, \theta}(z)$ on $|z| < \lambda^{-1}$ (Lemma 3.7).
- `tendsto_persistenceProbStarted_div_of_lt_one_of_nonpos`, `asymptotic_pos_theta_neg_y`,
  `tendsto_persistenceProbStarted_div_of_lt_one`: started persistence asymptotics for $y \le 0$
  and for all $y \in \mathbb{R}$ (Lemma 3.8).
- `tendsto_persistenceProb_div_of_lt_one`, `asymptotic_pos_theta_uncond`: unconditional
  persistence asymptotics proved directly from the unconditional generating function.
- `isMarkovKernel_reducedLimKernel_posSmall`, `theorem1_1_i`: existence of the limiting Doob
  $h$-transform Markov chain on $\mathbb{R}$ (Theorem 1.1(i)).

## Source correspondence

Corresponds to Section 3.2 (`\label{asymptotic_pos_theta_pos_y}`,
`\label{singularities_pos_theta}`, `\label{h_eigenfct_pos_theta}`, `\label{gf_pos_theta_le1}`,
`\label{asymptotic_pos_theta_neg_y}`, and Proof of Theorem 1.1(i)) of `arXiv:2609.08794`, proved
directly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set Topology Complex Asymptotics
open scoped ENNReal

/-! ### 1. Lemma 3.4 (`asymptotic_pos_theta_pos_y`): started asymptotics for $y \ge 0$ -/

private lemma qPochhammerInf_self_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < TauCeti.qPochhammerInf θ θ := by
  have hq : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hnn : 0 ≤ TauCeti.qPochhammerInf θ θ :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hq θ)
      (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hθ1 hθ0.le hθ1.le m).le)
  have hne : TauCeti.qPochhammerInf θ θ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  exact lt_of_le_of_ne hnn hne.symm

private lemma qPochhammerInf_ofReal_self {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    TauCeti.qPochhammerInf (θ : ℂ) (θ : ℂ) = ((TauCeti.qPochhammerInf θ θ : ℝ) : ℂ) := by
  have hq : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hqC : ‖(θ : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have h1 : Tendsto (fun m ↦ ((TauCeti.qPochhammer θ θ m : ℝ) : ℂ)) atTop
      (𝓝 ((TauCeti.qPochhammerInf θ θ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq θ)
  have h2 : Tendsto (fun m ↦ TauCeti.qPochhammer (θ : ℂ) (θ : ℂ) m) atTop
      (𝓝 (TauCeti.qPochhammerInf (θ : ℂ) (θ : ℂ))) :=
    TauCeti.tendsto_qPochhammer hqC (θ : ℂ)
  have heq : ∀ m, TauCeti.qPochhammer (θ : ℂ) (θ : ℂ) m =
      ((TauCeti.qPochhammer θ θ m : ℝ) : ℂ) :=
    fun m ↦ by simpa using (TauCeti.map_qPochhammer Complex.ofRealHom θ θ m).symm
  exact tendsto_nhds_unique (h2.congr heq) h1

/-- Started persistence ratio convergence for $0 < \theta < 1$, $\xi \in [0, 1)$, and $y \ge 0$:
$p_n^{\xi, y}(\theta) / ((\lambda (\theta; \theta)_\infty)^{-1} \lambda^{n+1}) \to
\exp(\frac{\theta}{\theta - 1} y)$. -/
theorem tendsto_persistenceProbStarted_div_of_lt_one_of_nonneg {θ ξ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hy : 0 ≤ y) :
    Tendsto (fun n : ℕ ↦
      persistenceProbStarted ξ θ y n /
        ((((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ *
          ((1 - ξ) * (1 - θ)) ^ (n + 1)))
      atTop (𝓝 (Real.exp (θ / (θ - 1) * y))) := by
  have hq : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hinf_pos : 0 < TauCeti.qPochhammerInf θ θ := qPochhammerInf_self_pos hθ0 hθ1
  have hlam_pos : 0 < (1 - ξ) * (1 - θ) := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have h1θ_ne : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  have hθ_ne : θ ≠ 1 := hθ1.ne
  have hratio : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammerInf θ θ / TauCeti.qPochhammer θ θ n)
      atTop (𝓝 1) := by
    have hdiv := (tendsto_const_nhds (x := TauCeti.qPochhammerInf θ θ)).div
      (TauCeti.tendsto_qPochhammer hq θ) hinf_pos.ne'
    rw [div_self hinf_pos.ne'] at hdiv
    exact hdiv
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (θ * (1 - θ ^ n) / (θ - 1) * y))
      atTop (𝓝 (Real.exp (θ / (θ - 1) * y))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    have hpow : Tendsto (fun n : ℕ ↦ θ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1
    simpa only [sub_zero, mul_one] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul θ).div_const (θ - 1)).mul_const y
  have hprod := hratio.mul hexp
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [persistenceProbStarted_of_nonneg_of_pos hθ0 hξ0 hξ1.le hy hn,
    posC_def, qFactorial_eq_qPochhammer_div hθ_ne, posAlpha_eq_mul_div hθ_ne]
  have hpoch_ne : TauCeti.qPochhammer θ θ n ≠ 0 :=
    (TauCeti.qPochhammer_pos hθ1 hθ0.le hθ1.le n).ne'
  have hhex : -(θ * (1 - θ ^ n) / (1 - θ)) * y = θ * (1 - θ ^ n) / (θ - 1) * y := by
    have hθ1_ne : θ - 1 ≠ 0 := sub_ne_zero.mpr hθ_ne
    field_simp [h1θ_ne, hθ1_ne]
    ring
  rw [hhex, pow_succ' ((1 - ξ) * (1 - θ)) n]
  have hpow_ne : (1 - θ) ^ n ≠ 0 := pow_ne_zero n h1θ_ne
  have hξ_pow_ne : (1 - ξ) ^ n ≠ 0 := pow_ne_zero n (sub_pos.mpr hξ1).ne'
  field_simp [hlam_pos.ne', hinf_pos.ne', hpoch_ne, hpow_ne, hξ_pow_ne]
  rw [← mul_pow]

/-- Started persistence ratio convergence for $0 < \theta < 1$, $\xi \in [0, 1)$, and $y > 0$. -/
theorem tendsto_persistenceProbStarted_div_of_lt_one_of_pos {θ ξ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦
      persistenceProbStarted ξ θ y n /
        ((((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ *
          ((1 - ξ) * (1 - θ)) ^ (n + 1)))
      atTop (𝓝 (Real.exp (θ / (θ - 1) * y))) :=
  tendsto_persistenceProbStarted_div_of_lt_one_of_nonneg hθ0 hθ1 hξ0 hξ1 hy.le

/-- Lemma 3.4 (`asymptotic_pos_theta_pos_y`): for $0 < \theta < 1$, $\xi \in [0, 1)$, and
$y > 0$,
$p_n^{\xi, y}(\theta) \sim \frac{1}{\lambda (\theta; \theta)_\infty}
e^{\frac{\theta}{\theta - 1} y} \lambda^{n+1}$ as $n \to \infty$,
where $\lambda = (1 - \xi)(1 - \theta)$. -/
theorem asymptotic_pos_theta_pos_y {θ ξ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hy : 0 < y) :
    (fun n : ℕ ↦ persistenceProbStarted ξ θ y n) ~[atTop]
      fun n : ℕ ↦
        ((((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ *
          Real.exp (θ / (θ - 1) * y)) * ((1 - ξ) * (1 - θ)) ^ (n + 1) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := tendsto_persistenceProbStarted_div_of_lt_one_of_pos hθ0 hθ1 hξ0 hξ1 hy
  have hexp_ne : Real.exp (θ / (θ - 1) * y) ≠ 0 := (Real.exp_pos _).ne'
  have hdiv := hlim.div_const (Real.exp (θ / (θ - 1) * y))
  rw [div_self hexp_ne] at hdiv
  have hlam_ne : (1 - ξ) * (1 - θ) ≠ 0 := (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)).ne'
  have hinf_ne : TauCeti.qPochhammerInf θ θ ≠ 0 := (qPochhammerInf_self_pos hθ0 hθ1).ne'
  refine hdiv.congr fun n ↦ ?_
  have hpow_ne : ((1 - ξ) * (1 - θ)) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hlam_ne
  simp only [Pi.div_apply]
  field_simp [hlam_ne, hinf_ne, hexp_ne, hpow_ne]

/-! ### 2. `posSmallV` and Lemma 3.5 (`singularities_pos_theta`) -/

/-- Entire analytic continuation $v_y(z)$ for $0 < \theta < 1$:
$v_y(z) = e^{\frac{\theta y}{1-\theta}} \sum_{m=0}^\infty \frac{(-\theta y / (1-\theta))^m}{m!}
(-\xi z (1-\theta); \theta)_m$. -/
noncomputable def posSmallV (θ ξ y : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (θ * y / (1 - θ)) : ℂ) *
    ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
      TauCeti.qPochhammer (-(ξ : ℂ) * z * (1 - (θ : ℂ))) (θ : ℂ) m

lemma posSmallV_def (θ ξ y : ℝ) (z : ℂ) :
    posSmallV θ ξ y z =
      (Real.exp (θ * y / (1 - θ)) : ℂ) *
        ∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
          TauCeti.qPochhammer (-(ξ : ℂ) * z * (1 - (θ : ℂ))) (θ : ℂ) m := by
  unfold posSmallV; rfl

@[simp]
lemma posSmallV_xi_zero (θ y : ℝ) (z : ℂ) : posSmallV θ 0 y z = 1 := by
  rw [posSmallV_def]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, TauCeti.qPochhammer_zero_left, mul_one]
  have hsum : (∑' m : ℕ, ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) =
      Complex.exp ((-(θ * y / (1 - θ)) : ℝ) : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((-(θ * y / (1 - θ)) : ℝ) : ℂ)).tsum_eq
  rw [hsum, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

@[simp]
lemma posSmallV_zero_y (θ ξ : ℝ) (z : ℂ) : posSmallV θ ξ 0 z = 1 := by
  rw [posSmallV_def]
  simp only [mul_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, neg_zero,
    Complex.ofReal_zero]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

lemma posSmallV_eq_ofReal (θ ξ y x : ℝ) :
    posSmallV θ ξ y (x : ℂ) =
      ((Real.exp (θ * y / (1 - θ)) *
        ∑' m : ℕ, (-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) *
          TauCeti.qPochhammer (-(ξ * x * (1 - θ))) θ m : ℝ) : ℂ) := by
  rw [posSmallV_def, Complex.ofReal_mul]
  congr 1
  let f : ℕ → ℝ := fun m ↦
    (-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) * TauCeti.qPochhammer (-(ξ * x * (1 - θ))) θ m
  have hcast : (fun m : ℕ ↦ (f m : ℂ)) = fun m ↦
      ((-(θ * y / (1 - θ)) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) *
        TauCeti.qPochhammer (-(ξ : ℂ) * (x : ℂ) * (1 - (θ : ℂ))) (θ : ℂ) m := by
    ext m
    dsimp only [f]
    have hqp : ((TauCeti.qPochhammer (-(ξ * x * (1 - θ))) θ m : ℝ) : ℂ) =
        TauCeti.qPochhammer (-(ξ : ℂ) * (x : ℂ) * (1 - (θ : ℂ))) (θ : ℂ) m := by
      simpa using TauCeti.map_qPochhammer Complex.ofRealHom (-(ξ * x * (1 - θ))) θ m
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, hqp]
  rw [← hcast]
  by_cases hs : Summable f
  · exact (Complex.hasSum_ofReal.mpr hs.hasSum).tsum_eq
  · have hns : ¬ Summable fun m : ℕ ↦ (f m : ℂ) := fun h ↦ hs <| by
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.summable h
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, Complex.ofReal_zero]

lemma posSmallV_real_im_zero (θ ξ y x : ℝ) : (posSmallV θ ξ y (x : ℂ)).im = 0 := by
  rw [posSmallV_eq_ofReal, Complex.ofReal_im]

private lemma differentiable_qPochhammer_param (a q : ℂ) (m : ℕ) :
    Differentiable ℂ fun w : ℂ ↦ TauCeti.qPochhammer (a * w) q m := by
  induction m with
  | zero => simpa only [TauCeti.qPochhammer_zero] using differentiable_const (1 : ℂ)
  | succ k ih =>
    have hsucc : (fun w : ℂ ↦ TauCeti.qPochhammer (a * w) q (k + 1)) =
        fun w ↦ TauCeti.qPochhammer (a * w) q k * (1 - (a * w) * q ^ k) :=
      funext fun w ↦ TauCeti.qPochhammer_succ (a * w) q k
    rw [hsucc]
    exact ih.mul ((differentiable_const 1).sub ((differentiable_id.const_mul a).mul_const _))

/-- Lemma 3.5 (`singularities_pos_theta`), entireness: for $0 < \theta < 1$, $v_y(z)$ is an
entire function of $z \in \mathbb{C}$. -/
theorem differentiable_posSmallV {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ξ y : ℝ) :
    Differentiable ℂ (posSmallV θ ξ y) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  let a : ℝ := -(θ * y / (1 - θ))
  let C : ℝ := Real.exp (|ξ| * R)
  let u : ℕ → ℝ := fun m ↦ |a| ^ m / (m.factorial : ℝ) * C
  have hq : ‖(θ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hu : Summable u := (Real.summable_pow_div_factorial |a|).mul_right C
  let F : ℕ → ℂ → ℂ := fun m w ↦
    (a : ℂ) ^ m / (m.factorial : ℂ) *
      TauCeti.qPochhammer (-(ξ : ℂ) * w * (1 - (θ : ℂ))) (θ : ℂ) m
  have hF_diff : ∀ m : ℕ, DifferentiableOn ℂ (F m) (Metric.ball 0 R) := fun m ↦ by
    have hqP : Differentiable ℂ fun w : ℂ ↦
        TauCeti.qPochhammer (-(ξ : ℂ) * (1 - (θ : ℂ)) * w) (θ : ℂ) m :=
      differentiable_qPochhammer_param (-(ξ : ℂ) * (1 - (θ : ℂ))) (θ : ℂ) m
    have heq : (fun w : ℂ ↦ TauCeti.qPochhammer (-(ξ : ℂ) * w * (1 - (θ : ℂ))) (θ : ℂ) m) =
        fun w ↦ TauCeti.qPochhammer (-(ξ : ℂ) * (1 - (θ : ℂ)) * w) (θ : ℂ) m :=
      funext fun w ↦ by ring_nf
    have hqP' : Differentiable ℂ fun w : ℂ ↦
        TauCeti.qPochhammer (-(ξ : ℂ) * w * (1 - (θ : ℂ))) (θ : ℂ) m := by
      rw [heq]; exact hqP
    exact ((differentiable_const _).mul hqP').differentiableOn
  have hF_le : ∀ (m : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → ‖F m w‖ ≤ u m := fun m w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hqp_bd : ‖TauCeti.qPochhammer (-(ξ : ℂ) * w * (1 - (θ : ℂ))) (θ : ℂ) m‖ ≤ C := by
      refine (QCalculus.norm_qPochhammer_le_exp _ hq m).trans (Real.exp_le_exp.mpr ?_)
      have harg : ‖-(ξ : ℂ) * w * (1 - (θ : ℂ))‖ ≤ |ξ| * R * (1 - θ) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          show 1 - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (sub_pos.mpr hθ1).le]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw.le (abs_nonneg ξ)) (sub_pos.mpr hθ1).le
      have h1θ_norm : 1 - ‖(θ : ℂ)‖ = 1 - θ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]
      rw [h1θ_norm, div_le_iff₀ (sub_pos.mpr hθ1)]
      exact harg.trans_eq (by ring)
    dsimp only [F, u]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hqp_bd (div_nonneg (pow_nonneg (abs_nonneg a) m)
      (Nat.cast_nonneg _))
  have hdiffOn : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' m : ℕ, F m w) (Metric.ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le
  have hposV_eq : posSmallV θ ξ y = fun w : ℂ ↦
      (Real.exp (θ * y / (1 - θ)) : ℂ) * ∑' m : ℕ, F m w := by
    ext w; rw [posSmallV_def]
  rw [hposV_eq]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  exact (differentiableAt_const _).mul
    (hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem))

private lemma summable_norm_qExp_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {w : ℂ}
    (hw : ‖w‖ < (1 - θ)⁻¹) :
    Summable fun j : ℕ ↦ ‖w ^ j / QAnalogue.qFactorial (θ : ℂ) j‖ := by
  have hnorm_lt : ‖(‖w‖ : ℂ)‖ < (1 - θ)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)] using hw
  have hsum := (hasSum_qExp_of_lt_one hθ0 hθ1 hnorm_lt).summable
  refine (Complex.reCLM.summable hsum).congr fun j ↦ ?_
  rw [Complex.reCLM_apply, ← Complex.ofReal_pow,
    show QAnalogue.qFactorial (θ : ℂ) j = ((QAnalogue.qFactorial θ j : ℝ) : ℂ) by
      simpa using (QAnalogue.map_qFactorial Complex.ofRealHom θ j).symm,
    ← Complex.ofReal_div, Complex.ofReal_re, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ0.le j).le]

/-- Lemma 3.5 (`singularities_pos_theta`), series identity on $\|-\xi z\| < (1 - \theta)^{-1}$:
$v_y(z) = \frac{1}{e_\theta(-\xi z)} \sum_{j=0}^\infty \frac{(-\xi z)^j}{[j]_\theta!}
e^{\frac{\theta (1 - \theta^j)}{1 - \theta} y}$. -/
theorem posSmallV_eq_qExp_inv_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ξ y : ℝ) {z : ℂ}
    (hz : ‖-(ξ : ℂ) * z‖ < (1 - θ)⁻¹) :
    posSmallV θ ξ y z =
      (qExp θ (-(ξ : ℂ) * z))⁻¹ *
        ∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
          (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) := by
  let a : ℝ := -(θ * y / (1 - θ))
  let w : ℂ := -(ξ : ℂ) * z
  let F : ℕ → ℕ → ℂ := fun m j ↦
    ((a : ℂ) ^ m / (m.factorial : ℂ)) *
      ((w * (θ : ℂ) ^ m) ^ j / QAnalogue.qFactorial (θ : ℂ) j)
  let u : ℕ → ℝ := fun m ↦ |a| ^ m / (m.factorial : ℝ)
  let v : ℕ → ℝ := fun j ↦ ‖w ^ j / QAnalogue.qFactorial (θ : ℂ) j‖
  have hu : Summable u := Real.summable_pow_div_factorial |a|
  have hv : Summable v := summable_norm_qExp_lt_one hθ0 hθ1 hz
  have huv_prod : Summable fun p : ℕ × ℕ ↦ u p.1 * v p.2 := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg
      (div_nonneg (pow_nonneg (abs_nonneg a) _) (Nat.cast_nonneg _)) (norm_nonneg _)).mpr
      ⟨fun m ↦ hv.mul_left (u m), ?_⟩
    simpa only [tsum_mul_left] using hu.mul_right (∑' j : ℕ, v j)
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖Function.uncurry F p‖ := by
    refine huv_prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [Function.uncurry, F, u, v]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (pow_nonneg (abs_nonneg a) p.1) (Nat.cast_nonneg _))
    rw [norm_div, norm_pow, norm_mul, mul_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hθ0.le, norm_div, norm_pow]
    have hpow_le : (θ ^ p.1) ^ p.2 ≤ 1 :=
      pow_le_one₀ (pow_nonneg hθ0.le p.1) (pow_le_one₀ hθ0.le hθ1.le)
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) p.2) hpow_le) (norm_nonneg _)
  have hF : Summable (Function.uncurry F) := hF_norm.of_norm
  have hq : ‖(θ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have h1w : ‖w * (1 - (θ : ℂ))‖ < 1 := by
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    rw [norm_mul, show 1 - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg h1θ.le]
    exact (lt_div_iff₀ h1θ).mp (by simpa [w, one_div] using hz)
  have hqExp_ne : qExp θ w ≠ 0 := by
    rw [qExp_of_lt_one hθ1]
    exact inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq h1w)
  have hcol : ∀ m : ℕ, (∑' j : ℕ, F m j) =
      ((a : ℂ) ^ m / (m.factorial : ℂ)) *
        (qExp θ w * TauCeti.qPochhammer (w * (1 - (θ : ℂ))) (θ : ℂ) m) := fun m ↦ by
    have hw_m : ‖w * (θ : ℂ) ^ m‖ < (1 - θ)⁻¹ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ0.le]
      exact (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ hθ0.le hθ1.le)).trans_lt
        (show ‖w‖ < (1 - θ)⁻¹ from hz)
    have hmul := (hasSum_qExp_of_lt_one hθ0 hθ1 hw_m).mul_left ((a : ℂ) ^ m / (m.factorial : ℂ))
    have hpoch := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (w * (1 - (θ : ℂ))) m
    have hne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq h1w
    rw [hpoch] at hne
    have hpoch_ne : TauCeti.qPochhammer (w * (1 - (θ : ℂ))) (θ : ℂ) m ≠ 0 :=
      left_ne_zero_of_mul hne
    have htail_ne : TauCeti.qPochhammerInf (w * (1 - (θ : ℂ)) * (θ : ℂ) ^ m) (θ : ℂ) ≠ 0 :=
      right_ne_zero_of_mul hne
    have hqExp_m : qExp θ (w * (θ : ℂ) ^ m) =
        qExp θ w * TauCeti.qPochhammer (w * (1 - (θ : ℂ))) (θ : ℂ) m := by
      rw [qExp_of_lt_one hθ1, qExp_of_lt_one hθ1,
        show w * (θ : ℂ) ^ m * (1 - (θ : ℂ)) = w * (1 - (θ : ℂ)) * (θ : ℂ) ^ m by ring,
        hpoch]
      field_simp [hpoch_ne, htail_ne]
    simpa only [F, hqExp_m] using hmul.tsum_eq
  have hlhs : (∑' m : ℕ, ∑' j : ℕ, F m j) =
      qExp θ w * ∑' m : ℕ, ((a : ℂ) ^ m / (m.factorial : ℂ)) *
        TauCeti.qPochhammer (w * (1 - (θ : ℂ))) (θ : ℂ) m := by
    rw [tsum_congr hcol, ← tsum_mul_left]
    exact tsum_congr fun m ↦ mul_left_comm _ _ _
  have hrow : ∀ j : ℕ, (∑' m : ℕ, F m j) =
      (w ^ j / QAnalogue.qFactorial (θ : ℂ) j) *
        Complex.exp ((a : ℂ) * (θ : ℂ) ^ j) := fun j ↦ by
    have hexp := NormedSpace.expSeries_div_hasSum_exp ((a : ℂ) * (θ : ℂ) ^ j)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    have hmul := hexp.mul_left (w ^ j / QAnalogue.qFactorial (θ : ℂ) j)
    have heq_f : (fun m : ℕ ↦ (w ^ j / QAnalogue.qFactorial (θ : ℂ) j) *
          (((a : ℂ) * (θ : ℂ) ^ j) ^ m / (m.factorial : ℂ))) =
        fun m : ℕ ↦ F m j := funext fun m ↦ by
      dsimp only [F, w]
      simp only [mul_pow, ← pow_mul]
      rw [mul_comm j m]
      ring
    rw [heq_f] at hmul
    exact hmul.tsum_eq
  have hrhs : (∑' j : ℕ, ∑' m : ℕ, F m j) =
      ∑' j : ℕ, w ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        Complex.exp ((a : ℂ) * (θ : ℂ) ^ j) := tsum_congr hrow
  have heq : qExp θ w * ∑' m : ℕ, ((a : ℂ) ^ m / (m.factorial : ℂ)) *
        TauCeti.qPochhammer (w * (1 - (θ : ℂ))) (θ : ℂ) m =
      ∑' j : ℕ, w ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        Complex.exp ((a : ℂ) * (θ : ℂ) ^ j) := by
    rw [← hlhs, ← hrhs]
    exact hF.tsum_comm.symm
  have hexp_mul := congr_arg ((Real.exp (θ * y / (1 - θ)) : ℂ) * ·) heq
  have hmul_lhs : (Real.exp (θ * y / (1 - θ)) : ℂ) *
      (qExp θ w * ∑' m : ℕ, ((a : ℂ) ^ m / (m.factorial : ℂ)) *
        TauCeti.qPochhammer (w * (1 - (θ : ℂ))) (θ : ℂ) m) =
      qExp θ w * posSmallV θ ξ y z := by
    rw [posSmallV_def]
    dsimp only [a, w]
    exact mul_left_comm _ _ _
  have hmul_rhs : (Real.exp (θ * y / (1 - θ)) : ℂ) *
      (∑' j : ℕ, w ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        Complex.exp ((a : ℂ) * (θ : ℂ) ^ j)) =
      ∑' j : ℕ, w ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hpow_arg : ((θ * y / (1 - θ) : ℝ) : ℂ) + (a : ℂ) * (θ : ℂ) ^ j =
        ((θ * (1 - θ ^ j) / (1 - θ) * y : ℝ) : ℂ) := by
      dsimp only [a]; push_cast; ring
    have hexp_eq : (Real.exp (θ * y / (1 - θ)) : ℂ) * Complex.exp ((a : ℂ) * (θ : ℂ) ^ j) =
        (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, hpow_arg, Complex.ofReal_exp]
    rw [mul_left_comm, hexp_eq]
  rw [hmul_lhs, hmul_rhs] at hexp_mul
  exact (eq_inv_mul_iff_mul_eq₀ hqExp_ne).mpr hexp_mul

/-- Lemma 3.5 (`singularities_pos_theta`): for $0 < \theta < 1$, $v_y$ is entire and agrees
with $e_\theta(-\xi z)^{-1} \sum_{j=0}^\infty \frac{(-\xi z)^j}{[j]_\theta!}
e^{\frac{\theta(1-\theta^j)}{1-\theta}y}$ on $\|-\xi z\| < (1 - \theta)^{-1}$. -/
theorem singularities_pos_theta {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ξ y : ℝ) :
    Differentiable ℂ (posSmallV θ ξ y) ∧
      ∀ z : ℂ, ‖-(ξ : ℂ) * z‖ < (1 - θ)⁻¹ →
        posSmallV θ ξ y z = (qExp θ (-(ξ : ℂ) * z))⁻¹ *
          ∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
            (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) :=
  ⟨differentiable_posSmallV hθ0 hθ1 ξ y, fun _ hz ↦ posSmallV_eq_qExp_inv_mul hθ0 hθ1 ξ y hz⟩

/-! ### 3. Candidate eigenfunction `hPosSmall` and Lemma 3.6 (`h_eigenfct_pos_theta`) -/

/-- Candidate right eigenfunction $h_{\theta, \xi}(y)$ for $0 < \theta < 1$ and $\xi \in [0, 1)$:
$e^{\frac{\theta}{\theta - 1} y}$ for $y > 0$, and
$e^{\frac{\theta y}{1 - \theta}} \sum_{m=0}^\infty \frac{(-\theta y / (1-\theta))^m}{m!}
(-\xi / (1-\xi); \theta)_m$ for $y \le 0$. -/
noncomputable def hPosSmall (θ ξ y : ℝ) : ℝ :=
  if 0 < y then Real.exp (θ / (θ - 1) * y)
  else Real.exp (θ * y / (1 - θ)) *
    ∑' m : ℕ, (-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) *
      TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m

lemma hPosSmall_def (θ ξ y : ℝ) :
    hPosSmall θ ξ y =
      if 0 < y then Real.exp (θ / (θ - 1) * y)
      else Real.exp (θ * y / (1 - θ)) *
        ∑' m : ℕ, (-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) *
          TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m := by
  unfold hPosSmall; rfl

lemma hPosSmall_of_pos (θ ξ : ℝ) {y : ℝ} (hy : 0 < y) :
    hPosSmall θ ξ y = Real.exp (θ / (θ - 1) * y) := by
  rw [hPosSmall_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

lemma hPosSmall_of_nonpos (θ ξ : ℝ) {y : ℝ} (hy : y ≤ 0) :
    hPosSmall θ ξ y = Real.exp (θ * y / (1 - θ)) *
      ∑' m : ℕ, (-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) *
        TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m := by
  rw [hPosSmall_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hy)]

@[simp]
lemma hPosSmall_zero (θ ξ : ℝ) : hPosSmall θ ξ 0 = 1 := by
  rw [hPosSmall_of_nonpos θ ξ le_rfl]
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul, neg_zero]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

lemma posSmallV_at_pole_of_nonpos {θ ξ y : ℝ} (hθ1 : θ ≠ 1) (hy : y ≤ 0) :
    posSmallV θ ξ y ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) : ℂ) = (hPosSmall θ ξ y : ℂ) := by
  rw [posSmallV_eq_ofReal, hPosSmall_of_nonpos θ ξ hy]
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ1.symm
  have harg : -(ξ * ((1 - ξ) * (1 - θ))⁻¹ * (1 - θ)) = -(ξ / (1 - ξ)) := by
    rw [mul_inv, ← mul_assoc ξ, mul_assoc (ξ * (1 - ξ)⁻¹), inv_mul_cancel₀ h1θ, mul_one,
      div_eq_mul_inv]
  rw [harg]

lemma hPosSmall_eq_posSmallV_re {θ ξ y : ℝ} (hθ1 : θ ≠ 1) (hy : y ≤ 0) :
    hPosSmall θ ξ y = (posSmallV θ ξ y ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) : ℂ)).re := by
  rw [posSmallV_at_pole_of_nonpos hθ1 hy, Complex.ofReal_re]

/-- Continuity of $h_{\theta, \xi}$ on $\mathbb{R}$ for $0 < \theta < 1$. -/
theorem continuous_hPosSmall {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ξ : ℝ) :
    Continuous (hPosSmall θ ξ) := by
  have hq : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hcont_pos : Continuous fun y : ℝ ↦ Real.exp (θ / (θ - 1) * y) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcont_neg : Continuous fun y : ℝ ↦
      Real.exp (θ * y / (1 - θ)) *
        ∑' m : ℕ, (-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) *
          TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m := by
    refine (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _)).mul ?_
    refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
    let R : ℝ := |y₀| + 1
    let C : ℝ := Real.exp (|-(ξ / (1 - ξ))| / (1 - θ))
    let M : ℝ := θ * R / (1 - θ)
    have hu : Summable fun m : ℕ ↦ M ^ m / (m.factorial : ℝ) * C :=
      (Real.summable_pow_div_factorial M).mul_right C
    have hcontOn : ContinuousOn (fun y : ℝ ↦
        ∑' m : ℕ, (-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) *
          TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m) (Set.Icc (-R) R) := by
      refine continuousOn_tsum (fun m ↦ ?_) hu fun m y hy ↦ ?_
      · exact (((((continuous_const.mul continuous_id).div_const _).neg.pow m).div_const _).mul
          continuous_const).continuousOn
      · have hqp : ‖TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m‖ ≤ C := by
          simpa only [Real.norm_eq_abs, Real.norm_of_nonneg hθ0.le] using
            QCalculus.norm_qPochhammer_le_exp (-(ξ / (1 - ξ))) hq m
        have harg : |-(θ * y / (1 - θ))| ≤ M := by
          rw [abs_neg, abs_div, abs_mul, abs_of_pos hθ0, abs_of_pos (sub_pos.mpr hθ1)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_le.mpr hy) hθ0.le) (sub_pos.mpr hθ1).le
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
          ← Real.norm_eq_abs (TauCeti.qPochhammer _ _ _)]
        exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) harg m)
          (Nat.cast_nonneg _)) hqp (norm_nonneg _) (div_nonneg (pow_nonneg
            (div_nonneg (mul_nonneg hθ0.le (by positivity)) (sub_pos.mpr hθ1).le) m)
            (Nat.cast_nonneg _))
    exact (hcontOn.mono Ioo_subset_Icc_self).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [neg_abs_le y₀], by linarith [le_abs_self y₀]⟩)
  have hglue : hPosSmall θ ξ = fun y ↦
      if y ≤ 0 then
        Real.exp (θ * y / (1 - θ)) *
          ∑' m : ℕ, (-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) *
            TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m
      else Real.exp (θ / (θ - 1) * y) := by
    ext y
    rcases le_or_gt y 0 with hy | hy
    · rw [hPosSmall_of_nonpos θ ξ hy, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    · rw [hPosSmall_of_pos θ ξ hy, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hy)]
  rw [hglue]
  refine continuous_if_le continuous_id continuous_const hcont_neg.continuousOn
    hcont_pos.continuousOn fun y hy0 ↦ ?_
  have hy : y = 0 := hy0
  subst hy
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul, neg_zero]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

private lemma hPosSmall_nonneg_and_le {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (y : ℝ) :
    0 ≤ hPosSmall θ ξ y ∧ hPosSmall θ ξ y ≤ Real.exp ((ξ / (1 - ξ)) / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have ha_neg : -(ξ / (1 - ξ)) ≤ 0 := neg_nonpos.mpr (div_nonneg hξ0 h1ξ.le)
  let C : ℝ := Real.exp ((ξ / (1 - ξ)) / (1 - θ))
  have hC1 : 1 ≤ C := Real.one_le_exp (div_nonneg (div_nonneg hξ0 h1ξ.le) h1θ.le)
  rcases le_or_gt y 0 with hy | hy
  · rw [hPosSmall_of_nonpos θ ξ hy]
    let a : ℝ := -(θ * y / (1 - θ))
    have ha0 : 0 ≤ a := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hθ0.le hy) h1θ.le)
    have hq : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
    have hQ_pos : ∀ m : ℕ, 0 < TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m := fun m ↦
      TauCeti.qPochhammer_pos (ha_neg.trans_lt zero_lt_one) hθ0.le hθ1.le m
    have hQ_le : ∀ m : ℕ, TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m ≤ C := fun m ↦ by
      have h1 := QCalculus.norm_qPochhammer_le_exp (-(ξ / (1 - ξ))) hq m
      rwa [Real.norm_of_nonneg (hQ_pos m).le, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hξ0 h1ξ.le), Real.norm_of_nonneg hθ0.le] at h1
    have hsum_maj : Summable fun m : ℕ ↦ a ^ m / (m.factorial : ℝ) * C :=
      (Real.summable_pow_div_factorial a).mul_right C
    have hsum_term : Summable fun m : ℕ ↦
        a ^ m / (m.factorial : ℝ) * TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m :=
      hsum_maj.of_nonneg_of_le
        (fun m ↦ mul_nonneg (div_nonneg (pow_nonneg ha0 m) (Nat.cast_nonneg _)) (hQ_pos m).le)
        (fun m ↦ mul_le_mul_of_nonneg_left (hQ_le m)
          (div_nonneg (pow_nonneg ha0 m) (Nat.cast_nonneg _)))
    have hnn : 0 ≤ Real.exp (θ * y / (1 - θ)) *
        ∑' m : ℕ, a ^ m / (m.factorial : ℝ) * TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m :=
      mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun m ↦
        mul_nonneg (div_nonneg (pow_nonneg ha0 m) (Nat.cast_nonneg _)) (hQ_pos m).le)
    have hle_sum : (∑' m : ℕ, a ^ m / (m.factorial : ℝ) *
        TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m) ≤ Real.exp a * C := by
      have hts := hsum_term.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left (hQ_le m)
        (div_nonneg (pow_nonneg ha0 m) (Nat.cast_nonneg _))) hsum_maj
      have hexp : (∑' m : ℕ, a ^ m / (m.factorial : ℝ)) = Real.exp a := by
        rw [Real.exp_eq_exp_ℝ]
        exact (NormedSpace.expSeries_div_hasSum_exp a).tsum_eq
      rw [tsum_mul_right, hexp] at hts
      exact hts
    refine ⟨hnn, ?_⟩
    calc Real.exp (θ * y / (1 - θ)) *
          ∑' m : ℕ, a ^ m / (m.factorial : ℝ) * TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m
        ≤ Real.exp (θ * y / (1 - θ)) * (Real.exp a * C) :=
          mul_le_mul_of_nonneg_left hle_sum (Real.exp_pos _).le
      _ = C := by
          rw [← mul_assoc, ← Real.exp_add]
          dsimp only [a]
          rw [add_neg_cancel, Real.exp_zero, one_mul]
  · rw [hPosSmall_of_pos θ ξ hy]
    have hneg : θ / (θ - 1) * y ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hθ0.le (sub_neg.mpr hθ1).le)
        hy.le
    exact ⟨(Real.exp_pos _).le, (Real.exp_le_one_iff.mpr hneg).trans hC1⟩

private lemma integrable_hPosSmall_mul_laplace {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Integrable (fun y ↦ hPosSmall θ ξ y * laplaceDensity ξ y) volume := by
  let C : ℝ := Real.exp ((ξ / (1 - ξ)) / (1 - θ))
  refine ((integrable_laplaceDensity ξ).const_mul C).mono'
    (((continuous_hPosSmall hθ0 hθ1 ξ).measurable.mul
      (measurable_laplaceDensity ξ)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  have hbd := hPosSmall_nonneg_and_le hθ0 hθ1 hξ0 hξ1 y
  rw [Real.norm_of_nonneg (mul_nonneg hbd.1 (laplaceDensity_nonneg hξ0 hξ1.le y))]
  exact mul_le_mul_of_nonneg_right hbd.2 (laplaceDensity_nonneg hξ0 hξ1.le y)

private lemma integral_hPosSmall_Ioi_of_nonneg {θ ξ : ℝ} (hθ1 : θ < 1)
    (hξ1 : ξ < 1) {a : ℝ} (ha : 0 ≤ a) :
    ∫ y in Ioi a, hPosSmall θ ξ y * laplaceDensity ξ y =
      ((1 - ξ) * (1 - θ)) * Real.exp ((θ - 1)⁻¹ * a) := by
  have hθ1_ne : θ - 1 ≠ 0 := (sub_neg.mpr hθ1).ne
  have h_eq : EqOn (fun y ↦ hPosSmall θ ξ y * laplaceDensity ξ y)
      (fun y ↦ (1 - ξ) * Real.exp ((θ - 1)⁻¹ * y)) (Ioi a) := fun y hy ↦ by
    have hy0 : 0 < y := lt_of_le_of_lt ha hy
    dsimp only
    rw [hPosSmall_of_pos θ ξ hy0, laplaceDensity_of_pos ξ hy0, mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp [hθ1_ne]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
    integral_exp_mul_Ioi (inv_lt_zero.mpr (sub_neg.mpr hθ1))]
  field_simp [hθ1_ne]; ring

private lemma hasDerivAt_antideriv_exp_pow {θ : ℝ} (hθ : θ ≠ 1) (m : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - θ) * θ ^ m * (m.factorial : ℝ) *
        Real.exp (t / (1 - θ)) *
          ∑ k ∈ Finset.range (m + 1), (-t / (1 - θ)) ^ k / (k.factorial : ℝ))
      (Real.exp (y / (1 - θ)) * (-(θ * y / (1 - θ))) ^ m) y := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.symm
  let u : ℝ → ℝ := fun t ↦ -t / (1 - θ)
  have hu : ∀ t : ℝ, HasDerivAt u (-(1 - θ)⁻¹) t := fun t ↦
    ((hasDerivAt_id' t).neg.div_const (1 - θ)).congr_deriv (by ring)
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (m + 1), u t ^ k / (k.factorial : ℝ)
  have hS_term : ∀ k ∈ Finset.range (m + 1),
      HasDerivAt (fun t ↦ u t ^ k / (k.factorial : ℝ))
        (if k = 0 then 0 else -(1 - θ)⁻¹ * (u y ^ (k - 1) / ((k - 1).factorial : ℝ))) y := by
    intro k _
    rcases k with _ | j
    · simpa using hasDerivAt_const y (1 : ℝ)
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hd := (((hu y).pow (j + 1)).div_const (((j + 1).factorial : ℝ)))
      refine hd.congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hj1, hjf, h1θ]
  have hS : HasDerivAt S (-(1 - θ)⁻¹ *
      ∑ j ∈ Finset.range m, u y ^ j / (j.factorial : ℝ)) y := by
    have hsum := HasDerivAt.fun_sum hS_term
    refine hsum.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, add_zero, ← Finset.mul_sum]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t / (1 - θ)))
      ((1 - θ)⁻¹ * Real.exp (y / (1 - θ))) y := by
    refine ((Real.hasDerivAt_exp (y / (1 - θ))).comp y
      ((hasDerivAt_id' y).div_const (1 - θ))).congr_deriv ?_
    ring
  have hprod : HasDerivAt (fun t : ℝ ↦ Real.exp (t / (1 - θ)) * S t)
      ((1 - θ)⁻¹ * Real.exp (y / (1 - θ)) * (u y ^ m / (m.factorial : ℝ))) y := by
    refine (hexp.mul hS).congr_deriv ?_
    rw [show S y = (∑ j ∈ Finset.range m, u y ^ j / (j.factorial : ℝ)) +
        u y ^ m / (m.factorial : ℝ) from Finset.sum_range_succ _ m]
    ring
  have hfull : HasDerivAt (fun t : ℝ ↦ ((1 - θ) * θ ^ m * (m.factorial : ℝ)) *
        (Real.exp (t / (1 - θ)) * S t))
      (Real.exp (y / (1 - θ)) * (-(θ * y / (1 - θ))) ^ m) y := by
    refine (hprod.const_mul ((1 - θ) * θ ^ m * (m.factorial : ℝ))).congr_deriv ?_
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    dsimp only [u]
    rw [show -(θ * y / (1 - θ)) = θ * (-y / (1 - θ)) by ring, mul_pow]
    field_simp [h1θ, hmf]
  rw [show (fun t : ℝ ↦ (1 - θ) * θ ^ m * (m.factorial : ℝ) * Real.exp (t / (1 - θ)) * S t) =
      fun t ↦ ((1 - θ) * θ ^ m * (m.factorial : ℝ)) * (Real.exp (t / (1 - θ)) * S t) from
    funext fun _ ↦ mul_assoc _ _ _]
  exact hfull

private lemma intervalIntegral_exp_mul_pow_sub {θ : ℝ} (hθ : θ ≠ 1) (m : ℕ) (x : ℝ) :
    ∫ y in θ * x..0, Real.exp (y / (1 - θ)) * (-(θ * y / (1 - θ))) ^ m =
      (1 - θ) * θ ^ m * (m.factorial : ℝ) *
        (1 - Real.exp (θ * x / (1 - θ)) *
          ∑ k ∈ Finset.range (m + 1), (-(θ * x / (1 - θ))) ^ k / (k.factorial : ℝ)) := by
  let H : ℝ → ℝ := fun t ↦ (1 - θ) * θ ^ m * (m.factorial : ℝ) *
    Real.exp (t / (1 - θ)) *
      ∑ k ∈ Finset.range (m + 1), (-t / (1 - θ)) ^ k / (k.factorial : ℝ)
  have hint : IntervalIntegrable (fun y ↦ Real.exp (y / (1 - θ)) * (-(θ * y / (1 - θ))) ^ m)
      volume (θ * x) 0 :=
    ((Real.continuous_exp.comp (continuous_id.div_const _)).mul
      ((((continuous_const.mul continuous_id).div_const _).neg).pow m)).intervalIntegrable _ _
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_antideriv_exp_pow hθ m y) hint
  have hH0 : H 0 = (1 - θ) * θ ^ m * (m.factorial : ℝ) := by
    dsimp only [H]
    simp only [zero_div, Real.exp_zero, mul_one, neg_zero]
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Finset.sum_eq_zero (fun k _ ↦ by simp), zero_add, mul_one]
  have hHx : H (θ * x) = (1 - θ) * θ ^ m * (m.factorial : ℝ) *
      Real.exp (θ * x / (1 - θ)) *
        ∑ k ∈ Finset.range (m + 1), (-(θ * x / (1 - θ))) ^ k / (k.factorial : ℝ) := by
    dsimp only [H]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by rw [neg_div]
  change ∫ y in θ * x..0, Real.exp (y / (1 - θ)) * (-(θ * y / (1 - θ))) ^ m = _
  change _ = H 0 - H (θ * x) at heq
  rw [heq, hH0, hHx]
  ring

private lemma sum_by_parts_tail (Q t : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), (Q m - Q (m + 1)) * ∑ k ∈ Finset.range (m + 1), t k) =
      (∑ m ∈ Finset.range (N + 1), Q m * t m) -
        Q (N + 1) * ∑ k ∈ Finset.range (N + 1), t k := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    rw [ih]; ring

private lemma sum_telescope_sub (Q : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (Q m - Q (m + 1)) = Q 0 - Q (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Lemma 3.6 (`h_eigenfct_pos_theta`), eigenvalue equation: for $0 < \theta < 1$ and
$\xi \in [0, 1)$, $h_{\theta, \xi}$ satisfies the right eigenfunction equation
$\lambda h(x) = \int_{y > \theta x} h(y) \phi_\xi(y)\, \mathrm{d}y$ with
$\lambda = (1 - \xi)(1 - \theta)$. -/
theorem isRightEigenfunction_hPosSmall {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    IsRightEigenfunction θ ξ ((1 - ξ) * (1 - θ)) (hPosSmall θ ξ) := by
  rw [isRightEigenfunction_def]
  let lam : ℝ := (1 - ξ) * (1 - θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hlam : 0 < lam := mul_pos h1ξ h1θ
  have hθ_ne : θ ≠ 1 := hθ1.ne
  intro x
  rcases lt_or_ge 0 x with hx | hx
  · rw [hPosSmall_of_pos θ ξ hx,
      integral_hPosSmall_Ioi_of_nonneg hθ1 hξ1 (mul_nonneg hθ0.le hx.le)]
    congr 2
    have hθ1_ne : θ - 1 ≠ 0 := (sub_neg.mpr hθ1).ne
    field_simp [hθ1_ne]
  · have hθx : θ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0.le hx
    have hsplit : Ioi (θ * x) =ᵐ[volume] (Ioo (θ * x) 0 ∪ Ioi 0) := by
      have hdiff : Ioi (θ * x) \ {0} = Ioo (θ * x) 0 ∪ Ioi 0 := by
        ext y; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
        refine ⟨fun ⟨hay, hy0⟩ ↦ (lt_or_gt_of_ne hy0).imp (fun h ↦ ⟨hay, h⟩) id, ?_⟩
        rintro (⟨hay, hy0⟩ | hy0)
        · exact ⟨hay, hy0.ne⟩
        · exact ⟨hθx.trans_lt hy0, hy0.ne'⟩
      exact hdiff ▸ (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right
        (measure_singleton 0))).symm
    let C : ℝ := Real.exp ((ξ / (1 - ξ)) / (1 - θ))
    have hint_glob := integrable_hPosSmall_mul_laplace hθ0 hθ1 hξ0 hξ1
    have hdisj : Disjoint (Ioo (θ * x) 0) (Ioi 0) :=
      disjoint_left.mpr fun y (h1 : θ * x < y ∧ y < 0) (h2 : 0 < y) ↦ not_lt_of_gt h2 h1.2
    rw [setIntegral_congr_set hsplit,
      setIntegral_union hdisj measurableSet_Ioi hint_glob.integrableOn hint_glob.integrableOn,
      integral_hPosSmall_Ioi_of_nonneg hθ1 hξ1 le_rfl, mul_zero, Real.exp_zero, mul_one]
    let Q : ℕ → ℝ := fun m ↦ TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m
    let F : ℕ → ℝ → ℝ := fun m y ↦
      (ξ * Q m / (m.factorial : ℝ)) * (Real.exp (y / (1 - θ)) * (-(θ * y / (1 - θ))) ^ m)
    have hQ_pos : ∀ m : ℕ, 0 < Q m := fun m ↦
      TauCeti.qPochhammer_pos ((neg_nonpos.mpr (div_nonneg hξ0 h1ξ.le)).trans_lt zero_lt_one)
        hθ0.le hθ1.le m
    have hq : ‖θ‖ < 1 := by rw [Real.norm_of_nonneg hθ0.le]; exact hθ1
    have hQ_le : ∀ m : ℕ, Q m ≤ C := fun m ↦ by
      have h1 := QCalculus.norm_qPochhammer_le_exp (-(ξ / (1 - ξ))) hq m
      rwa [Real.norm_of_nonneg (hQ_pos m).le, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg hξ0 h1ξ.le), Real.norm_of_nonneg hθ0.le] at h1
    have h_eq_Ioo : EqOn (fun y ↦ hPosSmall θ ξ y * laplaceDensity ξ y)
        (fun y ↦ ∑' m : ℕ, F m y) (Ioo (θ * x) 0) := fun y hy ↦ by
      dsimp only
      rw [hPosSmall_of_nonpos θ ξ hy.2.le, laplaceDensity_of_neg ξ hy.2]
      have hexp_eq : Real.exp (θ * y / (1 - θ)) * Real.exp y = Real.exp (y / (1 - θ)) := by
        rw [← Real.exp_add]; congr 1; field_simp [h1θ.ne']; ring
      rw [← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun m ↦ ?_
      dsimp only [F, Q]
      calc Real.exp (θ * y / (1 - θ)) *
            ((-(θ * y / (1 - θ))) ^ m / (m.factorial : ℝ) *
              TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m) * (ξ * Real.exp y)
          = (ξ * TauCeti.qPochhammer (-(ξ / (1 - ξ))) θ m / (m.factorial : ℝ)) *
              ((Real.exp (θ * y / (1 - θ)) * Real.exp y) * (-(θ * y / (1 - θ))) ^ m) := by ring
        _ = _ := by rw [hexp_eq]
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq_Ioo]
    have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Ioo (θ * x) 0)) := fun m ↦ by
      have hc : Continuous (F m) := continuous_const.mul
        ((Real.continuous_exp.comp (continuous_id.div_const _)).mul
          ((((continuous_const.mul continuous_id).div_const _).neg).pow m))
      exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    let M : ℝ := -(θ * (θ * x) / (1 - θ))
    have hF_sum : Summable fun m : ℕ ↦ ∫ y in Ioo (θ * x) 0, ‖F m y‖ := by
      let L : ℝ := volume.real (Ioo (θ * x) 0)
      have hL_fin : volume (Ioo (θ * x) 0) ≠ ⊤ := measure_Ioo_lt_top.ne
      have h_maj : Summable fun m : ℕ ↦ ξ * C * M ^ m / (m.factorial : ℝ) * L :=
        (((Real.summable_pow_div_factorial M).mul_left (ξ * C)).mul_right L).congr fun m ↦ by
          ring
      refine h_maj.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hle_const : ∀ y ∈ Ioo (θ * x) 0, ‖F m y‖ ≤ ξ * C * M ^ m / (m.factorial : ℝ) :=
        fun y hy ↦ by
          have hy_nn : 0 ≤ -(θ * y / (1 - θ)) := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hθ0.le hy.2.le) h1θ.le)
          have harg_le : -(θ * y / (1 - θ)) ≤ M := by
            dsimp only [M]
            have h1 : θ * (θ * x) ≤ θ * y := mul_le_mul_of_nonneg_left hy.1.le hθ0.le
            have h2 := div_le_div_of_nonneg_right h1 h1θ.le
            linarith
          have hexp_le : Real.exp (y / (1 - θ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hy.2.le h1θ.le)
          have hF_nn : 0 ≤ F m y := mul_nonneg
            (div_nonneg (mul_nonneg hξ0 (hQ_pos m).le) (Nat.cast_nonneg _))
            (mul_nonneg (Real.exp_pos _).le (pow_nonneg hy_nn m))
          rw [Real.norm_of_nonneg hF_nn]
          dsimp only [F]
          calc (ξ * Q m / (m.factorial : ℝ)) * (Real.exp (y / (1 - θ)) * (-(θ * y / (1 - θ))) ^ m)
              ≤ (ξ * C / (m.factorial : ℝ)) * (1 * M ^ m) := by
                refine mul_le_mul (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hQ_le m) hξ0) (Nat.cast_nonneg _)) ?_
                  (mul_nonneg (Real.exp_pos _).le (pow_nonneg hy_nn m))
                  (div_nonneg (mul_nonneg hξ0 (Real.exp_pos _).le) (Nat.cast_nonneg _))
                exact mul_le_mul hexp_le (pow_le_pow_left₀ hy_nn harg_le m)
                  (pow_nonneg hy_nn m) zero_le_one
            _ = ξ * C * M ^ m / (m.factorial : ℝ) := by ring
      have hmono := setIntegral_mono_on (hF_int m).norm (integrableOn_const hL_fin)
        measurableSet_Ioo hle_const
      rw [setIntegral_const, smul_eq_mul] at hmono
      exact hmono.trans_eq (mul_comm L _)
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    let A : ℝ := -(θ * x / (1 - θ))
    let t : ℕ → ℝ := fun k ↦ A ^ k / (k.factorial : ℝ)
    have hterm_eval : ∀ m : ℕ, ∫ y in Ioo (θ * x) 0, F m y =
        lam * (Q m - Q (m + 1)) * (Real.exp (-A) * ∑ k ∈ Finset.range (m + 1), t k - 1) := by
      intro m
      have heval : (∫ y in Ioo (θ * x) 0, F m y) =
          (ξ * Q m / (m.factorial : ℝ)) *
            ∫ y in θ * x..0, Real.exp (y / (1 - θ)) * (-(θ * y / (1 - θ))) ^ m := by
        dsimp only [F]
        rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hθx]
      rw [heval, intervalIntegral_exp_mul_pow_sub hθ_ne m x]
      have hQ_diff : lam * (Q m - Q (m + 1)) = -(1 - θ) * ξ * θ ^ m * Q m := by
        dsimp only [Q, lam]; rw [TauCeti.qPochhammer_succ]; field_simp [h1ξ.ne']; ring
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hAe : Real.exp (θ * x / (1 - θ)) = Real.exp (-A) := by dsimp only [A]; rw [neg_neg]
      rw [hQ_diff, hAe]
      dsimp only [t, A]
      field_simp [hmf]
      ring
    have hsum_eval : Summable fun m : ℕ ↦
        lam * (Q m - Q (m + 1)) * (Real.exp (-A) * ∑ k ∈ Finset.range (m + 1), t k - 1) := by
      refine hF_sum.of_norm_bounded fun m ↦ ?_
      rw [← hterm_eval m]
      exact norm_integral_le_integral_norm _
    have hlim_lhs : Tendsto (fun N : ℕ ↦
        (∑ m ∈ Finset.range (N + 1), ∫ y in Ioo (θ * x) 0, F m y) + lam)
        atTop (𝓝 ((∑' m : ℕ, ∫ y in Ioo (θ * x) 0, F m y) + lam)) :=
      ((hsum_eval.congr (fun m ↦ (hterm_eval m).symm)).hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)).add_const lam
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        (∑ m ∈ Finset.range (N + 1), ∫ y in Ioo (θ * x) 0, F m y) + lam)
        atTop (𝓝 (lam * hPosSmall θ ξ x)) := by
      have hrew : (fun N : ℕ ↦
          (∑ m ∈ Finset.range (N + 1), ∫ y in Ioo (θ * x) 0, F m y) + lam) = fun N ↦
          lam * Real.exp (-A) * ∑ m ∈ Finset.range (N + 1), Q m * t m +
            lam * Q (N + 1) * (1 - Real.exp (-A) * ∑ k ∈ Finset.range (N + 1), t k) := by
        ext N
        simp_rw [hterm_eval]
        have hs1 : (∑ m ∈ Finset.range (N + 1),
            lam * (Q m - Q (m + 1)) * (Real.exp (-A) * ∑ k ∈ Finset.range (m + 1), t k - 1)) =
            lam * Real.exp (-A) *
              (∑ m ∈ Finset.range (N + 1), (Q m - Q (m + 1)) * ∑ k ∈ Finset.range (m + 1), t k) -
            lam * ∑ m ∈ Finset.range (N + 1), (Q m - Q (m + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hs1, sum_by_parts_tail, sum_telescope_sub]
        have hQ0 : Q 0 = 1 := by simp [Q]
        rw [hQ0]
        ring
      rw [hrew]
      have hmain_sum : Summable fun m : ℕ ↦ Q m * t m := by
        have hA0 : 0 ≤ A := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hθx h1θ.le)
        refine ((Real.summable_pow_div_factorial |A|).mul_right C).of_nonneg_of_le
          (fun m ↦ mul_nonneg (hQ_pos m).le (div_nonneg (pow_nonneg hA0 m) (Nat.cast_nonneg _)))
          fun m ↦ ?_
        dsimp only [t]
        rw [abs_of_nonneg hA0]
        exact (mul_le_mul_of_nonneg_right (hQ_le m)
          (div_nonneg (pow_nonneg hA0 m) (Nat.cast_nonneg _))).trans_eq (by ring)
      have hpart1 : Tendsto (fun N : ℕ ↦
          lam * Real.exp (-A) * ∑ m ∈ Finset.range (N + 1), Q m * t m)
          atTop (𝓝 (lam * hPosSmall θ ξ x)) := by
        have h_eq : lam * Real.exp (-A) * ∑' m : ℕ, Q m * t m = lam * hPosSmall θ ξ x := by
          rw [hPosSmall_of_nonpos θ ξ hx]
          dsimp only [A, Q, t]
          rw [neg_neg, mul_assoc lam]
          congr 2
          exact tsum_congr fun m ↦ by ring
        rw [← h_eq]
        exact (hmain_sum.hasSum.tendsto_sum_nat.comp
          (tendsto_add_atTop_nat 1)).const_mul (lam * Real.exp (-A))
      have hpart2 : Tendsto (fun N : ℕ ↦
          lam * Q (N + 1) * (1 - Real.exp (-A) * ∑ k ∈ Finset.range (N + 1), t k))
          atTop (𝓝 0) := by
        have htend_exp : Tendsto (fun N : ℕ ↦ 1 - Real.exp (-A) * ∑ k ∈ Finset.range (N + 1), t k)
            atTop (𝓝 0) := by
          have hs := ((Real.exp_eq_exp_ℝ ▸
            NormedSpace.expSeries_div_hasSum_exp A).tendsto_sum_nat).comp
            (tendsto_add_atTop_nat 1)
          simpa only [Function.comp_def, t, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            sub_self] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub (hs.const_mul (Real.exp (-A)))
        refine squeeze_zero_norm' (a := fun N ↦ lam * C *
            ‖1 - Real.exp (-A) * ∑ k ∈ Finset.range (N + 1), t k‖) ?_ ?_
        · refine Eventually.of_forall fun N ↦ ?_
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hlam.le,
            Real.norm_of_nonneg (hQ_pos (N + 1)).le]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hQ_le (N + 1)) hlam.le) (norm_nonneg _)
        · simpa only [mul_zero, norm_zero] using htend_exp.norm.const_mul (lam * C)
      simpa only [add_zero] using hpart1.add hpart2
    exact (tendsto_nhds_unique hlim_lhs hlim_rhs).symm

/-- Lemma 3.6 (`h_eigenfct_pos_theta`), strict positivity: for $0 < \theta < 1$,
$\xi \in [0, 1)$, and every $x \in \mathbb{R}$, $0 < h_{\theta, \xi}(x)$. -/
theorem hPosSmall_pos {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (x : ℝ) : 0 < hPosSmall θ ξ x := by
  have hlam : 0 < (1 - ξ) * (1 - θ) := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have hint_glob := integrable_hPosSmall_mul_laplace hθ0 hθ1 hξ0 hξ1
  let a : ℝ := max 0 (θ * x)
  have hint_pos : 0 < ∫ y in Ioi a, hPosSmall θ ξ y * laplaceDensity ξ y := by
    rw [integral_hPosSmall_Ioi_of_nonneg hθ1 hξ1 (le_max_left 0 (θ * x))]
    exact mul_pos hlam (Real.exp_pos _)
  have hmono := setIntegral_mono_set hint_glob.integrableOn
    (ae_of_all _ fun y ↦ mul_nonneg (hPosSmall_nonneg_and_le hθ0 hθ1 hξ0 hξ1 y).1
      (laplaceDensity_nonneg hξ0 hξ1.le y))
    (Eventually.of_forall fun _ hy ↦ Ioi_subset_Ioi (le_max_right 0 (θ * x)) hy)
  have hlam_h : 0 < ((1 - ξ) * (1 - θ)) * hPosSmall θ ξ x := by
    rw [(isRightEigenfunction_def _ _ _ _).mp
      (isRightEigenfunction_hPosSmall hθ0 hθ1 hξ0 hξ1) x]
    exact hint_pos.trans_le hmono
  exact pos_of_mul_pos_right hlam_h hlam.le

/-! ### 4. `posSmallF` and Lemma 3.7 (`gf_pos_theta_le1`) -/

/-- Holomorphic numerator $f(z) = (\lambda^{-1} - z) \ell(z) v_y(z) =
\lambda^{-1} ((1 - \xi) z (1 - \theta) \theta; \theta)_\infty^{-1} v_y(z)$ for Lemma 3.7 and
Lemma 3.8. -/
noncomputable def posSmallF (θ ξ y : ℝ) (z : ℂ) : ℂ :=
  (((1 - ξ) * (1 - θ)) : ℂ)⁻¹ *
    (TauCeti.qPochhammerInf ((1 - (ξ : ℂ)) * z * (1 - (θ : ℂ)) * (θ : ℂ)) (θ : ℂ))⁻¹ *
    posSmallV θ ξ y z

lemma posSmallF_def (θ ξ y : ℝ) (z : ℂ) :
    posSmallF θ ξ y z =
      (((1 - ξ) * (1 - θ)) : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf ((1 - (ξ : ℂ)) * z * (1 - (θ : ℂ)) * (θ : ℂ)) (θ : ℂ))⁻¹ *
        posSmallV θ ξ y z := by
  unfold posSmallF; rfl

private lemma analyticOnNhd_qPochhammerInf_pole_factor {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ1 : ξ < 1) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦
      (TauCeti.qPochhammerInf ((1 - (ξ : ℂ)) * z * (1 - (θ : ℂ)) * (θ : ℂ)) (θ : ℂ))⁻¹)
      (Metric.ball 0 ((1 - ξ) * (1 - θ) * θ)⁻¹) := fun w hw ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hq : ‖(θ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hden_pos : 0 < (1 - ξ) * (1 - θ) * θ := mul_pos (mul_pos (sub_pos.mpr hξ1)
    (sub_pos.mpr hθ1)) hθ0
  have harg_lt : ‖(1 - (ξ : ℂ)) * w * (1 - (θ : ℂ)) * (θ : ℂ)‖ < 1 := by
    rw [norm_mul, norm_mul, norm_mul,
      show 1 - (ξ : ℂ) = ((1 - ξ : ℝ) : ℂ) by push_cast; rfl,
      show 1 - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hξ1).le, Real.norm_of_nonneg (sub_pos.mpr hθ1).le,
      Real.norm_of_nonneg hθ0.le]
    calc (1 - ξ) * ‖w‖ * (1 - θ) * θ
        = ‖w‖ * ((1 - ξ) * (1 - θ) * θ) := by ring
      _ < ((1 - ξ) * (1 - θ) * θ)⁻¹ * ((1 - ξ) * (1 - θ) * θ) :=
          mul_lt_mul_of_pos_right hw hden_pos
      _ = 1 := inv_mul_cancel₀ hden_pos.ne'
  have hne : TauCeti.qPochhammerInf ((1 - (ξ : ℂ)) * w * (1 - (θ : ℂ)) * (θ : ℂ)) (θ : ℂ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq harg_lt
  have hlin : Differentiable ℂ fun z : ℂ ↦ (1 - (ξ : ℂ)) * z * (1 - (θ : ℂ)) * (θ : ℂ) :=
    (((differentiable_const _).mul differentiable_id).mul_const _).mul_const _
  exact ((TauCeti.differentiable_qPochhammerInf_left hq).comp hlin |>.analyticAt w).inv hne

/-- Analyticity of `posSmallF` on the strictly larger disk
$|z| < ((1 - \xi)(1 - \theta)\theta)^{-1}$. -/
theorem analyticOnNhd_posSmallF {θ ξ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ1 : ξ < 1) :
    AnalyticOnNhd ℂ (posSmallF θ ξ y) (Metric.ball 0 ((1 - ξ) * (1 - θ) * θ)⁻¹) := by
  intro w hw
  have heq : posSmallF θ ξ y = fun z ↦
      (((1 - ξ) * (1 - θ)) : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf ((1 - (ξ : ℂ)) * z * (1 - (θ : ℂ)) * (θ : ℂ)) (θ : ℂ))⁻¹ *
        posSmallV θ ξ y z := funext (posSmallF_def θ ξ y)
  rw [heq]
  exact ((analyticAt_const.mul
    (analyticOnNhd_qPochhammerInf_pole_factor hθ0 hθ1 hξ1 w hw)).mul
    ((differentiable_posSmallV hθ0 hθ1 ξ y).analyticAt w))

/-- Value of `posSmallF` at the dominant pole $z_0 = ((1 - \xi)(1 - \theta))^{-1}$ for
$y \le 0$. -/
theorem posSmallF_at_pole {θ ξ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ1 : ξ < 1) (hy : y ≤ 0) :
    posSmallF θ ξ y ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) : ℂ) =
      (((((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ * hPosSmall θ ξ y : ℝ) : ℂ) := by
  have h1ξ_ne : (1 - (ξ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hξ1.ne')
  have h1θ_ne : (1 - (θ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hθ1.ne')
  have harg : (1 - (ξ : ℂ)) * ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) : ℂ) * (1 - (θ : ℂ)) * (θ : ℂ) =
      (θ : ℂ) := by
    push_cast; field_simp [h1ξ_ne, h1θ_ne]
  rw [posSmallF_def, harg, qPochhammerInf_ofReal_self hθ0 hθ1,
    posSmallV_at_pole_of_nonpos hθ1.ne hy]
  have hlam_ne : ((1 - ξ) * (1 - θ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)).ne'
  have hinf_ne : ((TauCeti.qPochhammerInf θ θ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (qPochhammerInf_self_pos hθ0 hθ1).ne'
  push_cast
  field_simp [hlam_ne, hinf_ne]

private lemma hasFPowerSeriesAt_of_summable_ball {a : ℕ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsumm : ∀ z : ℂ, ‖z‖ < r₀ → Summable fun n : ℕ ↦ ‖a n‖ * ‖z‖ ^ n) :
    HasFPowerSeriesAt (fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
  let r : NNReal := ⟨r₀ / 2, by positivity⟩
  have hr_pos : (0 : NNReal) < r := by change (0 : ℝ) < r₀ / 2; linarith
  have hr_lt : (r : ℝ) < r₀ := by change r₀ / 2 < r₀; linarith
  have hs_r : Summable fun n : ℕ ↦ ‖a n‖ * (r : ℝ) ^ n := by
    simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hsumm (r : ℂ) (by
      simpa [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg] using hr_lt)
  have hle_rad : (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ (∑' k : ℕ, ‖a k‖ * (r : ℝ) ^ k) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hs_r.le_tsum n fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg k)
  refine HasFPowerSeriesOnBall.hasFPowerSeriesAt
    ⟨hle_rad, ENNReal.coe_pos.mpr hr_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
  have hy' : ‖y‖ < (r : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hy)
  have hy_summ : Summable fun n : ℕ ↦ a n * y ^ n :=
    Summable.of_norm_bounded (hsumm y (lt_trans hy' hr_lt)) fun n ↦ by rw [norm_mul, norm_pow]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
    hy_summ.hasSum

private lemma analytic_powerSeries_extension {a : ℕ → ℂ} {f : ℂ → ℂ} {r r₀ : ℝ}
    (_hr : 0 < r) (hr₀ : 0 < r₀)
    (hsumm : ∀ z : ℂ, ‖z‖ < r₀ → Summable fun n : ℕ ↦ ‖a n‖ * ‖z‖ ^ n)
    (heq_small : ∀ z : ℂ, ‖z‖ < r₀ → (∑' n : ℕ, a n * z ^ n) = f z)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) ∧ Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  let ρ₁ : ℝ := (‖z‖ + r) / 2
  let ρ₂ : ℝ := (ρ₁ + r) / 2
  have hρ₁_gt : ‖z‖ < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₂_gt : ρ₁ < ρ₂ := by dsimp [ρ₁, ρ₂]; linarith
  have hρ₂_lt : ρ₂ < r := by dsimp [ρ₁, ρ₂]; linarith
  have hρ₁_pos : 0 < ρ₁ := lt_of_le_of_lt (norm_nonneg z) hρ₁_gt
  let ρ₂_nn : NNReal := ⟨ρ₂, (lt_trans hρ₁_pos hρ₂_gt).le⟩
  have hps_f :=
    (hf.differentiableOn.mono (Metric.closedBall_subset_ball hρ₂_lt)).hasFPowerSeriesOnBall
      (show (0 : NNReal) < ρ₂_nn from NNReal.coe_lt_coe.mp (lt_trans hρ₁_pos hρ₂_gt))
  have hev : (fun w : ℂ ↦ ∑' n : ℕ, a n * w ^ n) =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with w hw
    exact heq_small w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  rw [hps_f.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_of_summable_ball hr₀ hsumm) hev.symm] at hps_f
  have hz_eb : z ∈ Metric.eball (0 : ℂ) (ρ₂_nn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < ρ₂_nn by
      rw [← NNReal.coe_lt_coe, coe_nnNorm]; exact lt_trans hρ₁_gt hρ₂_gt)
  have hρ₁_eb : (ρ₁ : ℂ) ∈ Metric.eball (0 : ℂ) (ρ₂_nn : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp (show ‖(ρ₁ : ℂ)‖ < ρ₂ by
      simpa [Complex.norm_real, Real.norm_of_nonneg hρ₁_pos.le] using hρ₂_gt))
  have hsum_z : HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero] using
      hps_f.hasSum_sub hz_eb
  have hsum_ρ₁ : HasSum (fun n : ℕ ↦ a n * (ρ₁ : ℂ) ^ n) (f ρ₁) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, sub_zero] using
      hps_f.hasSum_sub hρ₁_eb
  have hnorm_sum : Summable fun n : ℕ ↦ ‖a n * z ^ n‖ := by
    have hzero := hsum_ρ₁.summable.tendsto_atTop_zero.norm
    simp only [norm_zero] at hzero
    refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
      (div_nonneg (norm_nonneg z) hρ₁_pos.le) ((div_lt_one hρ₁_pos).mpr hρ₁_gt)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hzero.eventually (gt_mem_nhds one_pos)] with n hn
    rw [norm_norm]
    have heq_n : ‖a n * z ^ n‖ = ‖a n * (ρ₁ : ℂ) ^ n‖ * (‖z‖ / ρ₁) ^ n := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hρ₁_pos.le, div_pow ‖z‖ ρ₁ n]
      field_simp [(pow_pos hρ₁_pos n).ne']
    rw [heq_n]
    exact mul_le_of_le_one_left (pow_nonneg (div_nonneg (norm_nonneg z) hρ₁_pos.le) n) hn.le
  exact ⟨hsum_z, hnorm_sum⟩

private lemma qExp_mul_eq_pole_factor {θ ξ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ1 : ξ < 1)
    {w : ℂ} (hw : ‖w‖ < ((1 - ξ) * (1 - θ))⁻¹) :
    qExp θ ((1 - (ξ : ℂ)) * w) =
      ((((1 - ξ) * (1 - θ)) : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf ((1 - (ξ : ℂ)) * w * (1 - (θ : ℂ)) * (θ : ℂ)) (θ : ℂ))⁻¹) /
      ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) - w) := by
  have hq : ‖(θ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hθ0.le]; exact hθ1
  have hlam_pos : 0 < (1 - ξ) * (1 - θ) := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have h1ξ_ne : (1 - (ξ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hξ1.ne')
  have h1θ_ne : (1 - (θ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hθ1.ne')
  have hlam_ne : (1 - (ξ : ℂ)) * (1 - (θ : ℂ)) ≠ 0 := mul_ne_zero h1ξ_ne h1θ_ne
  have hsub_ne : ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) : ℂ) - w ≠ 0 := by
    intro h0
    have heq : w = ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) : ℂ) := (sub_eq_zero.mp h0).symm
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)] at hw
    exact lt_irrefl _ hw
  let u : ℂ := (1 - (ξ : ℂ)) * w * (1 - (θ : ℂ))
  have h1u_eq : 1 - u = (((1 - ξ) * (1 - θ)) : ℂ) *
      (((((1 - ξ) * (1 - θ))⁻¹ : ℝ) : ℂ) - w) := by
    dsimp only [u]; push_cast; field_simp [h1ξ_ne, h1θ_ne]
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq u
  have htail_ne : TauCeti.qPochhammerInf (u * (θ : ℂ)) (θ : ℂ) ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
    dsimp only [u]
    rw [norm_mul, norm_mul, norm_mul,
      show 1 - (ξ : ℂ) = ((1 - ξ : ℝ) : ℂ) by push_cast; rfl,
      show 1 - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.mpr hξ1).le, Real.norm_of_nonneg (sub_pos.mpr hθ1).le,
      Real.norm_of_nonneg hθ0.le]
    have hw1 : ‖w‖ * ((1 - ξ) * (1 - θ)) < 1 := by
      calc ‖w‖ * ((1 - ξ) * (1 - θ))
          < ((1 - ξ) * (1 - θ))⁻¹ * ((1 - ξ) * (1 - θ)) := mul_lt_mul_of_pos_right hw hlam_pos
        _ = 1 := inv_mul_cancel₀ hlam_pos.ne'
    calc (1 - ξ) * ‖w‖ * (1 - θ) * θ
        = (‖w‖ * ((1 - ξ) * (1 - θ))) * θ := by ring
      _ < 1 * 1 := mul_lt_mul' hw1.le hθ1 hθ0.le zero_lt_one
      _ = 1 := one_mul 1
  rw [qExp_of_lt_one hθ1, show (1 - (ξ : ℂ)) * w * (1 - (θ : ℂ)) = u from rfl, hshift,
    mul_inv, h1u_eq, mul_inv]
  field_simp [hlam_ne, hsub_ne, htail_ne]

private lemma hasSum_gf_pos_theta_le1 {θ ξ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hy : y ≤ 0) {z : ℂ}
    (hz : ‖z‖ < ((1 - ξ) * (1 - θ))⁻¹) :
    HasSum (fun n : ℕ ↦ (persistenceProbStarted ξ θ y n : ℂ) * z ^ n)
      (posSmallF θ ξ y z / ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) - z)) ∧
    Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) := by
  let R : ℝ := ((1 - ξ) * (1 - θ))⁻¹
  have hR_pos : 0 < R := inv_pos.mpr (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1))
  let r₀ : ℝ := min (1 / 2) ((1 - θ)⁻¹ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (div_pos (inv_pos.mpr (sub_pos.mpr hθ1)) two_pos)
  let G : ℂ → ℂ := fun w ↦ posSmallF θ ξ y w / ((R : ℂ) - w)
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball 0 R) := fun w hw ↦ by
    have hw_norm : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hR_lt : R < ((1 - ξ) * (1 - θ) * θ)⁻¹ := by
      have hden1 : 0 < (1 - ξ) * (1 - θ) * θ :=
        mul_pos (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)) hθ0
      have hden2 : (1 - ξ) * (1 - θ) * θ < (1 - ξ) * (1 - θ) :=
        mul_lt_of_lt_one_right (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)) hθ1
      exact (inv_lt_inv₀ (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)) hden1).mpr hden2
    have hw_mem : w ∈ Metric.ball (0 : ℂ) ((1 - ξ) * (1 - θ) * θ)⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw_norm hR_lt
    have hsub_ne : (R : ℂ) - w ≠ 0 := fun h0 ↦ by
      have heq : w = (R : ℂ) := (sub_eq_zero.mp h0).symm
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hw_norm
      exact lt_irrefl R hw_norm
    exact (analyticOnNhd_posSmallF hθ0 hθ1 hξ1 w hw_mem).div
      (analyticAt_const.sub analyticAt_id) hsub_ne
  have hsumm_r₀ : ∀ w : ℂ, ‖w‖ < r₀ →
      Summable fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ)‖ * ‖w‖ ^ n := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw ((min_le_left _ _).trans (by norm_num))
    refine (summable_geometric_of_lt_one (norm_nonneg w) hw1).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg w) _)) fun n ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (persistenceProbStarted_nonneg _ _ _ _)]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) n)
      (persistenceProbStarted_le_one hξ0 hξ1.le θ y n)
  have heq_r₀ : ∀ w : ℂ, ‖w‖ < r₀ →
      (∑' n : ℕ, (persistenceProbStarted ξ θ y n : ℂ) * w ^ n) = G w := fun w hw ↦ by
    have hlt_inv : ‖w‖ < (1 - θ)⁻¹ := lt_of_lt_of_le hw
      ((min_le_right _ _).trans (half_le_self (inv_pos.mpr (sub_pos.mpr hθ1)).le))
    have h1 : ‖(1 - (ξ : ℂ)) * w‖ < (1 - θ)⁻¹ := by
      rw [norm_mul, show 1 - (ξ : ℂ) = ((1 - ξ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.mpr hξ1).le]
      exact (mul_le_of_le_one_left (norm_nonneg w) (by linarith)).trans_lt hlt_inv
    have h2 : ‖-(ξ : ℂ) * w‖ < (1 - θ)⁻¹ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hξ0]
      exact (mul_le_of_le_one_left (norm_nonneg w) hξ1.le).trans_lt hlt_inv
    have hwR : ‖w‖ < R := by
      have hR_ge : (1 - θ)⁻¹ ≤ R :=
        (inv_le_inv₀ (sub_pos.mpr hθ1) (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1))).mpr
          (mul_le_of_le_one_left (sub_pos.mpr hθ1).le (by linarith))
      exact lt_of_lt_of_le hlt_inv hR_ge
    have hgf := (persistenceGF_of_nonpos_of_lt_one hθ0 hθ1 hξ0 hξ1.le hy h1 h2).2.2
    rw [← persistenceGF_def, hgf, div_eq_mul_inv, mul_assoc,
      ← posSmallV_eq_qExp_inv_mul hθ0 hθ1 ξ y h2, qExp_mul_eq_pole_factor hθ0 hθ1 hξ1 hwR]
    dsimp only [G, posSmallF, R]
    ring
  exact analytic_powerSeries_extension hR_pos hr₀_pos hsumm_r₀ heq_r₀ hG_an hz

/-- Lemma 3.7 (`gf_pos_theta_le1`): for $0 < \theta < 1$, $\xi \in [0, 1)$, $y \le 0$, and
$|z| < ((1 - \xi)(1 - \theta))^{-1}$, the generating function converges absolutely and equals
$\hat{P}_{\xi, y, \theta}(z) = \frac{f(z)}{\lambda^{-1} - z}$. -/
theorem gf_pos_theta_le1 {θ ξ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hy : y ≤ 0) {z : ℂ} (hz : ‖z‖ < ((1 - ξ) * (1 - θ))⁻¹) :
    Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ∧
    persistenceGF ξ θ y z = posSmallF θ ξ y z / ((((1 - ξ) * (1 - θ))⁻¹ : ℝ) - z) := by
  have h := hasSum_gf_pos_theta_le1 hθ0 hθ1 hξ0 hξ1 hy hz
  exact ⟨h.2, by rw [persistenceGF_def, h.1.tsum_eq]⟩

/-! ### 5. Lemma 3.8 (`asymptotic_pos_theta_neg_y`) and unified started asymptotics -/

/-- Started persistence ratio convergence for $0 < \theta < 1$, $\xi \in [0, 1)$, and $y \le 0$:
$p_n^{\xi, y}(\theta) / ((\lambda (\theta; \theta)_\infty)^{-1} \lambda^{n+1}) \to
h_{\theta, \xi}(y)$. -/
theorem tendsto_persistenceProbStarted_div_of_lt_one_of_nonpos {θ ξ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hy : y ≤ 0) :
    Tendsto (fun n : ℕ ↦
      persistenceProbStarted ξ θ y n /
        ((((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ *
          ((1 - ξ) * (1 - θ)) ^ (n + 1)))
      atTop (𝓝 (hPosSmall θ ξ y)) := by
  let lam : ℝ := (1 - ξ) * (1 - θ)
  let z₀ : ℝ := lam⁻¹
  let z₁ : ℝ := (lam * θ)⁻¹
  have hlam_pos : 0 < lam := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have hz₀_pos : 0 < z₀ := inv_pos.mpr hlam_pos
  have hz₀₁ : z₀ < z₁ :=
    (inv_lt_inv₀ hlam_pos (mul_pos hlam_pos hθ0)).mpr (mul_lt_of_lt_one_right hlam_pos hθ1)
  have hinf_pos : 0 < TauCeti.qPochhammerInf θ θ := qPochhammerInf_self_pos hθ0 hθ1
  let L : ℝ := (lam * TauCeti.qPochhammerInf θ θ)⁻¹ * hPosSmall θ ξ y
  have hlim := tendsto_real_mul_pow_of_powerSeries_simple_pole hz₀_pos hz₀₁
    (analyticOnNhd_posSmallF hθ0 hθ1 hξ1)
    (posSmallF_at_pole hθ0 hθ1 hξ1 hy)
    (fun z hz ↦ (hasSum_gf_pos_theta_le1 hθ0 hθ1 hξ0 hξ1 hy hz).1)
  have hmul := hlim.mul_const (TauCeti.qPochhammerInf θ θ)
  have hlim_eq : L / z₀ * TauCeti.qPochhammerInf θ θ = hPosSmall θ ξ y := by
    dsimp only [L, z₀]
    field_simp [hlam_pos.ne', hinf_pos.ne']
  rw [hlim_eq] at hmul
  refine hmul.congr fun n ↦ ?_
  dsimp only [z₀, lam]
  rw [inv_pow, pow_succ']
  field_simp [hlam_pos.ne', hinf_pos.ne', pow_ne_zero n hlam_pos.ne']

/-- Lemma 3.8 (`asymptotic_pos_theta_neg_y`): for $0 < \theta < 1$, $\xi \in [0, 1)$, and
$y \le 0$,
$p_n^{\xi, y}(\theta) \sim \frac{1}{\lambda (\theta; \theta)_\infty} h_{\theta, \xi}(y)
\lambda^{n+1}$ as $n \to \infty$. -/
theorem asymptotic_pos_theta_neg_y {θ ξ y : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (hy : y ≤ 0) :
    (fun n : ℕ ↦ persistenceProbStarted ξ θ y n) ~[atTop]
      fun n : ℕ ↦
        ((((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ *
          hPosSmall θ ξ y) * ((1 - ξ) * (1 - θ)) ^ (n + 1) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlim := tendsto_persistenceProbStarted_div_of_lt_one_of_nonpos hθ0 hθ1 hξ0 hξ1 hy
  have hh_ne : hPosSmall θ ξ y ≠ 0 := (hPosSmall_pos hθ0 hθ1 hξ0 hξ1 y).ne'
  have hlam_ne : (1 - ξ) * (1 - θ) ≠ 0 := (mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)).ne'
  have hinf_ne : TauCeti.qPochhammerInf θ θ ≠ 0 := (qPochhammerInf_self_pos hθ0 hθ1).ne'
  have hdiv := hlim.div_const (hPosSmall θ ξ y)
  rw [div_self hh_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  have hpow_ne : ((1 - ξ) * (1 - θ)) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hlam_ne
  simp only [Pi.div_apply]
  field_simp [hlam_ne, hinf_ne, hh_ne, hpow_ne]

/-- Unified started persistence ratio convergence for all $y \in \mathbb{R}$, $0 < \theta < 1$,
and $\xi \in [0, 1)$. -/
theorem tendsto_persistenceProbStarted_div_of_lt_one {θ ξ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) (y : ℝ) :
    Tendsto (fun n : ℕ ↦
      persistenceProbStarted ξ θ y n /
        ((((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ *
          ((1 - ξ) * (1 - θ)) ^ (n + 1)))
      atTop (𝓝 (hPosSmall θ ξ y)) := by
  rcases le_or_gt y 0 with hy | hy
  · exact tendsto_persistenceProbStarted_div_of_lt_one_of_nonpos hθ0 hθ1 hξ0 hξ1 hy
  · simpa only [hPosSmall_of_pos θ ξ hy] using
      tendsto_persistenceProbStarted_div_of_lt_one_of_pos hθ0 hθ1 hξ0 hξ1 hy

/-! ### 6. Unconditional persistence asymptotics (`[AR]` Theorem 1(d), Eq (5)) -/

private lemma qExp_inv_ofReal_pos {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hx : 0 ≤ x) :
    0 < (qExp θ⁻¹ (x : ℂ)).re := by
  have hlt : -x < (1 - θ)⁻¹ := (neg_nonpos.mpr hx).trans_lt (inv_pos.mpr (sub_pos.mpr hθ1))
  have hre_pos : 0 < (qExp θ ((-x : ℝ) : ℂ)).re := qExp_re_pos_of_lt_one hθ0 hθ1 hlt
  have him_zero : (qExp θ ((-x : ℝ) : ℂ)).im = 0 := qExp_real_im_zero hθ0 (-x)
  have heq : qExp θ⁻¹ (x : ℂ) = ((qExp θ ((-x : ℝ) : ℂ)).re : ℂ)⁻¹ := by
    have hinv : qExp θ⁻¹ (x : ℂ) = (qExp θ (-(x : ℂ)))⁻¹ := by
      have h1 := qExp_eq_inv_qExp_inv (inv_pos.mpr hθ0) (x : ℂ)
      simpa only [inv_inv] using h1
    rw [hinv, ← Complex.ofReal_neg]
    congr 1
    exact Complex.ext rfl (by simpa using him_zero)
  rw [heq, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr hre_pos

/-- Unconditional persistence ratio convergence (`[AR]` Theorem 1(d), Eq (5)) proved directly
from `persistenceGFUncond_eq_of_lt_one`: for $0 < \theta < 1$ and $\xi \in [0, 1)$,
$p_n^\xi(\theta) / (c_2(\theta, \xi) \lambda^{n+1}) \to 1$, where
$c_2(\theta, \xi) = (\theta; \theta)_\infty^{-1} e_{\theta^{-1}}(\xi / \lambda) > 0$. -/
theorem tendsto_persistenceProb_div_of_lt_one {θ ξ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Tendsto (fun n : ℕ ↦
      persistenceProb ξ θ n /
        (((TauCeti.qPochhammerInf θ θ)⁻¹ *
          (qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re) *
          ((1 - ξ) * (1 - θ)) ^ (n + 1)))
      atTop (𝓝 1) := by
  let lam : ℝ := (1 - ξ) * (1 - θ)
  let z₀ : ℝ := lam⁻¹
  let z₁ : ℝ := (lam * θ)⁻¹
  have hlam_pos : 0 < lam := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have hz₀_pos : 0 < z₀ := inv_pos.mpr hlam_pos
  have hz₀₁ : z₀ < z₁ :=
    (inv_lt_inv₀ hlam_pos (mul_pos hlam_pos hθ0)).mpr (mul_lt_of_lt_one_right hlam_pos hθ1)
  have hinf_pos : 0 < TauCeti.qPochhammerInf θ θ := qPochhammerInf_self_pos hθ0 hθ1
  have hqExp_pos : 0 < (qExp θ⁻¹ ((ξ / lam : ℝ) : ℂ)).re :=
    qExp_inv_ofReal_pos hθ0 hθ1 (div_nonneg hξ0 hlam_pos.le)
  let fU : ℂ → ℂ := fun z ↦
    (lam : ℂ)⁻¹ *
      (TauCeti.qPochhammerInf ((1 - (ξ : ℂ)) * z * (1 - (θ : ℂ)) * (θ : ℂ)) (θ : ℂ))⁻¹ *
      qExp θ⁻¹ ((ξ : ℂ) * z)
  have hfU_an : AnalyticOnNhd ℂ fU (Metric.ball 0 z₁) := fun w hw ↦ by
    have hqExp_an : AnalyticAt ℂ (fun z : ℂ ↦ qExp θ⁻¹ ((ξ : ℂ) * z)) w :=
      ((differentiable_qExp_of_gt_one ((one_lt_inv₀ hθ0).mpr hθ1)).comp
        (differentiable_id.const_mul (ξ : ℂ))).analyticAt w
    exact (analyticAt_const.mul
      (analyticOnNhd_qPochhammerInf_pole_factor hθ0 hθ1 hξ1 w hw)).mul hqExp_an
  let E : ℝ := (qExp θ⁻¹ ((ξ / lam : ℝ) : ℂ)).re
  let L : ℝ := (lam * TauCeti.qPochhammerInf θ θ)⁻¹ * E
  have hfU_pole : fU (z₀ : ℂ) = (L : ℂ) := by
    have h1ξ_ne : (1 - (ξ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hξ1.ne')
    have h1θ_ne : (1 - (θ : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hθ1.ne')
    have harg1 : (1 - (ξ : ℂ)) * (z₀ : ℂ) * (1 - (θ : ℂ)) * (θ : ℂ) = (θ : ℂ) := by
      dsimp only [z₀, lam]; push_cast; field_simp [h1ξ_ne, h1θ_ne]
    have harg2 : (ξ : ℂ) * (z₀ : ℂ) = ((ξ / lam : ℝ) : ℂ) := by
      dsimp only [z₀, lam]; push_cast; ring
    have hqExp_real : qExp θ⁻¹ ((ξ / lam : ℝ) : ℂ) = (E : ℂ) :=
      Complex.ext rfl (by simpa [E] using qExp_real_im_zero (inv_pos.mpr hθ0) (ξ / lam))
    dsimp only [fU, L]
    rw [harg1, harg2, qPochhammerInf_ofReal_self hθ0 hθ1, hqExp_real]
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    have hinfC : ((TauCeti.qPochhammerInf θ θ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hinf_pos.ne'
    push_cast
    field_simp [hlamC, hinfC]
  have hsum : ∀ z : ℂ, ‖z‖ < z₀ →
      Summable (fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * z ^ n) ∧
        1 + z * (∑' n : ℕ, (persistenceProb ξ θ n : ℂ) * z ^ n) = fU z / ((z₀ : ℂ) - z) := by
    intro z hz
    have hgf := persistenceGFUncond_eq_of_lt_one hθ0 hθ1 hξ0 hξ1 hz
    refine ⟨hgf.1.of_norm, ?_⟩
    rw [← persistenceGFUncond_def, hgf.2, qExp_mul_eq_pole_factor hθ0 hθ1 hξ1 hz]
    dsimp only [fU, z₀, lam]
    push_cast
    ring
  have hlim := tendsto_real_mul_pow_of_shifted_powerSeries_simple_pole
    hz₀_pos hz₀₁ hfU_an hfU_pole hsum
  let c₂ : ℝ := (TauCeti.qPochhammerInf θ θ)⁻¹ * E
  have hc₂_pos : 0 < c₂ := mul_pos (inv_pos.mpr hinf_pos) hqExp_pos
  have hdiv := hlim.div_const (L / z₀ ^ 2)
  have hL_eq : L / z₀ ^ 2 = c₂ * lam := by
    dsimp only [c₂, L, z₀, lam]
    field_simp [hlam_pos.ne', hinf_pos.ne']
  have hc₂lam_ne : L / z₀ ^ 2 ≠ 0 := by rw [hL_eq]; exact (mul_pos hc₂_pos hlam_pos).ne'
  rw [div_self hc₂lam_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [hL_eq]
  dsimp only [c₂, z₀, lam, E]
  rw [inv_pow, pow_succ']
  field_simp [hlam_pos.ne', hinf_pos.ne', hqExp_pos.ne', pow_ne_zero n hlam_pos.ne']

/-- Unconditional persistence asymptotics (`[AR]` Theorem 1(d), Eq (5)) for $0 < \theta < 1$
and $\xi \in [0, 1)$:
$p_n^\xi(\theta) \sim (\theta; \theta)_\infty^{-1} e_{\theta^{-1}}(\xi / \lambda) \lambda^{n+1}$
as $n \to \infty$. -/
theorem asymptotic_pos_theta_uncond {θ ξ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    (fun n : ℕ ↦ persistenceProb ξ θ n) ~[atTop]
      fun n : ℕ ↦
        ((TauCeti.qPochhammerInf θ θ)⁻¹ *
          (qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re) *
          ((1 - ξ) * (1 - θ)) ^ (n + 1) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_persistenceProb_div_of_lt_one hθ0 hθ1 hξ0 hξ1)

/-! ### 7. Theorem 1.1(i): existence and Doob $h$-transform kernel for $0 < \theta < 1$ -/

/-- The reduced Doob $h$-transform transition kernel $p'$ for $0 < \theta < 1$ and
$\xi \in [0, 1)$ on $\mathbb{R}$ is a Markov kernel. -/
theorem isMarkovKernel_reducedLimKernel_posSmall {θ ξ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    IsMarkovKernel
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ) ((1 - ξ) * (1 - θ))) :=
  have hlam : 0 < (1 - ξ) * (1 - θ) := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have hinf : 0 < TauCeti.qPochhammerInf θ θ := qPochhammerInf_self_pos hθ0 hθ1
  have hc : 0 < (((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ :=
    inv_pos.mpr (mul_pos hlam hinf)
  have hc₂ : 0 < (TauCeti.qPochhammerInf θ θ)⁻¹ *
      (qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re :=
    mul_pos (inv_pos.mpr hinf) (qExp_inv_ofReal_pos hθ0 hθ1 (div_nonneg hξ0 hlam.le))
  isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics MeasurableSet.univ
    hξ0 hξ1.le (continuous_hPosSmall hθ0 hθ1 ξ)
    (fun x ↦ (hPosSmall_pos hθ0 hθ1 hξ0 hξ1 x).le) hlam hc hc₂
    (fun x _ ↦ hPosSmall_pos hθ0 hθ1 hξ0 hξ1 x)
    (fun x hx ↦ False.elim (hx (Set.mem_univ x)))
    (tendsto_persistenceProbStarted_div_of_lt_one hθ0 hθ1 hξ0 hξ1)
    (tendsto_persistenceProb_div_of_lt_one hθ0 hθ1 hξ0 hξ1)

/-- Theorem 1.1(i): for $0 < \theta < 1$, $\xi \in [0, 1)$, and every $y \in \mathbb{R}$, the
conditioned finite-dimensional distributions $\mathbb{P}_y((M_k)_{1 \le k \le m} \in \cdot \mid
\Omega_n)$ converge as $n \to \infty$ to the time-homogeneous Markov chain on $\mathbb{R}$ with
reduced Doob $h$-transform kernel constructed from $h_{\theta, \xi}$ and
$\lambda = (1 - \xi)(1 - \theta)$. -/
theorem theorem1_1_i {θ ξ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    @HasLimitingCondChain Set.univ θ ξ
      (reducedLimKernelOn Set.univ MeasurableSet.univ θ ξ (hPosSmall θ ξ)
        ((1 - ξ) * (1 - θ)))
      (isMarkovKernel_reducedLimKernel_posSmall hθ0 hθ1 hξ0 hξ1) :=
  have hlam : 0 < (1 - ξ) * (1 - θ) := mul_pos (sub_pos.mpr hξ1) (sub_pos.mpr hθ1)
  have hinf : 0 < TauCeti.qPochhammerInf θ θ := qPochhammerInf_self_pos hθ0 hθ1
  have hc : 0 < (((1 - ξ) * (1 - θ)) * TauCeti.qPochhammerInf θ θ)⁻¹ :=
    inv_pos.mpr (mul_pos hlam hinf)
  have hc₂ : 0 < (TauCeti.qPochhammerInf θ θ)⁻¹ *
      (qExp θ⁻¹ ((ξ / ((1 - ξ) * (1 - θ)) : ℝ) : ℂ)).re :=
    mul_pos (inv_pos.mpr hinf) (qExp_inv_ofReal_pos hθ0 hθ1 (div_nonneg hξ0 hlam.le))
  hasLimitingCondChain_of_persistence_asymptotics MeasurableSet.univ
    hξ0 hξ1.le (continuous_hPosSmall hθ0 hθ1 ξ)
    (fun x ↦ (hPosSmall_pos hθ0 hθ1 hξ0 hξ1 x).le) hlam hc hc₂ (Or.inl ⟨hθ1.le, rfl⟩)
    (fun x _ ↦ hPosSmall_pos hθ0 hθ1 hξ0 hξ1 x)
    (fun x hx ↦ False.elim (hx (Set.mem_univ x)))
    (tendsto_persistenceProbStarted_div_of_lt_one hθ0 hθ1 hξ0 hξ1)
    (tendsto_persistenceProb_div_of_lt_one hθ0 hθ1 hξ0 hξ1)

end Papers.arxiv_2609_08794
