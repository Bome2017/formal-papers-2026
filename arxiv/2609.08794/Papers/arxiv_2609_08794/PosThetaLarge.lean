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
public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Large Positive $\theta$ ($\theta > 1$) Persistence Asymptotics and Doob $h$-Transform

Formalizes the persistence asymptotics, candidate right eigenfunction, generating-function
singularity analysis, unconditional persistence asymptotics, and convergence to the limiting
Doob $h$-transform Markov chain on $\Omega = (-\infty, 0)$ for the MA(1) process with
asymmetric Laplace innovations in the regime $\theta > 1$:

- `persistenceProbStarted_eq_theta_gt_one_nonneg`, `asymptotic_pos_theta_ge1_pos_y`,
  `tendsto_persistenceProbStarted_div_of_gt_one_nonneg`: closed-form formula and superexponential
  decay of $p_n^{\xi, y}(\theta)$ for $\theta > 1$, $\xi \in [0, 1]$, and $y \ge 0$ (Lemma 3.9).
- `posLargeV`, `differentiable_posLargeV`: entire analytic factor $v_y(z)$ for $\theta > 1$ and
  $y \le 0$ (Lemma 3.10).
- `hPosLarge`, `posLargeS`, `posLargeApprox`, `continuous_hPosLarge`, `hPosLarge_nonneg`,
  `hPosLarge_zero`, `hPosLarge_pos_of_neg`: candidate eigenfunction $h_{\theta, \xi}$ and its
  continuity, nonnegativity, vanishing on $[0, \infty)$, and strict positivity on $(-\infty, 0)$
  via the delay differential equation for $s(x)$ and finite-$q$-binomial approximations
  (Lemma 3.11).
- `posLargeF`, `analyticOnNhd_posLargeF`, `gf_pos_theta_ge1`, `posLargeF_at_pole`: simple-pole
  representation of $\hat{P}_{\xi, y, \theta}(z)$ at $\lambda^{-1} = ((1 - \theta^{-1})\xi)^{-1}$
  for $\xi \in (0, 1]$ and $y \le 0$ (Lemma 3.12).
- `tendsto_persistenceProbStarted_div_of_gt_one`, `asymptotic_theta_ge1_neg_y`: sharp started
  persistence asymptotics for all $y \in \mathbb{R}$ (Lemma 3.13).
- `tendsto_persistenceProb_div_of_gt_one`, `isEquivalent_persistenceProb_of_gt_one`: direct proof
  of the unconditional persistence asymptotics
  $p_n^\xi(\theta) \sim \frac{e_\theta((1-\xi)/\lambda)}{(\theta^{-1};\theta^{-1})_\infty}
  \lambda^{n+1}$ without external axioms.
- `isRightEigenfunction_hPosLarge`, `isMarkovKernel_reducedLimKernelOn_posLarge`,
  `theorem1_1_ii`: right eigenfunction equation, Markov property of the reduced kernel on
  $(-\infty, 0)$, and finite-dimensional convergence to the Doob $h$-transform chain
  (Theorem 1.1(ii)).

## Source correspondence

Corresponds to Section 3.3 (lines 882--1033: `\label{asymptotic_pos_theta_ge1_pos_y}`,
`\label{v_entire_thetage1}`, `\label{thetage1_h_pos}`, `\label{gf_pos_theta_ge1}`,
`\label{asymptotic_theta_ge1_neg_y}`) and Proof of Theorem `\ref{maintheorem}` (ii) of
`arXiv:2609.08794`.
-/

public section

namespace Papers.arxiv_2609_08794

open MeasureTheory ProbabilityTheory Filter Set Asymptotics Complex
open scoped Topology

/-! ### 1. Auxiliary $q$-Pochhammer / $q$-exponential facts and Lemma 3.9 -/

private lemma qPochhammerInf_ofReal' {q : ℝ} (hq : |q| < 1) (a : ℝ) :
    TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) = ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) := by
  have hqR : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hqC : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have h1 : Tendsto (fun m ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ)) atTop
      (𝓝 ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hqR a)
  have h2 : Tendsto (fun m ↦ TauCeti.qPochhammer (a : ℂ) (q : ℂ) m) atTop
      (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    TauCeti.tendsto_qPochhammer hqC (a : ℂ)
  have heq : ∀ m, TauCeti.qPochhammer (a : ℂ) (q : ℂ) m = ((TauCeti.qPochhammer a q m : ℝ) : ℂ) :=
    fun m ↦ (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique (h2.congr heq) h1

private lemma qPochhammerInf_pos_of_lt_one {a q : ℝ} (ha : a < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hqR : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hqR a)
      (Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos ha hq0 hq1.le m).le)
  have hne : TauCeti.qPochhammerInf a q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hqR fun k heq ↦ ?_
    have hlt : a * q ^ k < 1 := by
      rcases le_or_gt 0 a with h | h
      · exact (mul_le_of_le_one_right h (pow_le_one₀ hq0 hq1.le)).trans_lt ha
      · exact (mul_nonpos_of_nonpos_of_nonneg h.le (pow_nonneg hq0 k)).trans_lt zero_lt_one
    linarith
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma ofReal_qFactorial' (θ : ℝ) (n : ℕ) :
    ((QAnalogue.qFactorial θ n : ℝ) : ℂ) = QAnalogue.qFactorial (θ : ℂ) n := by
  simpa using QAnalogue.map_qFactorial Complex.ofRealHom θ n

private lemma summable_qExp_real_of_gt_one {θ : ℝ} (hθ : 1 < θ) (r : ℝ) :
    Summable fun j : ℕ ↦ r ^ j / QAnalogue.qFactorial θ j := by
  have hs := (hasSum_qExp_of_gt_one hθ (r : ℂ)).summable
  refine (Complex.reCLM.summable hs).congr fun j ↦ ?_
  rw [Complex.reCLM_apply, ← Complex.ofReal_pow, ← ofReal_qFactorial', ← Complex.ofReal_div,
    Complex.ofReal_re]

/-- For $\theta > 1$ and real $x \ge 0$, $e_\theta(x)$ is real and strictly positive. -/
lemma qExp_pos_of_gt_one_of_nonneg {θ x : ℝ} (hθ : 1 < θ) (hx : 0 ≤ x) :
    0 < (qExp θ (x : ℂ)).re := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have h1θ : 0 < (1 - θ⁻¹)⁻¹ := inv_pos.mpr (sub_pos.mpr hinv1)
  have hpos := qExp_re_pos_of_lt_one hinv0 hinv1 (x := -x) (by linarith)
  have him : (qExp θ⁻¹ ((-x : ℝ) : ℂ)).im = 0 := qExp_real_im_zero hinv0 (-x)
  have hcx : qExp θ⁻¹ ((-x : ℝ) : ℂ) = ((qExp θ⁻¹ ((-x : ℝ) : ℂ)).re : ℂ) :=
    Complex.ext rfl him
  rw [qExp_eq_inv_qExp_inv (zero_lt_one.trans hθ) (x : ℂ), ← Complex.ofReal_neg, hcx,
    ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr hpos

/-- Closed-form expression for the started persistence probability $p_n^{\xi, y}(\theta)$ when
$\theta > 1$, $\xi \in [0, 1]$, and $y \ge 0$. -/
theorem persistenceProbStarted_eq_theta_gt_one_nonneg {θ ξ y : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hy : 0 ≤ y) (n : ℕ) :
    persistenceProbStarted ξ θ y n =
      ((1 - θ⁻¹) * (1 - ξ)) ^ n / TauCeti.qPochhammer θ⁻¹ θ⁻¹ n *
        θ⁻¹ ^ (n * (n - 1) / 2) * Real.exp (-(θ * (1 - θ ^ n) / (1 - θ)) * y) := by
  rcases n with _ | m
  · simp [persistenceProbStarted_zero hξ0 hξ1]
  · have hθ0 : (0 : ℝ) < θ := zero_lt_one.trans hθ
    have hθ1 : θ ≠ 1 := hθ.ne'
    have hinv1 : θ⁻¹ ≠ 1 := (inv_lt_one_of_one_lt₀ hθ).ne
    have hq0 : TauCeti.qPochhammer θ⁻¹ θ⁻¹ (m + 1) ≠ 0 :=
      (TauCeti.qPochhammer_pos (inv_lt_one_of_one_lt₀ hθ) (inv_pos.mpr hθ0).le
        (inv_lt_one_of_one_lt₀ hθ).le (m + 1)).ne'
    have hpow0 : θ ^ ((m + 1) * (m + 1 - 1) / 2) ≠ 0 := pow_ne_zero _ hθ0.ne'
    have h1inv : 1 - θ⁻¹ ≠ 0 := sub_ne_zero.mpr hinv1.symm
    rw [persistenceProbStarted_of_nonneg_of_pos hθ0 hξ0 hξ1 hy (Nat.succ_pos m), posC_def,
      posAlpha_eq_mul_div hθ1, qFactorial_inv_relation hθ0.ne',
      qFactorial_eq_qPochhammer_div hinv1, inv_pow, mul_pow]
    field_simp [hq0, hpow0, h1inv]

/-- Lemma 3.9 (`asymptotic_pos_theta_ge1_pos_y`): for $\theta > 1$, $\xi \in [0, 1]$, and
$y \ge 0$, the started persistence probabilities $(p_n^{\xi, y}(\theta))_n$ decay
superexponentially. -/
theorem asymptotic_pos_theta_ge1_pos_y {θ ξ y : ℝ} (hθ : 1 < θ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hy : 0 ≤ y) :
    ∀ r > 0, Tendsto (fun n : ℕ ↦ persistenceProbStarted ξ θ y n / r ^ n) atTop (𝓝 0) := by
  intro r hr
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hQ_pos : 0 < TauCeti.qPochhammerInf θ⁻¹ θ⁻¹ :=
    qPochhammerInf_pos_of_lt_one hinv1 hinv0.le hinv1
  have hQ_lim : Tendsto (fun n : ℕ ↦ (TauCeti.qPochhammer θ⁻¹ θ⁻¹ n)⁻¹) atTop
      (𝓝 (TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹) :=
    (TauCeti.tendsto_qPochhammer (by rw [Real.norm_of_nonneg hinv0.le]; exact hinv1) θ⁻¹).inv₀
      hQ_pos.ne'
  have hQ_ev : ∀ᶠ n in atTop,
      (TauCeti.qPochhammer θ⁻¹ θ⁻¹ n)⁻¹ ≤ (TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ + 1 :=
    hQ_lim.eventually (ge_mem_nhds (lt_add_one _))
  have hhalf_tend : Tendsto (fun n : ℕ ↦ θ⁻¹ ^ ((n - 1) / 2) / r) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ θ⁻¹ ^ k / r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv0.le hinv1).div_const r
    have hidx : Tendsto (fun n : ℕ ↦ (n - 1) / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + 1, fun n hn ↦ by omega⟩
    exact hdiv.comp hidx
  have hpow_ev : ∀ᶠ n in atTop, θ⁻¹ ^ ((n - 1) / 2) / r ≤ 1 / 2 :=
    hhalf_tend.eventually (ge_mem_nhds (by norm_num))
  let C : ℝ := (TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ + 1
  have hC_nn : 0 ≤ C := add_nonneg (inv_nonneg.mpr hQ_pos.le) zero_le_one
  have hbound : Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (persistenceProbStarted_nonneg ξ θ y n) (pow_pos hr n).le) ?_ hbound
  filter_upwards [hQ_ev, hpow_ev] with n hQn hpn
  rw [persistenceProbStarted_eq_theta_gt_one_nonneg hθ hξ0 hξ1 hy n, ← posAlpha_eq_mul_div hθ.ne']
  have h1ξ : (1 - θ⁻¹) * (1 - ξ) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hξ1) (by linarith)).trans (by linarith)
  have h1ξ_nn : 0 ≤ (1 - θ⁻¹) * (1 - ξ) := mul_nonneg (sub_pos.mpr hinv1).le (sub_nonneg.mpr hξ1)
  have hexp_le : Real.exp (-posAlpha θ n * y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (posAlpha_nonneg hθ0.le n)) hy)
  have hqp_pos : 0 < TauCeti.qPochhammer θ⁻¹ θ⁻¹ n :=
    TauCeti.qPochhammer_pos hinv1 hinv0.le hinv1.le n
  have hexp_div : θ⁻¹ ^ (n * (n - 1) / 2) / r ^ n ≤ (1 / 2 : ℝ) ^ n := by
    have hmul : n * ((n - 1) / 2) ≤ n * (n - 1) / 2 :=
      (Nat.le_div_iff_mul_le two_pos).mpr <| by
        calc n * ((n - 1) / 2) * 2 = n * (2 * ((n - 1) / 2)) := by ring
          _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (Nat.mul_div_le (n - 1) 2)
    have hpow_le : θ⁻¹ ^ (n * (n - 1) / 2) ≤ (θ⁻¹ ^ ((n - 1) / 2)) ^ n := by
      rw [← pow_mul, mul_comm ((n - 1) / 2) n]
      exact pow_le_pow_of_le_one hinv0.le hinv1.le hmul
    calc θ⁻¹ ^ (n * (n - 1) / 2) / r ^ n
        ≤ (θ⁻¹ ^ ((n - 1) / 2)) ^ n / r ^ n :=
          div_le_div_of_nonneg_right hpow_le (pow_nonneg hr.le n)
      _ = (θ⁻¹ ^ ((n - 1) / 2) / r) ^ n := by rw [div_pow]
      _ ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_left₀ (div_nonneg (pow_nonneg hinv0.le _) hr.le) hpn n
  calc ((1 - θ⁻¹) * (1 - ξ)) ^ n / TauCeti.qPochhammer θ⁻¹ θ⁻¹ n *
          θ⁻¹ ^ (n * (n - 1) / 2) * Real.exp (-posAlpha θ n * y) / r ^ n
      ≤ 1 / TauCeti.qPochhammer θ⁻¹ θ⁻¹ n * θ⁻¹ ^ (n * (n - 1) / 2) * 1 / r ^ n := by
        have h1 : ((1 - θ⁻¹) * (1 - ξ)) ^ n ≤ 1 := pow_le_one₀ h1ξ_nn h1ξ
        gcongr
    _ = (TauCeti.qPochhammer θ⁻¹ θ⁻¹ n)⁻¹ * (θ⁻¹ ^ (n * (n - 1) / 2) / r ^ n) := by ring
    _ ≤ C * (1 / 2 : ℝ) ^ n := by
        exact mul_le_mul hQn hexp_div
          (div_nonneg (pow_nonneg hinv0.le _) (pow_pos hr n).le) hC_nn

/-- Decay of `persistenceProbStarted ξ θ y n / (c * ((1 - θ⁻¹) * ξ) ^ (n + 1))` to `0` for
$\theta > 1$, $\xi \in (0, 1]$, $y \ge 0$, and $c > 0$. -/
lemma tendsto_persistenceProbStarted_div_of_gt_one_nonneg {θ ξ y c : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hy : 0 ≤ y) (_hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ persistenceProbStarted ξ θ y n / (c * ((1 - θ⁻¹) * ξ) ^ (n + 1)))
      atTop (𝓝 0) := by
  have hlam : 0 < (1 - θ⁻¹) * ξ := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)) hξ0
  have hdec := asymptotic_pos_theta_ge1_pos_y hθ hξ0.le hξ1 hy ((1 - θ⁻¹) * ξ) hlam
  simpa only [zero_div] using (hdec.div_const (c * ((1 - θ⁻¹) * ξ))).congr fun n ↦ by
    rw [div_div]
    congr 1
    ring

/-! ### 2. Lemma 3.10 (`v_entire_thetage1`) -/

/-- Auxiliary function
$v_y(z) = e_\theta((1 - \xi)z) \sum_{j=0}^\infty \frac{(-\xi z)^j}{[j]_\theta!}
e^{\frac{\theta(1 - \theta^j)}{1 - \theta} y}$ for $\theta > 1$ and $y \le 0$. -/
noncomputable def posLargeV (θ ξ y : ℝ) (z : ℂ) : ℂ :=
  qExp θ ((1 - (ξ : ℂ)) * z) *
    ∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
      (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)

lemma posLargeV_def (θ ξ y : ℝ) (z : ℂ) :
    posLargeV θ ξ y z =
      qExp θ ((1 - (ξ : ℂ)) * z) *
        ∑' j : ℕ, (-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
          (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ) := by
  unfold posLargeV; rfl

lemma posLargeV_real_im_zero {θ : ℝ} (hθ : 0 < θ) (ξ y x : ℝ) :
    (posLargeV θ ξ y (x : ℂ)).im = 0 := by
  have hq : (qExp θ ((1 - (ξ : ℂ)) * (x : ℂ))).im = 0 := by
    rw [show (1 - (ξ : ℂ)) * (x : ℂ) = (((1 - ξ) * x : ℝ) : ℂ) by push_cast; rfl]
    exact qExp_real_im_zero hθ _
  have hts : (∑' j : ℕ, (-(ξ : ℂ) * (x : ℂ)) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
      (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)).im = 0 := by
    have heq : (fun j : ℕ ↦ (-(ξ : ℂ) * (x : ℂ)) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
          (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)) =
        fun j : ℕ ↦ (((-ξ * x) ^ j / QAnalogue.qFactorial θ j *
          Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℝ) : ℂ) := by
      ext j; push_cast [← ofReal_qFactorial']; ring
    rw [heq, ← Complex.ofReal_tsum, Complex.ofReal_im]
  rw [posLargeV_def, Complex.mul_im, hq, hts]; ring

lemma summable_norm_posLargeV_series {θ : ℝ} (hθ : 1 < θ) (ξ : ℝ) {y : ℝ} (hy : y ≤ 0)
    (z : ℂ) :
    Summable fun j : ℕ ↦
      ‖(-(ξ : ℂ) * z) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
        (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)‖ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  refine (summable_qExp_real_of_gt_one hθ ‖-(ξ : ℂ) * z‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  have hexp_le : Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) ≤ 1 := by
    rw [← posAlpha_eq_mul_div hθ.ne']
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (posAlpha_nonneg hθ0.le j) hy)
  rw [norm_mul, norm_div, norm_pow, ← ofReal_qFactorial', Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ0.le j).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right
    (div_nonneg (pow_nonneg (norm_nonneg _) j) (QCalculus.qFactorial_pos hθ0.le j).le) hexp_le

/-- Lemma 3.10 (`v_entire_thetage1`): for $\theta > 1$, $\xi \in [0, 1]$, and $y \le 0$,
$v_y$ is entire on $\mathbb{C}$. -/
theorem differentiable_posLargeV {θ ξ y : ℝ} (hθ : 1 < θ) (_hξ0 : 0 ≤ ξ) (_hξ1 : ξ ≤ 1)
    (hy : y ≤ 0) :
    Differentiable ℂ (posLargeV θ ξ y) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  let F : ℕ → ℂ → ℂ := fun j w ↦
    (-(ξ : ℂ) * w) ^ j / QAnalogue.qFactorial (θ : ℂ) j *
      (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)
  have hS_diff : Differentiable ℂ fun w : ℂ ↦ ∑' j : ℕ, F j w := by
    intro z
    have hR_open : IsOpen (Metric.ball (0 : ℂ) (‖z‖ + 1)) := Metric.isOpen_ball
    have hdiffOn : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' j : ℕ, F j w)
        (Metric.ball (0 : ℂ) (‖z‖ + 1)) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun j : ℕ ↦ (|ξ| * (‖z‖ + 1)) ^ j / QAnalogue.qFactorial θ j)
        (summable_qExp_real_of_gt_one hθ (|ξ| * (‖z‖ + 1))) (fun j ↦ ?_) hR_open fun j w hw ↦ ?_
      · exact (((((differentiable_id.const_mul (-(ξ : ℂ))).pow j).div_const _).mul_const
          _).differentiableOn)
      · rw [Metric.mem_ball, dist_zero_right] at hw
        have hexp_le : Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) ≤ 1 := by
          rw [← posAlpha_eq_mul_div hθ.ne']
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos (posAlpha_nonneg hθ0.le j) hy)
        have hnorm_w : ‖-(ξ : ℂ) * w‖ ≤ |ξ| * (‖z‖ + 1) := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hw.le (abs_nonneg ξ)
        dsimp only [F]
        rw [norm_mul, norm_div, norm_pow, ← ofReal_qFactorial', Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (QCalculus.qFactorial_pos hθ0.le j).le,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_right
          (div_nonneg (pow_nonneg (norm_nonneg _) j) (QCalculus.qFactorial_pos hθ0.le j).le)
          hexp_le).trans (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hnorm_w j) (QCalculus.qFactorial_pos hθ0.le j).le)
    exact (hdiffOn.differentiableAt (hR_open.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; linarith)))
  have hq_diff : Differentiable ℂ fun w : ℂ ↦ qExp θ ((1 - (ξ : ℂ)) * w) :=
    (differentiable_qExp_of_gt_one hθ).comp (differentiable_id.const_mul _)
  rw [show posLargeV θ ξ y = fun w ↦ qExp θ ((1 - (ξ : ℂ)) * w) * ∑' j : ℕ, F j w from
    funext (posLargeV_def θ ξ y)]
  exact hq_diff.mul hS_diff

/-! ### 3. Candidate eigenfunction `hPosLarge` and Lemma 3.11 (`thetage1_h_pos`) -/

/-- Candidate right eigenfunction $h_{\theta, \xi}$ for $\theta > 1$ and $\xi \in (0, 1]$,
vanishing on $(0, \infty)$ and given by $v_y(\lambda^{-1})$ on $(-\infty, 0]$. -/
noncomputable def hPosLarge (θ ξ y : ℝ) : ℝ :=
  if 0 < y then 0 else (posLargeV θ ξ y (((1 - θ⁻¹) * ξ)⁻¹ : ℂ)).re

lemma hPosLarge_def (θ ξ y : ℝ) :
    hPosLarge θ ξ y =
      if 0 < y then 0 else (posLargeV θ ξ y (((1 - θ⁻¹) * ξ)⁻¹ : ℂ)).re := by
  unfold hPosLarge; rfl

@[simp]
lemma hPosLarge_of_pos (θ ξ : ℝ) {y : ℝ} (hy : 0 < y) : hPosLarge θ ξ y = 0 := by
  simp [hPosLarge_def, hy]

/-- Normalized series $s(x) = \sum_{j=0}^\infty \frac{(-1)^j}{(1 - \theta^{-1})^j [j]_\theta!}
e^{-\alpha_j x}$ for $x \ge 0$. -/
noncomputable def posLargeS (θ x : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
    Real.exp (-posAlpha θ j * x)

lemma posLargeS_def (θ x : ℝ) :
    posLargeS θ x =
      ∑' j : ℕ, (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
        Real.exp (-posAlpha θ j * x) := by
  unfold posLargeS; rfl

/-- Finite-$q$-binomial truncation $S_n(x)$ of `posLargeS θ x`. -/
noncomputable def posLargeApprox (θ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
      (TauCeti.qPochhammer θ⁻¹ θ⁻¹ n / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n - j)) *
      Real.exp (-posAlpha θ j * x)

lemma posLargeApprox_def (θ : ℝ) (n : ℕ) (x : ℝ) :
    posLargeApprox θ n x =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
          (TauCeti.qPochhammer θ⁻¹ θ⁻¹ n / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n - j)) *
          Real.exp (-posAlpha θ j * x) := by
  unfold posLargeApprox; rfl

private lemma ofReal_inv_lam (θ ξ : ℝ) :
    ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) = ((1 - ((θ⁻¹ : ℝ) : ℂ)) * (ξ : ℂ))⁻¹ := by
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]

private lemma hPosLarge_of_nonpos {θ ξ y : ℝ} (hy : y ≤ 0) :
    hPosLarge θ ξ y =
      (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re *
        ∑' j : ℕ, (-ξ / ((1 - θ⁻¹) * ξ)) ^ j / QAnalogue.qFactorial θ j *
          Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) := by
  rw [hPosLarge_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy)),
    ← ofReal_inv_lam, posLargeV_def]
  have harg1 : (1 - (ξ : ℂ)) * ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) =
      (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ) := by
    push_cast; ring
  have hts :
      (∑' j : ℕ, (-(ξ : ℂ) * ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ)) ^ j /
          QAnalogue.qFactorial (θ : ℂ) j * (Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℂ)) =
        ((∑' j : ℕ, (-ξ / ((1 - θ⁻¹) * ξ)) ^ j / QAnalogue.qFactorial θ j *
          Real.exp (θ * (1 - θ ^ j) / (1 - θ) * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j ↦ ?_
    push_cast [← ofReal_qFactorial']
    rw [← div_eq_mul_inv]
  rw [harg1, hts, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

lemma hPosLarge_of_nonpos_eq_posLargeS {θ ξ y : ℝ} (hθ : 1 < θ) (hξ : 0 < ξ) (hy : y ≤ 0) :
    hPosLarge θ ξ y =
      (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re * posLargeS θ (-y) := by
  rw [hPosLarge_of_nonpos hy, posLargeS_def]
  congr 1
  refine tsum_congr fun j ↦ ?_
  have hneg : -ξ / ((1 - θ⁻¹) * ξ) = (-1 : ℝ) / (1 - θ⁻¹) := by field_simp [hξ.ne']
  have hexp : θ * (1 - θ ^ j) / (1 - θ) * y = -posAlpha θ j * (-y) := by
    rw [posAlpha_eq_mul_div hθ.ne']; ring
  rw [hneg, div_pow, div_div, hexp]

private lemma posLargeApprox_zero_of_succ {θ : ℝ} (hθ : 1 < θ) (n : ℕ) :
    posLargeApprox θ (n + 1) 0 = 0 := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hqR : ‖θ⁻¹‖ < 1 := by rw [Real.norm_of_nonneg hinv0.le]; exact hinv1
  have h1q : 1 - θ⁻¹ ≠ 0 := (sub_pos.mpr hinv1).ne'
  have hcaus := QCalculus.qPochhammer_eq_sum_qBinom (1 : ℝ) θ⁻¹ (n + 1)
  rw [TauCeti.qPochhammer_one_left_succ] at hcaus
  rw [posLargeApprox_def]
  conv_rhs => rw [hcaus]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hqj : TauCeti.qPochhammer θ⁻¹ θ⁻¹ j ≠ 0 :=
    (TauCeti.qPochhammer_pos hinv1 hinv0.le hinv1.le j).ne'
  have hqnj : TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1 - j) ≠ 0 :=
    (TauCeti.qPochhammer_pos hinv1 hinv0.le hinv1.le (n + 1 - j)).ne'
  rw [mul_zero, Real.exp_zero, mul_one, one_pow, mul_one,
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hqR hjn,
    qFactorial_inv_relation hθ0.ne', qFactorial_eq_qPochhammer_div hinv1.ne,
    Nat.choose_two_right]
  have hpow : θ ^ (j * (j - 1) / 2) ≠ 0 := pow_ne_zero _ hθ0.ne'
  rw [inv_pow]
  field_simp [h1q, hqj, hqnj, hpow]

private lemma summable_posLargeS_bound {θ : ℝ} (hθ : 1 < θ) :
    Summable fun j : ℕ ↦ (1 - θ⁻¹)⁻¹ ^ j / QAnalogue.qFactorial θ j := by
  simpa only [inv_pow, div_eq_mul_inv, one_div] using
    (summable_qExp_real_of_gt_one hθ (1 - θ⁻¹)⁻¹).congr fun j ↦ by ring

private lemma norm_posLargeS_term_le {θ : ℝ} (hθ : 1 < θ) {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    ‖(-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) * Real.exp (-posAlpha θ j * x)‖ ≤
      (1 - θ⁻¹)⁻¹ ^ j / QAnalogue.qFactorial θ j := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have h1q : 0 < 1 - θ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)
  have hexp_le : Real.exp (-posAlpha θ j * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (posAlpha_nonneg hθ0.le j)) hx)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_mul, abs_pow, abs_of_pos h1q, abs_of_pos (QCalculus.qFactorial_pos hθ0.le j),
    abs_of_pos (Real.exp_pos _)]
  calc 1 / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) * Real.exp (-posAlpha θ j * x)
      ≤ 1 / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le
          (div_nonneg zero_le_one (mul_nonneg (pow_nonneg h1q.le j)
            (QCalculus.qFactorial_pos hθ0.le j).le))
    _ = (1 - θ⁻¹)⁻¹ ^ j / QAnalogue.qFactorial θ j := by rw [mul_one, inv_pow]; ring

private lemma qPochhammer_div_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {n j : ℕ}
    (hjn : j ≤ n) :
    0 ≤ TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - j) ∧
      TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - j) ≤ 1 := by
  have hadd : n = (n - j) + j := (Nat.sub_add_cancel hjn).symm
  have hden : 0 < TauCeti.qPochhammer q q (n - j) := TauCeti.qPochhammer_pos hq1 hq0 hq1.le _
  have hfact : TauCeti.qPochhammer q q n / TauCeti.qPochhammer q q (n - j) =
      TauCeti.qPochhammer (q * q ^ (n - j)) q j := by
    conv_lhs => arg 1; rw [hadd, TauCeti.qPochhammer_add]
    exact mul_div_cancel_left₀ _ hden.ne'
  rw [hfact, TauCeti.qPochhammer_def]
  have hmul_le_one : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 :=
    fun a b ha0 ha1 _ hb1 ↦ (mul_le_mul_of_nonneg_left hb1 ha0).trans (by simpa using ha1)
  have hqnj_nn : 0 ≤ q * q ^ (n - j) := mul_nonneg hq0 (pow_nonneg hq0 _)
  have hqnj_le : q * q ^ (n - j) ≤ 1 :=
    hmul_le_one q (q ^ (n - j)) hq0 hq1.le (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1.le)
  have hk_nn : ∀ k : ℕ, 0 ≤ q * q ^ (n - j) * q ^ k := fun k ↦
    mul_nonneg hqnj_nn (pow_nonneg hq0 k)
  have hk_le : ∀ k : ℕ, q * q ^ (n - j) * q ^ k ≤ 1 := fun k ↦
    hmul_le_one _ _ hqnj_nn hqnj_le (pow_nonneg hq0 k) (pow_le_one₀ hq0 hq1.le)
  refine ⟨Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hk_le k),
    Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr (hk_le k))
      (fun k _ ↦ sub_le_self 1 (hk_nn k))⟩

lemma tendsto_posLargeApprox {θ x : ℝ} (hθ : 1 < θ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ posLargeApprox θ n x) atTop (𝓝 (posLargeS θ x)) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hqR : ‖θ⁻¹‖ < 1 := by rw [Real.norm_of_nonneg hinv0.le]; exact hinv1
  let a : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) * Real.exp (-posAlpha θ j * x)
  let f : ℕ → ℕ → ℝ := fun n j ↦
    if j ≤ n then (TauCeti.qPochhammer θ⁻¹ θ⁻¹ n / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n - j)) * a j
    else 0
  have hrew : ∀ n : ℕ, posLargeApprox θ n x = ∑' j : ℕ, f n j := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [posLargeApprox_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [f, hjn, ↓reduceIte, a]; ring
    · intro j hj
      have hgt : ¬ j ≤ n := by
        rw [Finset.mem_range, not_lt] at hj; omega
      simp [f, hgt]
  simp_rw [hrew, posLargeS_def]
  refine tendsto_tsum_of_dominated_convergence (summable_posLargeS_bound hθ)
    (fun j ↦ ?_) (Eventually.of_forall fun n j ↦ ?_)
  · have hQ_ne : TauCeti.qPochhammerInf θ⁻¹ θ⁻¹ ≠ 0 :=
      (qPochhammerInf_pos_of_lt_one hinv1 hinv0.le hinv1).ne'
    have hnum : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer θ⁻¹ θ⁻¹ n) atTop
        (𝓝 (TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)) := TauCeti.tendsto_qPochhammer hqR θ⁻¹
    have hsub : Tendsto (fun n : ℕ ↦ n - j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + j, fun n hn ↦ by omega⟩
    have hden : Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n - j)) atTop
        (𝓝 (TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)) := hnum.comp hsub
    have hrat : Tendsto (fun n : ℕ ↦
        (TauCeti.qPochhammer θ⁻¹ θ⁻¹ n / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n - j)) * a j) atTop
        (𝓝 (1 * a j)) := by
      simpa only [Pi.div_apply, div_self hQ_ne] using (hnum.div hden hQ_ne).mul_const (a j)
    rw [one_mul] at hrat
    refine hrat.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [f, hn]
  · by_cases hjn : j ≤ n
    · obtain ⟨h0, h1⟩ := qPochhammer_div_le_one hinv0.le hinv1 hjn
      simp only [f, hjn, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (norm_posLargeS_term_le hθ hx j)
    · simp only [f, hjn, ↓reduceIte, norm_zero]
      exact div_nonneg (pow_nonneg (inv_nonneg.mpr (sub_pos.mpr hinv1).le) j)
        (QCalculus.qFactorial_pos (zero_lt_one.trans hθ).le j).le

lemma posLargeS_zero {θ : ℝ} (hθ : 1 < θ) : posLargeS θ 0 = 0 := by
  have ht := tendsto_posLargeApprox hθ le_rfl
  have hev : (fun n : ℕ ↦ posLargeApprox θ n 0) =ᶠ[atTop] fun _ ↦ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    exact posLargeApprox_zero_of_succ hθ m
  exact tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds

@[simp]
lemma hPosLarge_zero {θ ξ : ℝ} (hθ : 1 < θ) (hξ : 0 < ξ) : hPosLarge θ ξ 0 = 0 := by
  rw [hPosLarge_of_nonpos_eq_posLargeS hθ hξ le_rfl, neg_zero, posLargeS_zero hθ, mul_zero]

lemma hasDerivAt_posLargeApprox {θ : ℝ} (hθ : 1 < θ) (n : ℕ) (x : ℝ) :
    HasDerivAt (posLargeApprox θ (n + 1))
      (θ * (1 - θ⁻¹ ^ (n + 1)) / (1 - θ⁻¹) * Real.exp (-θ * x) *
        posLargeApprox θ n (θ * x)) x := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have h1q : 1 - θ⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)).ne'
  let term : ℕ → ℝ → ℝ := fun j y ↦
    (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
      (TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1) / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1 - j)) *
      Real.exp (-posAlpha θ j * y)
  have hderiv_each : ∀ j ∈ Finset.range (n + 2),
      HasDerivAt (term j)
        ((-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
          (TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1) / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1 - j)) *
          (-posAlpha θ j * Real.exp (-posAlpha θ j * x))) x := fun j _ ↦ by
    have hd0 : HasDerivAt (fun y : ℝ ↦ -posAlpha θ j * y) (-posAlpha θ j) x := by
      simpa using (hasDerivAt_id x).const_mul (-posAlpha θ j)
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-posAlpha θ j * y))
        (Real.exp (-posAlpha θ j * x) * (-posAlpha θ j)) x :=
      (Real.hasDerivAt_exp (-posAlpha θ j * x)).comp x hd0
    simpa only [term, mul_comm (Real.exp _)] using hd.const_mul _
  have hsum_deriv : HasDerivAt (posLargeApprox θ (n + 1))
      (∑ j ∈ Finset.range (n + 2),
        (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
          (TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1) / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1 - j)) *
          (-posAlpha θ j * Real.exp (-posAlpha θ j * x))) x := by
    have hfun : posLargeApprox θ (n + 1) = fun y ↦ ∑ j ∈ Finset.range (n + 2), term j y :=
      funext fun y ↦ posLargeApprox_def θ (n + 1) y
    rw [hfun]
    exact HasDerivAt.fun_sum hderiv_each
  have heq :
      (∑ j ∈ Finset.range (n + 2),
          (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
            (TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1) / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n + 1 - j)) *
            (-posAlpha θ j * Real.exp (-posAlpha θ j * x))) =
        θ * (1 - θ⁻¹ ^ (n + 1)) / (1 - θ⁻¹) * Real.exp (-θ * x) *
          posLargeApprox θ n (θ * x) := by
    rw [Finset.sum_range_succ']
    simp only [posAlpha_zero, neg_zero, zero_mul, mul_zero, add_zero,
      posLargeApprox_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hqint_ne : QAnalogue.qInt θ (k + 1) ≠ 0 :=
      (QCalculus.qInt_pos hθ0.le (Nat.succ_pos k)).ne'
    have hqfac_ne : QAnalogue.qFactorial θ k ≠ 0 := (QCalculus.qFactorial_pos hθ0.le k).ne'
    have hqp_ne : TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n - k) ≠ 0 :=
      (TauCeti.qPochhammer_pos (inv_lt_one_of_one_lt₀ hθ) (inv_pos.mpr hθ0).le
        (inv_lt_one_of_one_lt₀ hθ).le _).ne'
    have hexp_eq : Real.exp (-posAlpha θ (k + 1) * x) =
        Real.exp (-θ * x) * Real.exp (-posAlpha θ k * (θ * x)) := by
      rw [← Real.exp_add, posAlpha_succ]
      congr 1; ring
    rw [show n + 1 - (k + 1) = n - k by omega, hexp_eq, QAnalogue.qFactorial_succ,
      posAlpha_eq_mul_qInt, TauCeti.qPochhammer_succ, pow_succ (-1 : ℝ) k,
      pow_succ (1 - θ⁻¹) k, ← pow_succ' θ⁻¹ n]
    field_simp [h1q, hqfac_ne, hqint_ne, hqp_ne]
  rwa [heq] at hsum_deriv

private lemma continuous_posLargeApprox (θ : ℝ) (n : ℕ) :
    Continuous (posLargeApprox θ n) := by
  rw [show posLargeApprox θ n = fun x ↦ ∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
        (TauCeti.qPochhammer θ⁻¹ θ⁻¹ n / TauCeti.qPochhammer θ⁻¹ θ⁻¹ (n - j)) *
        Real.exp (-posAlpha θ j * x) from funext (posLargeApprox_def θ n)]
  continuity

lemma posLargeApprox_pos {θ : ℝ} (hθ : 1 < θ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < posLargeApprox θ n x := by
  induction n generalizing x with
  | zero => simp [posLargeApprox_def]
  | succ n ih =>
    have hθ0 : 0 < θ := zero_lt_one.trans hθ
    have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
    have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
    have hmono : StrictMonoOn (posLargeApprox θ (n + 1)) (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (continuous_posLargeApprox θ (n + 1)).continuousOn fun y hy ↦ ?_
      rw [interior_Ici] at hy
      rw [(hasDerivAt_posLargeApprox hθ n y).deriv]
      have hpos1 : 0 < θ * (1 - θ⁻¹ ^ (n + 1)) / (1 - θ⁻¹) :=
        div_pos (mul_pos hθ0 (sub_pos.mpr (pow_lt_one₀ hinv0.le hinv1 (Nat.succ_ne_zero n))))
          (sub_pos.mpr hinv1)
      exact mul_pos (mul_pos hpos1 (Real.exp_pos _)) (ih (mul_pos hθ0 hy))
    simpa only [posLargeApprox_zero_of_succ hθ n] using
      hmono (Set.mem_Ici.mpr le_rfl) hx.le hx

lemma posLargeS_nonneg {θ : ℝ} (hθ : 1 < θ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ posLargeS θ x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [posLargeS_zero hθ]
  · exact ge_of_tendsto (tendsto_posLargeApprox hθ hx)
      (Eventually.of_forall fun n ↦ (posLargeApprox_pos hθ n hpos).le)

lemma continuousOn_posLargeS {θ : ℝ} (hθ : 1 < θ) : ContinuousOn (posLargeS θ) (Set.Ici 0) := by
  rw [show posLargeS θ = fun x ↦ ∑' j : ℕ,
      (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
        Real.exp (-posAlpha θ j * x) from funext (posLargeS_def θ)]
  refine continuousOn_tsum (fun j ↦ (by continuity : Continuous _).continuousOn)
    (summable_posLargeS_bound hθ) fun j x hx ↦ norm_posLargeS_term_le hθ hx j

lemma hasDerivAt_posLargeS {θ : ℝ} (hθ : 1 < θ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (posLargeS θ)
      (θ / (1 - θ⁻¹) * Real.exp (-θ * x) * posLargeS θ (θ * x)) x := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have h1q : 1 - θ⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)).ne'
  let g : ℕ → ℝ → ℝ := fun j y ↦
    (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) * Real.exp (-posAlpha θ j * y)
  let g' : ℕ → ℝ → ℝ := fun j y ↦
    (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
      (-posAlpha θ j * Real.exp (-posAlpha θ j * y))
  let u : ℕ → ℝ := fun j ↦ match j with
    | 0 => 0
    | k + 1 => θ * (1 - θ⁻¹)⁻¹ * ((1 - θ⁻¹)⁻¹ ^ k / QAnalogue.qFactorial θ k)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_posLargeS_bound hθ).mul_left (θ * (1 - θ⁻¹)⁻¹)
  have hg : ∀ (j : ℕ) (y : ℝ), y ∈ Set.Ioi (0 : ℝ) → HasDerivAt (g j) (g' j y) y := by
    intro j y _
    have hd0 : HasDerivAt (fun t : ℝ ↦ -posAlpha θ j * t) (-posAlpha θ j) y := by
      simpa using (hasDerivAt_id y).const_mul (-posAlpha θ j)
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-posAlpha θ j * t))
        (Real.exp (-posAlpha θ j * y) * (-posAlpha θ j)) y :=
      (Real.hasDerivAt_exp (-posAlpha θ j * y)).comp y hd0
    simpa only [g, g', mul_comm (Real.exp _)] using hd.const_mul _
  have hg' : ∀ (j : ℕ) (y : ℝ), y ∈ Set.Ioi (0 : ℝ) → ‖g' j y‖ ≤ u j := by
    intro j y hy
    rcases j with _ | k
    · simp [g', u]
    · have hexp_le : Real.exp (-posAlpha θ (k + 1) * y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (posAlpha_nonneg hθ0.le (k + 1))) (Set.mem_Ioi.mp hy).le)
      have hfac_eq : posAlpha θ (k + 1) / QAnalogue.qFactorial θ (k + 1) =
          θ / QAnalogue.qFactorial θ k := by
        rw [posAlpha_eq_mul_qInt, QAnalogue.qFactorial_succ]
        have hqint_ne : QAnalogue.qInt θ (k + 1) ≠ 0 :=
          (QCalculus.qInt_pos hθ0.le (Nat.succ_pos k)).ne'
        field_simp [hqint_ne]
      dsimp only [g', u]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul,
        abs_pow, abs_of_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)),
        abs_of_pos (QCalculus.qFactorial_pos hθ0.le (k + 1)), abs_mul, abs_neg,
        abs_of_nonneg (posAlpha_nonneg hθ0.le (k + 1)), abs_of_pos (Real.exp_pos _)]
      have hden_nn : 0 ≤ 1 / ((1 - θ⁻¹) ^ (k + 1) * QAnalogue.qFactorial θ (k + 1)) :=
        div_nonneg zero_le_one (mul_nonneg
          (pow_nonneg (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)).le _)
          (QCalculus.qFactorial_pos hθ0.le (k + 1)).le)
      calc 1 / ((1 - θ⁻¹) ^ (k + 1) * QAnalogue.qFactorial θ (k + 1)) *
              (posAlpha θ (k + 1) * Real.exp (-posAlpha θ (k + 1) * y))
          ≤ 1 / ((1 - θ⁻¹) ^ (k + 1) * QAnalogue.qFactorial θ (k + 1)) *
              (posAlpha θ (k + 1) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (posAlpha_nonneg hθ0.le (k + 1))) hden_nn
        _ = (1 - θ⁻¹)⁻¹ ^ (k + 1) * (posAlpha θ (k + 1) / QAnalogue.qFactorial θ (k + 1)) := by
            rw [mul_one, div_eq_mul_inv, mul_inv, ← inv_pow, div_eq_mul_inv]; ring
        _ = θ * (1 - θ⁻¹)⁻¹ * ((1 - θ⁻¹)⁻¹ ^ k / QAnalogue.qFactorial θ k) := by
            rw [hfac_eq, pow_succ]; ring
  have hg0 : Summable fun j : ℕ ↦ g j 1 :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ norm_posLargeS_term_le hθ zero_le_one j) (summable_posLargeS_bound hθ)).of_norm
  have hts_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg'
    (Set.mem_Ioi.mpr zero_lt_one) hg0 hx
  have hs_g' : Summable fun j : ℕ ↦ g' j x :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ hg' j x hx) hu).of_norm
  have hsum_eq : (∑' j : ℕ, g' j x) =
      θ / (1 - θ⁻¹) * Real.exp (-θ * x) * posLargeS θ (θ * x) := by
    rw [hs_g'.tsum_eq_zero_add, show g' 0 x = 0 by simp [g'], zero_add, posLargeS_def,
      ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hqint_ne : QAnalogue.qInt θ (k + 1) ≠ 0 :=
      (QCalculus.qInt_pos hθ0.le (Nat.succ_pos k)).ne'
    have hqfac_ne : QAnalogue.qFactorial θ k ≠ 0 := (QCalculus.qFactorial_pos hθ0.le k).ne'
    have hexp_eq : Real.exp (-posAlpha θ (k + 1) * x) =
        Real.exp (-θ * x) * Real.exp (-posAlpha θ k * (θ * x)) := by
      rw [← Real.exp_add, posAlpha_succ]; congr 1; ring
    dsimp only [g']
    rw [hexp_eq, QAnalogue.qFactorial_succ, posAlpha_eq_mul_qInt, pow_succ (-1 : ℝ) k,
      pow_succ (1 - θ⁻¹) k]
    field_simp [h1q, hqfac_ne, hqint_ne]
  rw [show posLargeS θ = fun y ↦ ∑' j : ℕ, g j y from funext (posLargeS_def θ)]
  rwa [hsum_eq] at hts_deriv

lemma tendsto_posLargeS_atTop {θ : ℝ} (hθ : 1 < θ) :
    Tendsto (posLargeS θ) atTop (𝓝 1) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  let L : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 0
  have hL : (∑' j : ℕ, L j) = 1 := by
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [L, hj])]; simp [L]
  have ht :
      Tendsto (fun x : ℝ ↦ ∑' j : ℕ,
          (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
            Real.exp (-posAlpha θ j * x))
        atTop (𝓝 (∑' j : ℕ, L j)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_posLargeS_bound hθ)
      (fun j ↦ ?_) ?_
    · rcases j with _ | k
      · simp [L]
      · have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-posAlpha θ (k + 1) * x)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (posAlpha_pos hθ0 k))
              tendsto_id)
        simpa [L] using hexp.const_mul _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx j
      exact norm_posLargeS_term_le hθ hx j
  rw [show posLargeS θ = fun x ↦ ∑' j : ℕ,
      (-1 : ℝ) ^ j / ((1 - θ⁻¹) ^ j * QAnalogue.qFactorial θ j) *
        Real.exp (-posAlpha θ j * x) from funext (posLargeS_def θ)]
  rwa [hL] at ht

lemma monotoneOn_posLargeS {θ : ℝ} (hθ : 1 < θ) :
    MonotoneOn (posLargeS θ) (Set.Ici 0) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_posLargeS hθ)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rw [interior_Ici] at hy
    exact (hasDerivAt_posLargeS hθ hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hy
    rw [(hasDerivAt_posLargeS hθ hy).deriv]
    exact mul_nonneg (mul_nonneg (div_pos hθ0 (sub_pos.mpr hinv1)).le (Real.exp_pos _).le)
      (posLargeS_nonneg hθ (mul_pos hθ0 hy).le)

lemma posLargeS_pos {θ : ℝ} (hθ : 1 < θ) {x : ℝ} (hx : 0 < x) : 0 < posLargeS θ x := by
  by_contra hle
  push Not at hle
  have hsx0 : posLargeS θ x = 0 := le_antisymm hle (posLargeS_nonneg hθ hx.le)
  have hexpand : ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y → y < θ ^ k * x → posLargeS θ y = 0 := by
    intro k
    induction k with
    | zero =>
      intro y hy0 hyx
      rw [pow_zero, one_mul] at hyx
      have h1 := monotoneOn_posLargeS hθ (Set.mem_Ici.mpr le_rfl) hy0 hy0
      have h2 := monotoneOn_posLargeS hθ hy0 hx.le hyx.le
      rw [posLargeS_zero hθ] at h1
      rw [hsx0] at h2
      linarith
    | succ k ih =>
      intro y hy0 hyk
      rcases eq_or_lt_of_le hy0 with rfl | hypos
      · exact posLargeS_zero hθ
      · have hθ0 : 0 < θ := zero_lt_one.trans hθ
        let u : ℝ := y / θ
        have hu0 : 0 < u := div_pos hypos hθ0
        have huk : u < θ ^ k * x := by
          rw [div_lt_iff₀ hθ0]
          exact hyk.trans_eq (by rw [pow_succ]; ring)
        have hnhds : ∀ᶠ t in 𝓝 u, posLargeS θ t = 0 := by
          filter_upwards [(isOpen_Ioo.mem_nhds ⟨hu0, huk⟩)] with t ht
          exact ih t ht.1.le ht.2
        have hd0 : HasDerivAt (posLargeS θ) 0 u :=
          (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hnhds
        have hd1 := hasDerivAt_posLargeS hθ hu0
        have heq := hd0.unique hd1
        have hfac_ne : θ / (1 - θ⁻¹) * Real.exp (-θ * u) ≠ 0 :=
          mul_ne_zero (div_pos hθ0 (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ))).ne'
            (Real.exp_pos _).ne'
        rw [show θ * u = y by dsimp [u]; field_simp [hθ0.ne']] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left hfac_ne
  have hall0 : ∀ y : ℝ, 0 ≤ y → posLargeS θ y = 0 := fun y hy ↦ by
    have hpow : Tendsto (fun k : ℕ ↦ θ ^ k * x) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hθ).atTop_mul_const hx
    obtain ⟨k, hk⟩ := (hpow.eventually (eventually_gt_atTop y)).exists
    exact hexpand k y hy hk
  have hzero : Tendsto (posLargeS θ) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      exact (hall0 y hy).symm)
  exact zero_ne_one (tendsto_nhds_unique hzero (tendsto_posLargeS_atTop hθ))

/-- Lemma 3.11 (`thetage1_h_pos`), continuity: for $\theta > 1$ and $\xi > 0$,
$h_{\theta, \xi}$ is continuous on $\mathbb{R}$. -/
theorem continuous_hPosLarge {θ ξ : ℝ} (hθ : 1 < θ) (hξ : 0 < ξ) :
    Continuous (hPosLarge θ ξ) := by
  let c : ℝ := (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re
  have hIic : ContinuousOn (hPosLarge θ ξ) (Set.Iic 0) := by
    have heq : Set.EqOn (hPosLarge θ ξ) (fun y ↦ c * posLargeS θ (-y)) (Set.Iic 0) :=
      fun y hy ↦ hPosLarge_of_nonpos_eq_posLargeS hθ hξ hy
    refine (continuousOn_const.mul ((continuousOn_posLargeS hθ).comp continuous_neg.continuousOn
      fun y hy ↦ by simpa [Set.mem_Iic] using hy)).congr heq
  have hIci : ContinuousOn (hPosLarge θ ξ) (Set.Ici 0) := by
    have heq : Set.EqOn (hPosLarge θ ξ) (fun _ ↦ 0) (Set.Ici 0) := fun y hy ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hpos
      · exact hPosLarge_zero hθ hξ
      · exact hPosLarge_of_pos θ ξ hpos
    exact continuousOn_const.congr heq
  have hunion : ContinuousOn (hPosLarge θ ξ) (Set.Iic 0 ∪ Set.Ici 0) :=
    hIic.union_of_isClosed hIci isClosed_Iic isClosed_Ici
  rw [show (Set.Iic (0 : ℝ) ∪ Set.Ici 0) = Set.univ from by
    ext y; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true];
    exact le_total y 0] at hunion
  exact continuousOn_univ.mp hunion

/-- Lemma 3.11 (`thetage1_h_pos`), nonnegativity: for $\theta > 1$ and $\xi \in (0, 1]$,
$h_{\theta, \xi}(y) \ge 0$ for all $y \in \mathbb{R}$. -/
theorem hPosLarge_nonneg {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (y : ℝ) :
    0 ≤ hPosLarge θ ξ y := by
  by_cases hy : 0 < y
  · simp [hy]
  · have hy' : y ≤ 0 := le_of_not_gt hy
    rw [hPosLarge_of_nonpos_eq_posLargeS hθ hξ0 hy']
    have harg : 0 ≤ (1 - ξ) / ((1 - θ⁻¹) * ξ) :=
      div_nonneg (sub_nonneg.mpr hξ1)
        (mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)) hξ0).le
    exact mul_nonneg (qExp_pos_of_gt_one_of_nonneg hθ harg).le
      (posLargeS_nonneg hθ (neg_nonneg.mpr hy'))

/-- Lemma 3.11 (`thetage1_h_pos`), strict positivity on $(-\infty, 0)$: for $\theta > 1$ and
$\xi \in (0, 1]$, $h_{\theta, \xi}(y) > 0$ for all $y < 0$. -/
theorem hPosLarge_pos_of_neg {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) {y : ℝ}
    (hy : y < 0) : 0 < hPosLarge θ ξ y := by
  rw [hPosLarge_of_nonpos_eq_posLargeS hθ hξ0 hy.le]
  have harg : 0 ≤ (1 - ξ) / ((1 - θ⁻¹) * ξ) :=
    div_nonneg (sub_nonneg.mpr hξ1)
      (mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hθ)) hξ0).le
  exact mul_pos (qExp_pos_of_gt_one_of_nonneg hθ harg) (posLargeS_pos hθ (neg_pos.mpr hy))

lemma hPosLarge_eq_zero_of_nonneg {θ ξ y : ℝ} (hθ : 1 < θ) (hξ : 0 < ξ) (hy : 0 ≤ y) :
    hPosLarge θ ξ y = 0 := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · exact hPosLarge_zero hθ hξ
  · exact hPosLarge_of_pos θ ξ hpos

/-! ### 4. Lemma 3.12 (`gf_pos_theta_ge1`) and Lemma 3.13 (`asymptotic_theta_ge1_neg_y`) -/

/-- Numerator function $f(z) = (\lambda^{-1} - z) \ell(z) v_y(z)$ analytic on
$|z| < \theta / \lambda$ when $\theta > 1$, $\xi > 0$, and $y \le 0$. -/
noncomputable def posLargeF (θ ξ y : ℝ) (z : ℂ) : ℂ :=
  posLargeV θ ξ y z * (((1 - θ⁻¹) * ξ : ℝ) : ℂ)⁻¹ *
    (TauCeti.qPochhammerInf
      ((ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ))
      ((θ⁻¹ : ℝ) : ℂ))⁻¹

lemma posLargeF_def (θ ξ y : ℝ) (z : ℂ) :
    posLargeF θ ξ y z =
      posLargeV θ ξ y z * (((1 - θ⁻¹) * ξ : ℝ) : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf
          ((ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ))
          ((θ⁻¹ : ℝ) : ℂ))⁻¹ := by
  unfold posLargeF; rfl

private lemma qPochhammerInf_shifted_ne_zero_of_ball {θ ξ : ℝ} (hθ : 1 < θ) (hξ : 0 < ξ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (θ / ((1 - θ⁻¹) * ξ))) :
    TauCeti.qPochhammerInf
      ((ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ))
      ((θ⁻¹ : ℝ) : ℂ) ≠ 0 := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hqC : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  rw [Metric.mem_ball, dist_zero_right] at hz
  have harg : ‖(ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hξ.le,
      show 1 - ((θ⁻¹ : ℝ) : ℂ) = ((1 - θ⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hinv1).le,
      Real.norm_of_nonneg hinv0.le]
    have hcoeff : 0 < ξ * (1 - θ⁻¹) * θ⁻¹ := mul_pos (mul_pos hξ (sub_pos.mpr hinv1)) hinv0
    calc ξ * ‖z‖ * (1 - θ⁻¹) * θ⁻¹
        = (ξ * (1 - θ⁻¹) * θ⁻¹) * ‖z‖ := by ring
      _ < (ξ * (1 - θ⁻¹) * θ⁻¹) * (θ / ((1 - θ⁻¹) * ξ)) :=
          mul_lt_mul_of_pos_left hz hcoeff
      _ = 1 := by field_simp [hθ0.ne', hξ.ne', (sub_pos.mpr hinv1).ne']
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqC harg

theorem analyticOnNhd_posLargeF {θ ξ y : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hy : y ≤ 0) :
    AnalyticOnNhd ℂ (posLargeF θ ξ y) (Metric.ball 0 (θ / ((1 - θ⁻¹) * ξ))) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hqC : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  have hV_diff := differentiable_posLargeV hθ hξ0.le hξ1 hy
  have hP_diff : Differentiable ℂ fun z : ℂ ↦
      TauCeti.qPochhammerInf
        ((ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ))
        ((θ⁻¹ : ℝ) : ℂ) :=
    (TauCeti.differentiable_qPochhammerInf_left hqC).comp
      (((differentiable_id.const_mul (ξ : ℂ)).mul_const _).mul_const _)
  intro z hz
  rw [show posLargeF θ ξ y = fun w ↦
      posLargeV θ ξ y w * (((1 - θ⁻¹) * ξ : ℝ) : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf
          ((ξ : ℂ) * w * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ))
          ((θ⁻¹ : ℝ) : ℂ))⁻¹ from funext (posLargeF_def θ ξ y)]
  exact ((hV_diff.analyticAt z).mul analyticAt_const).mul
    ((hP_diff.analyticAt z).inv (qPochhammerInf_shifted_ne_zero_of_ball hθ hξ0 hz))

private lemma qExp_neg_mul_factor {θ ξ : ℝ} (hθ : 1 < θ) (hξ : ξ ≠ 0) (z : ℂ) :
    qExp θ (-(ξ : ℂ) * z) =
      (((1 - θ⁻¹) * ξ : ℝ) : ℂ) * (((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) - z) *
        TauCeti.qPochhammerInf
          ((ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ))
          ((θ⁻¹ : ℝ) : ℂ) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hqC : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  rw [qExp_of_gt_one hθ,
    show -(-(ξ : ℂ) * z) * (1 - ((θ⁻¹ : ℝ) : ℂ)) =
      (ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) by ring,
    TauCeti.qPochhammerInf_eq_mul_shift hqC ((ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)))]
  congr 1
  have hlam : (((1 - θ⁻¹) * ξ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (sub_pos.mpr hinv1).ne' hξ)
  conv_rhs => rw [Complex.ofReal_inv, mul_sub, mul_inv_cancel₀ hlam]
  push_cast
  ring

/-- Lemma 3.12 (`gf_pos_theta_ge1`): for $\theta > 1$, $\xi \in (0, 1]$, $y \le 0$ (in particular
$y < 0$), and $|z| < \lambda^{-1} = ((1 - \theta^{-1})\xi)^{-1}$,
$\hat{P}_{\xi, y, \theta}(z) = \frac{f(z)}{\lambda^{-1} - z}$. -/
theorem gf_pos_theta_ge1 {θ ξ y : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hy : y ≤ 0) {z : ℂ} (hz : ‖z‖ < ((1 - θ⁻¹) * ξ)⁻¹) :
    Summable (fun n : ℕ ↦ ‖(persistenceProbStarted ξ θ y n : ℂ) * z ^ n‖) ∧
      persistenceGF ξ θ y z =
        posLargeF θ ξ y z / (((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) - z) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hlam : 0 < (1 - θ⁻¹) * ξ := mul_pos (sub_pos.mpr hinv1) hξ0
  have h2 : ‖-(ξ : ℂ) * z‖ < (1 - θ⁻¹)⁻¹ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hξ0.le]
    have h1 := mul_lt_mul_of_pos_left hz hξ0
    rwa [mul_inv, mul_comm (1 - θ⁻¹)⁻¹ ξ⁻¹, ← mul_assoc, mul_inv_cancel₀ hξ0.ne', one_mul] at h1
  obtain ⟨hsumm, _, hgf⟩ := persistenceGF_of_nonpos_of_gt_one hθ hξ0.le hξ1 hy h2
  refine ⟨hsumm, ?_⟩
  have hqC_ne : qExp θ (-(ξ : ℂ) * z) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (qExp_eq_zero_iff_of_gt_one hθ _).mp h0
    have hnorm : (1 - θ⁻¹)⁻¹ ≤ ‖-(ξ : ℂ) * z‖ := by
      rw [hn, norm_neg, norm_inv, norm_mul, norm_pow,
        show 1 - ((θ⁻¹ : ℝ) : ℂ) = ((1 - θ⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hinv1).le,
        Real.norm_of_nonneg (inv_pos.mpr hθ0).le]
      exact inv_anti₀ (mul_pos (sub_pos.mpr hinv1) (pow_pos (inv_pos.mpr hθ0) n))
        (mul_le_of_le_one_right (sub_pos.mpr hinv1).le
          (pow_le_one₀ (inv_pos.mpr hθ0).le hinv1.le))
    linarith
  have hsub_ne : (((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) - z) ≠ 0 := fun h0 ↦ by
    have hz_eq : z = ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) := (sub_eq_zero.mp h0).symm
    rw [hz_eq, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hlam).le] at hz
    exact lt_irrefl _ hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (θ / ((1 - θ⁻¹) * ξ)) := by
    rw [Metric.mem_ball, dist_zero_right]
    refine hz.trans ?_
    rw [inv_eq_one_div]
    exact div_lt_div_of_pos_right hθ hlam
  have hP_ne := qPochhammerInf_shifted_ne_zero_of_ball hθ hξ0 hz_ball
  rw [hgf, div_mul_eq_mul_div, ← posLargeV_def, posLargeF_def, qExp_neg_mul_factor hθ hξ0.ne' z]
  have hlamC : (((1 - θ⁻¹) * ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  field_simp [hqC_ne, hsub_ne, hP_ne, hlamC]

private lemma posLarge_params {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) :
    0 < θ⁻¹ ∧ θ⁻¹ < 1 ∧ 0 < (1 - θ⁻¹) * ξ ∧ 0 < TauCeti.qPochhammerInf θ⁻¹ θ⁻¹ ∧
      0 < (((1 - θ⁻¹) * ξ) * TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hlam : 0 < (1 - θ⁻¹) * ξ := mul_pos (sub_pos.mpr hinv1) hξ0
  have hQ : 0 < TauCeti.qPochhammerInf θ⁻¹ θ⁻¹ :=
    qPochhammerInf_pos_of_lt_one hinv1 hinv0.le hinv1
  exact ⟨hinv0, hinv1, hlam, hQ, inv_pos.mpr (mul_pos hlam hQ)⟩

lemma posLargeF_at_pole {θ ξ y : ℝ} (hθ : 1 < θ) (hξ : 0 < ξ) (hy : y ≤ 0) :
    posLargeF θ ξ y ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) =
      (((((1 - θ⁻¹) * ξ) * TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ * hPosLarge θ ξ y : ℝ) : ℂ) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  obtain ⟨hinv0, hinv1, _, _, _⟩ := posLarge_params hθ hξ
  have hV_im : (posLargeV θ ξ y ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ)).im = 0 :=
    posLargeV_real_im_zero hθ0 ξ y _
  have hV_eq : posLargeV θ ξ y ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) = (hPosLarge θ ξ y : ℂ) := by
    rw [hPosLarge_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy)),
      ← ofReal_inv_lam]
    exact Complex.ext rfl hV_im
  have harg : (ξ : ℂ) * ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) *
      (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) = ((θ⁻¹ : ℝ) : ℂ) := by
    have hargR : ξ * ((1 - θ⁻¹) * ξ)⁻¹ * (1 - θ⁻¹) * θ⁻¹ = θ⁻¹ := by
      field_simp [hξ.ne', hθ0.ne', sub_ne_zero.mpr hθ.ne']
    exact_mod_cast hargR
  rw [posLargeF_def, hV_eq, harg,
    qPochhammerInf_ofReal' (by rw [abs_of_pos hinv0]; exact hinv1)]
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  simp only [mul_inv]; ring

lemma posLargeF_at_pole_ne_zero {θ ξ y : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hy : y < 0) :
    posLargeF θ ξ y ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
  rw [posLargeF_at_pole hθ hξ0 hy.le, Complex.ofReal_ne_zero]
  obtain ⟨_, _, _, _, hc⟩ := posLarge_params hθ hξ0
  exact mul_ne_zero hc.ne' (hPosLarge_pos_of_neg hθ hξ0 hξ1 hy).ne'

/-- Lemma 3.13 (`asymptotic_theta_ge1_neg_y`), unified limit for all $y \in \mathbb{R}$:
for $\theta > 1$, $\xi \in (0, 1]$, and $\lambda = (1 - \theta^{-1})\xi$,
$\frac{p_n^{\xi, y}(\theta)}{(\lambda(\theta^{-1};\theta^{-1})_\infty)^{-1} \lambda^{n+1}} \to
h_{\theta, \xi}(y)$. -/
theorem tendsto_persistenceProbStarted_div_of_gt_one {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (y : ℝ) :
    Tendsto (fun n : ℕ ↦
        persistenceProbStarted ξ θ y n /
          ((((1 - θ⁻¹) * ξ) * TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ *
            ((1 - θ⁻¹) * ξ) ^ (n + 1)))
      atTop (𝓝 (hPosLarge θ ξ y)) := by
  obtain ⟨_, _, hlam, hQ, hc⟩ := posLarge_params hθ hξ0
  rcases le_or_gt y 0 with hy | hy
  · have hz₀ : 0 < ((1 - θ⁻¹) * ξ)⁻¹ := inv_pos.mpr hlam
    have hz₀₁ : ((1 - θ⁻¹) * ξ)⁻¹ < θ / ((1 - θ⁻¹) * ξ) := by
      rw [inv_eq_one_div]; exact div_lt_div_of_pos_right hθ hlam
    have hmul := tendsto_real_mul_pow_of_powerSeries_simple_pole hz₀ hz₀₁
      (analyticOnNhd_posLargeF hθ hξ0 hξ1 hy) (posLargeF_at_pole hθ hξ0 hy)
      fun z hz ↦ by
        obtain ⟨hsumm, hgf⟩ := gf_pos_theta_ge1 hθ hξ0 hξ1 hy hz
        rw [← hgf, persistenceGF_def]
        exact hsumm.of_norm.hasSum
    have hlim_eq :
        ((((1 - θ⁻¹) * ξ) * TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ * hPosLarge θ ξ y) /
            ((1 - θ⁻¹) * ξ)⁻¹ * TauCeti.qPochhammerInf θ⁻¹ θ⁻¹ =
          hPosLarge θ ξ y := by
      field_simp [hlam.ne', hQ.ne']
    have hres := hmul.mul_const (TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)
    rw [hlim_eq] at hres
    refine hres.congr fun n ↦ ?_
    rw [inv_pow, pow_succ]
    field_simp [hlam.ne', hQ.ne']
  · rw [hPosLarge_of_pos θ ξ hy]
    exact tendsto_persistenceProbStarted_div_of_gt_one_nonneg hθ hξ0 hξ1 hy.le hc

/-- Lemma 3.13 (`asymptotic_theta_ge1_neg_y`), asymptotic equivalence for $y < 0$:
$p_n^{\xi, y}(\theta) \sim \frac{1}{\lambda(\theta^{-1};\theta^{-1})_\infty}
h_{\theta, \xi}(y) \lambda^{n+1}$ as $n \to \infty$. -/
theorem asymptotic_theta_ge1_neg_y {θ ξ y : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hy : y < 0) :
    (fun n : ℕ ↦ persistenceProbStarted ξ θ y n) ~[atTop]
      fun n : ℕ ↦
        (((1 - θ⁻¹) * ξ) * TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ * hPosLarge θ ξ y *
          ((1 - θ⁻¹) * ξ) ^ (n + 1) := by
  have hh := hPosLarge_pos_of_neg hθ hξ0 hξ1 hy
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hdiv := (tendsto_persistenceProbStarted_div_of_gt_one hθ hξ0 hξ1 y).div_const
    (hPosLarge θ ξ y)
  rw [div_self hh.ne'] at hdiv
  refine hdiv.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_div]
  congr 1
  ring

/-! ### 5. Unconditional persistence asymptotics (`[AR]` Thm 1(a), Eq (5)) and Theorem 1.1(ii) -/

private noncomputable def posLargeUncondF (θ ξ : ℝ) (z : ℂ) : ℂ :=
  qExp θ ((1 - (ξ : ℂ)) * z) * (((1 - θ⁻¹) * ξ : ℝ) : ℂ)⁻¹ *
    (TauCeti.qPochhammerInf
      ((ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ))
      ((θ⁻¹ : ℝ) : ℂ))⁻¹

private lemma analyticOnNhd_posLargeUncondF {θ ξ : ℝ} (hθ : 1 < θ) (hξ : 0 < ξ) :
    AnalyticOnNhd ℂ (posLargeUncondF θ ξ) (Metric.ball 0 (θ / ((1 - θ⁻¹) * ξ))) := by
  have hinv0 : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  have hinv1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  have hqC : ‖((θ⁻¹ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv0.le]; exact hinv1
  have hq_diff : Differentiable ℂ fun z : ℂ ↦ qExp θ ((1 - (ξ : ℂ)) * z) :=
    (differentiable_qExp_of_gt_one hθ).comp (differentiable_id.const_mul _)
  have hP_diff : Differentiable ℂ fun z : ℂ ↦
      TauCeti.qPochhammerInf
        ((ξ : ℂ) * z * (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ))
        ((θ⁻¹ : ℝ) : ℂ) :=
    (TauCeti.differentiable_qPochhammerInf_left hqC).comp
      (((differentiable_id.const_mul (ξ : ℂ)).mul_const _).mul_const _)
  intro z hz
  exact ((hq_diff.analyticAt z).mul analyticAt_const).mul
    ((hP_diff.analyticAt z).inv (qPochhammerInf_shifted_ne_zero_of_ball hθ hξ hz))

/-- Direct proof of the unconditional persistence asymptotics (`[AR]` Theorem 1(a) and
Equation (5)) for $\theta > 1$ and $\xi \in (0, 1]$: with $\lambda = (1 - \theta^{-1})\xi$ and
$c_2(\theta, \xi) = \frac{e_\theta((1-\xi)/\lambda)}{(\theta^{-1};\theta^{-1})_\infty} > 0$,
$p_n^\xi(\theta) / (c_2(\theta, \xi) \lambda^{n+1}) \to 1$. -/
theorem tendsto_persistenceProb_div_of_gt_one {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    0 < (TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ *
        (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re ∧
      Tendsto (fun n : ℕ ↦
          persistenceProb ξ θ n /
            (((TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ *
              (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re) *
              ((1 - θ⁻¹) * ξ) ^ (n + 1)))
        atTop (𝓝 1) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  obtain ⟨hinv0, hinv1, hlam, hQ, hc⟩ := posLarge_params hθ hξ0
  have hE : 0 < (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re :=
    qExp_pos_of_gt_one_of_nonneg hθ (div_nonneg (sub_nonneg.mpr hξ1) hlam.le)
  have hc₂ : 0 < (TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ *
      (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re :=
    mul_pos (inv_pos.mpr hQ) hE
  refine ⟨hc₂, ?_⟩
  have hz₀ : 0 < ((1 - θ⁻¹) * ξ)⁻¹ := inv_pos.mpr hlam
  have hz₀₁ : ((1 - θ⁻¹) * ξ)⁻¹ < θ / ((1 - θ⁻¹) * ξ) := by
    rw [inv_eq_one_div]; exact div_lt_div_of_pos_right hθ hlam
  let L : ℝ := (((1 - θ⁻¹) * ξ) * TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ *
    (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re
  have hfz₀ : posLargeUncondF θ ξ ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) = (L : ℂ) := by
    have harg1 : (1 - (ξ : ℂ)) * ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) =
        (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ) := by
      push_cast; ring
    have hq_eq : qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ) =
        ((qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl (qExp_real_im_zero hθ0 _)
    have harg2 : (ξ : ℂ) * ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) *
        (1 - ((θ⁻¹ : ℝ) : ℂ)) * ((θ⁻¹ : ℝ) : ℂ) = ((θ⁻¹ : ℝ) : ℂ) := by
      have harg2R : ξ * ((1 - θ⁻¹) * ξ)⁻¹ * (1 - θ⁻¹) * θ⁻¹ = θ⁻¹ := by
        field_simp [hξ0.ne', hθ0.ne', sub_ne_zero.mpr hθ.ne']
      exact_mod_cast harg2R
    rw [posLargeUncondF, harg1, hq_eq, harg2,
      qPochhammerInf_ofReal' (by rw [abs_of_pos hinv0]; exact hinv1)]
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    dsimp only [L]
    simp only [mul_inv]; ring
  have hsum : ∀ z : ℂ, ‖z‖ < ((1 - θ⁻¹) * ξ)⁻¹ →
      Summable (fun n : ℕ ↦ (persistenceProb ξ θ n : ℂ) * z ^ n) ∧
        1 + z * (∑' n : ℕ, (persistenceProb ξ θ n : ℂ) * z ^ n) =
          posLargeUncondF θ ξ z / (((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) - z) := by
    intro z hz
    have hz' : ‖z‖ < (ξ * (1 - θ⁻¹))⁻¹ := by rwa [mul_comm]
    obtain ⟨hs_norm, hgf⟩ := persistenceGFUncond_eq_of_gt_one hθ hξ0 hξ1 hz'
    rw [persistenceGFUncond_def] at hgf
    refine ⟨hs_norm.of_norm, ?_⟩
    have hsub_ne : (((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) - z) ≠ 0 := fun h0 ↦ by
      have heq : z = ((((1 - θ⁻¹) * ξ)⁻¹ : ℝ) : ℂ) := (sub_eq_zero.mp h0).symm
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hz₀.le] at hz
      exact lt_irrefl _ hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (θ / ((1 - θ⁻¹) * ξ)) := by
      rw [Metric.mem_ball, dist_zero_right]; exact hz.trans hz₀₁
    have hP_ne := qPochhammerInf_shifted_ne_zero_of_ball hθ hξ0 hz_ball
    have hlamC : (((1 - θ⁻¹) * ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hq_ne : qExp θ (-(ξ : ℂ) * z) ≠ 0 := by
      rw [qExp_neg_mul_factor hθ hξ0.ne' z]
      exact mul_ne_zero (mul_ne_zero hlamC hsub_ne) hP_ne
    rw [hgf, posLargeUncondF, qExp_neg_mul_factor hθ hξ0.ne' z]
    field_simp [hq_ne, hsub_ne, hP_ne, hlamC]
  have hlim := tendsto_real_mul_pow_of_shifted_powerSeries_simple_pole hz₀ hz₀₁
    (analyticOnNhd_posLargeUncondF hθ hξ0) hfz₀ hsum
  have hlim_pos : 0 < L / (((1 - θ⁻¹) * ξ)⁻¹) ^ 2 := div_pos (mul_pos hc hE) (sq_pos_of_pos hz₀)
  have hdiv := hlim.div_const (L / (((1 - θ⁻¹) * ξ)⁻¹) ^ 2)
  rw [div_self hlim_pos.ne'] at hdiv
  refine hdiv.congr fun n ↦ ?_
  dsimp only [L]
  rw [inv_pow, pow_succ]
  set E : ℝ := (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re
  set Q : ℝ := TauCeti.qPochhammerInf θ⁻¹ θ⁻¹
  set lam : ℝ := (1 - θ⁻¹) * ξ
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hQ_ne : Q ≠ 0 := hQ.ne'
  have hE_ne : E ≠ 0 := hE.ne'
  field_simp [hlam_ne, hQ_ne, hE_ne]
  simp only [pow_succ]; ring

/-- Asymptotic equivalence form of the unconditional persistence asymptotics for $\theta > 1$ and
$\xi \in (0, 1]$ (`[AR]` Theorem 1(a) and Equation (5)). -/
theorem isEquivalent_persistenceProb_of_gt_one {θ ξ : ℝ} (hθ : 1 < θ)
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    (fun n : ℕ ↦ persistenceProb ξ θ n) ~[atTop]
      fun n : ℕ ↦
        ((TauCeti.qPochhammerInf θ⁻¹ θ⁻¹)⁻¹ *
          (qExp θ (((1 - ξ) / ((1 - θ⁻¹) * ξ) : ℝ) : ℂ)).re) *
          ((1 - θ⁻¹) * ξ) ^ (n + 1) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_persistenceProb_div_of_gt_one hθ hξ0 hξ1).2

/-- Right eigenfunction equation $\lambda h_{\theta, \xi}(x) = \int_{\{y > \theta x\}}
h_{\theta, \xi}(y) \phi_\xi(y)\, \mathrm{d}y$ for $\theta > 1$, $\xi \in (0, 1]$, and
$\lambda = (1 - \theta^{-1})\xi$. -/
theorem isRightEigenfunction_hPosLarge {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    IsRightEigenfunction θ ξ ((1 - θ⁻¹) * ξ) (hPosLarge θ ξ) := by
  obtain ⟨_, _, hlam, _, hc⟩ := posLarge_params hθ hξ0
  obtain ⟨hc₂, h2⟩ := tendsto_persistenceProb_div_of_gt_one hθ hξ0 hξ1
  exact isRightEigenfunction_of_persistence_asymptotics hξ0.le hξ1 hlam hc hc₂
    (tendsto_persistenceProbStarted_div_of_gt_one hθ hξ0 hξ1) h2

/-- The reduced Doob $h$-transform transition kernel $p'$ restricted to $\Omega = (-\infty, 0)$
is a Markov kernel for $\theta > 1$ and $\xi \in (0, 1]$. -/
theorem isMarkovKernel_reducedLimKernelOn_posLarge {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ 1) :
    IsMarkovKernel
      (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
        ((1 - θ⁻¹) * ξ)) := by
  obtain ⟨_, _, hlam, _, hc⟩ := posLarge_params hθ hξ0
  obtain ⟨hc₂, h2⟩ := tendsto_persistenceProb_div_of_gt_one hθ hξ0 hξ1
  exact isMarkovKernel_reducedLimKernelOn_of_persistence_asymptotics measurableSet_Iio
    hξ0.le hξ1 (continuous_hPosLarge hθ hξ0) (hPosLarge_nonneg hθ hξ0 hξ1) hlam hc hc₂
    (fun _ hx ↦ hPosLarge_pos_of_neg hθ hξ0 hξ1 hx)
    (fun x hx ↦ hPosLarge_eq_zero_of_nonneg hθ hξ0 (not_lt.mp (by simpa using hx)))
    (tendsto_persistenceProbStarted_div_of_gt_one hθ hξ0 hξ1) h2

/-- Theorem 1.1(ii) (`maintheorem`): for $\theta > 1$, $\xi \in (0, 1]$, and
$\Omega = (-\infty, 0)$, the conditioned Markov chain $(M_k)_{k \ge 1}$ under
$\mathbb{P}_y(\cdot \mid \Omega_n)$ converges in finite-dimensional distributions to the
time-homogeneous Doob $h$-transform Markov chain on $(-\infty, 0)$ with eigenfunction
$h_{\theta, \xi}$ and eigenvalue $\lambda = (1 - \theta^{-1})\xi$. -/
theorem theorem1_1_ii {θ ξ : ℝ} (hθ : 1 < θ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    @HasLimitingCondChain (Set.Iio 0) θ ξ
      (reducedLimKernelOn (Set.Iio 0) measurableSet_Iio θ ξ (hPosLarge θ ξ)
        ((1 - θ⁻¹) * ξ))
      (isMarkovKernel_reducedLimKernelOn_posLarge hθ hξ0 hξ1) := by
  obtain ⟨_, _, hlam, _, hc⟩ := posLarge_params hθ hξ0
  obtain ⟨hc₂, h2⟩ := tendsto_persistenceProb_div_of_gt_one hθ hξ0 hξ1
  exact hasLimitingCondChain_of_persistence_asymptotics measurableSet_Iio
    hξ0.le hξ1 (continuous_hPosLarge hθ hξ0) (hPosLarge_nonneg hθ hξ0 hξ1) hlam hc hc₂
    (Or.inr ⟨hθ, rfl⟩)
    (fun _ hx ↦ hPosLarge_pos_of_neg hθ hξ0 hξ1 hx)
    (fun x hx ↦ hPosLarge_eq_zero_of_nonneg hθ hξ0 (not_lt.mp (by simpa using hx)))
    (tendsto_persistenceProbStarted_div_of_gt_one hθ hξ0 hξ1) h2

end Papers.arxiv_2609_08794
