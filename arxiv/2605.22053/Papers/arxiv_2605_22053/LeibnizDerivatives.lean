module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Stacked
   Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability", arXiv:2605.22053
   (v1), https://arxiv.org/abs/2605.22053. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22053.AppendixDerivatives

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Modified Bessel Growth Bounds and Leibniz Differentiation of the Block Outage Integral

Establishes uniform modified Bessel function bounds
$|I_1(\kappa)| \le I_0(\kappa) \le \mathrm{e}^{|\kappa|}$, Marcum kernel bounds
$\exp(-(a^2 + b^2)/2) I_0(a b) \le 1$ and $|\exp(-(a^2 + b^2)/2) I_1(a b)| \le 1$, and Gaussian
domination on $(0, \infty)$ to prove Leibniz differentiation under the integral sign for the
single-block outage integral $J_b(\tilde{\sigma}^2, |\delta|)$ with respect to both
$\tilde{\sigma}^2$ and $|\delta|$ (Appendix A, Eqs. (31) and (32)):

1. **Uniform modified Bessel and Marcum kernel bounds**:
   proves $|I_1(\kappa)| \le I_0(\kappa)$, $|I_1(\kappa) / I_0(\kappa)| \le 1$,
   $I_0(\kappa) \le \mathrm{e}^{|\kappa|}$, $\exp(-(a^2 + b^2)/2) I_0(a b) \le 1$, and
   $|\exp(-(a^2 + b^2)/2) I_1(a b)| \le 1$ for all real arguments.
2. **Leibniz differentiation under the integral sign on $(0, \infty)$**:
   defines the partial-derivative integrals `blockOutageDerivSigma`
   ($\partial J_b / \partial \tilde{\sigma}^2$) and `blockOutageDerivDelta`
   ($\partial J_b / \partial |\delta|$) and proves joint Fréchet differentiability
   `hasFDerivAt_blockOutageIntegral` and the partial derivative theorems
   `hasDerivAt_blockOutageIntegral_sigmaTildeSq` and `hasDerivAt_blockOutageIntegral_absDelta`.

## Main declarations

* `Papers.«arxiv-2605.22053».abs_besselI_one_le_besselI_zero`,
  `Papers.«arxiv-2605.22053».abs_besselI_one_div_besselI_zero_le_one`,
  `Papers.«arxiv-2605.22053».besselI_zero_le_exp_abs`,
  `Papers.«arxiv-2605.22053».exp_neg_quad_mul_besselI_zero_le_one`,
  `Papers.«arxiv-2605.22053».abs_exp_neg_quad_mul_besselI_one_le_one`.
* `Papers.«arxiv-2605.22053».blockOutageDerivSigma`,
  `Papers.«arxiv-2605.22053».blockOutageDerivDelta`,
  `Papers.«arxiv-2605.22053».integrableOn_blockOutageIntegrandDerivDelta`,
  `Papers.«arxiv-2605.22053».hasFDerivAt_blockOutageIntegral`,
  `Papers.«arxiv-2605.22053».hasDerivAt_blockOutageIntegral_sigmaTildeSq`,
  `Papers.«arxiv-2605.22053».hasDerivAt_blockOutageIntegral_absDelta`.

## Source correspondence

* `FAS_SIM_SPL.tex` (`arXiv:2605.22053v1`, Appendix A):
  - `\label{Prop1proof}`, Eq. (20) (`\label{eq:Jb_sigma}`), Eq. (22) (`\label{eq:dPout_dsigma}`),
    and Eq. (31):
    `abs_besselI_one_le_besselI_zero`, `besselI_zero_le_exp_abs`,
    `exp_neg_quad_mul_besselI_zero_le_one`, `abs_exp_neg_quad_mul_besselI_one_le_one`,
    `blockOutageDerivSigma`, `hasFDerivAt_blockOutageIntegral`,
    `hasDerivAt_blockOutageIntegral_sigmaTildeSq`.
  - Eq. (32) (`\label{eq:A_dPout_ddelta}`):
    `abs_besselI_one_div_besselI_zero_le_one`, `blockOutageDerivDelta`,
    `integrableOn_blockOutageIntegrandDerivDelta`,
    `hasDerivAt_blockOutageIntegral_absDelta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_22053

open MeasureTheory ProbabilityTheory Filter Set Complex Matrix
open scoped BigOperators Matrix ComplexOrder Real Topology

/-! ### 1. Modified Bessel bounds and Leibniz differentiation under the integral sign -/

section LeibnizBlockOutageIntegral

/-- For all $\kappa \in \mathbb{R}$, $|I_1(\kappa)| \le I_0(\kappa)$. -/
theorem abs_besselI_one_le_besselI_zero (κ : ℝ) :
    |Real.besselI 1 κ| ≤ Real.besselI 0 κ := by
  have h0 := Real.integral_exp_mul_cos_mul_cos κ 0
  have h1 := Real.integral_exp_mul_cos_mul_cos κ 1
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul] at h0 h1
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint0 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)).intervalIntegrable _ _
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ) * Real.cos θ) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦
      Real.exp (κ * Real.cos θ) * Real.cos θ).intervalIntegrable _ _
  have hub : 2 * Real.pi * Real.besselI 1 κ ≤ 2 * Real.pi * Real.besselI 0 κ := by
    rw [← h0, ← h1]
    refine intervalIntegral.integral_mono_on h_le hint1 hint0 fun θ _ ↦ ?_
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one θ)
  have hlb : -(2 * Real.pi * Real.besselI 0 κ) ≤ 2 * Real.pi * Real.besselI 1 κ := by
    rw [← h0, ← h1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on h_le hint0.neg hint1 fun θ _ ↦ ?_
    nlinarith [Real.neg_one_le_cos θ, Real.exp_pos (κ * Real.cos θ)]
  rw [abs_le]
  constructor <;> nlinarith

/-- For all $\kappa \in \mathbb{R}$, $|I_1(\kappa) / I_0(\kappa)| \le 1$. -/
theorem abs_besselI_one_div_besselI_zero_le_one (κ : ℝ) :
    |Real.besselI 1 κ / Real.besselI 0 κ| ≤ 1 := by
  rw [abs_div, abs_of_pos (Real.besselI_zero_left_pos κ),
    div_le_one (Real.besselI_zero_left_pos κ)]
  exact abs_besselI_one_le_besselI_zero κ

/-- For all $\kappa \in \mathbb{R}$, $I_0(\kappa) \le \mathrm{e}^{|\kappa|}$. -/
theorem besselI_zero_le_exp_abs (κ : ℝ) :
    Real.besselI 0 κ ≤ Real.exp |κ| := by
  have h0 := Real.integral_exp_mul_cos_mul_cos κ 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h0
  have h_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint0 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)) volume
      (-Real.pi) Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (κ * Real.cos θ)).intervalIntegrable _ _
  have hconst : ∫ _ in (-Real.pi)..Real.pi, Real.exp |κ| = 2 * Real.pi * Real.exp |κ| := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hub : 2 * Real.pi * Real.besselI 0 κ ≤ 2 * Real.pi * Real.exp |κ| := by
    rw [← h0, ← hconst]
    refine intervalIntegral.integral_mono_on h_le hint0 intervalIntegrable_const fun θ _ ↦ ?_
    apply Real.exp_le_exp.mpr
    calc
      κ * Real.cos θ ≤ |κ * Real.cos θ| := le_abs_self _
      _ = |κ| * |Real.cos θ| := abs_mul κ (Real.cos θ)
      _ ≤ |κ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg κ)
      _ = |κ| := mul_one |κ|
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  nlinarith

/-- Uniform Marcum kernel bound: for all $a, b \in \mathbb{R}$,
$\exp\bigl(-\frac{a^2 + b^2}{2}\bigr) I_0(a b) \le 1$. -/
theorem exp_neg_quad_mul_besselI_zero_le_one (a b : ℝ) :
    Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b) ≤ 1 := by
  calc
    Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b) ≤
        Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.exp |a * b| :=
      mul_le_mul_of_nonneg_left (besselI_zero_le_exp_abs (a * b)) (Real.exp_pos _).le
    _ = Real.exp (-(a ^ 2 + b ^ 2) / 2 + |a * b|) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := by
      apply Real.exp_le_exp.mpr
      linarith [sq_nonneg (|a| - |b|), abs_mul a b, sq_abs a, sq_abs b]
    _ = 1 := Real.exp_zero

/-- Uniform first-order Marcum kernel bound: for all $a, b \in \mathbb{R}$,
$\bigl|\exp\bigl(-\frac{a^2 + b^2}{2}\bigr) I_1(a b)\bigr| \le 1$. -/
theorem abs_exp_neg_quad_mul_besselI_one_le_one (a b : ℝ) :
    |Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b)| ≤ 1 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (abs_besselI_one_le_besselI_zero (a * b))
    (Real.exp_pos _).le).trans (exp_neg_quad_mul_besselI_zero_le_one a b)

/-- Closed-form partial derivative integral $\frac{\partial J_b}{\partial \tilde{\sigma}^2}$
of the single-block outage integral $J_b$ with respect to $\tilde{\sigma}^2$ (Appendix A,
Eq. (31)). -/
def blockOutageDerivSigma (Lb : ℕ) (σTildeSq μb absDelta γth : ℝ) : ℝ :=
  ∫ rb in Ioi (0 : ℝ), blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb

/-- Unfolds `blockOutageDerivSigma` to the integral of `blockOutageIntegrandDerivSigma` over
$(0, \infty)$. -/
theorem blockOutageDerivSigma_def (Lb : ℕ) (σTildeSq μb absDelta γth : ℝ) :
    blockOutageDerivSigma Lb σTildeSq μb absDelta γth =
      ∫ rb in Ioi (0 : ℝ), blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb := by rfl

/-- Closed-form partial derivative integral $\frac{\partial J_b}{\partial |\delta|}$ of the
single-block outage integral $J_b$ with respect to $|\delta|$ (Appendix A, Eq. (32),
`\label{eq:A_dPout_ddelta}`). -/
def blockOutageDerivDelta (Lb : ℕ) (σTildeSq μb absDelta γth : ℝ) : ℝ :=
  ∫ rb in Ioi (0 : ℝ), blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb

/-- Unfolds `blockOutageDerivDelta` to the integral of `blockOutageIntegrandDerivDelta` over
$(0, \infty)$. -/
theorem blockOutageDerivDelta_def (Lb : ℕ) (σTildeSq μb absDelta γth : ℝ) :
    blockOutageDerivDelta Lb σTildeSq μb absDelta γth =
      ∫ rb in Ioi (0 : ℝ), blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb := by rfl

private theorem hasFDerivAt_of_differentiableAt_and_partials {F : ℝ × ℝ → ℝ}
    {f₁ f₂ : ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p)
    (h₁ : HasDerivAt (fun s : ℝ ↦ F (s, p.2)) f₁ p.1)
    (h₂ : HasDerivAt (fun d : ℝ ↦ F (p.1, d)) f₂ p.2) :
    HasFDerivAt F
      (f₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + f₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hL := hF.hasFDerivAt
  have h1' : HasDerivAt (fun s : ℝ ↦ F (s, p.2)) (fderiv ℝ F p (1, 0)) p.1 :=
    hL.comp_hasDerivAt p.1 (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2))
  have h2' : HasDerivAt (fun d : ℝ ↦ F (p.1, d)) (fderiv ℝ F p (0, 1)) p.2 :=
    hL.comp_hasDerivAt p.2 (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))
  have heq1 : fderiv ℝ F p (1, 0) = f₁ := h1'.unique h₁
  have heq2 : fderiv ℝ F p (0, 1) = f₂ := h2'.unique h₂
  refine hL.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
  have hdecomp : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hdecomp, map_add, map_smul, map_smul, heq1, heq2]
  simp [mul_comm]

private theorem hasFDerivAt_blockOutageIntegrand (Lb : ℕ) {σTildeSq μb absDelta γth rb : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hγ : 0 < γth) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦
        blockCommonEnvelopePDF p.1 μb p.2 rb *
          (1 - marcumQ1 (marcumScale p.1 μb * rb)
            (Real.sqrt (2 * γth / (p.1 * (1 - μb ^ 2))))) ^ Lb)
      (blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (σTildeSq, absDelta) := by
  have hσμ : σTildeSq * μb ^ 2 ≠ 0 := mul_ne_zero hσ.ne' (pow_ne_zero 2 hμ₀)
  have hpdf_diff : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ blockCommonEnvelopePDF p.1 μb p.2 rb) (σTildeSq, absDelta) := by
    have heq : (fun p : ℝ × ℝ ↦ blockCommonEnvelopePDF p.1 μb p.2 rb) =
        fun p : ℝ × ℝ ↦
          2 * rb / (p.1 * μb ^ 2) * Real.exp (-(rb ^ 2 + p.2 ^ 2) / (p.1 * μb ^ 2)) *
            Real.besselI (0 : ℤ) (2 * rb * p.2 / (p.1 * μb ^ 2)) := by
      ext p; simp [blockCommonEnvelopePDF_def]
    rw [heq]
    have h1 : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ 2 * rb / (p.1 * μb ^ 2) *
          Real.exp (-(rb ^ 2 + p.2 ^ 2) / (p.1 * μb ^ 2))) (σTildeSq, absDelta) := by
      fun_prop (disch := exact hσμ)
    have h2 : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ Real.besselI (0 : ℤ) (2 * rb * p.2 / (p.1 * μb ^ 2)))
        (σTildeSq, absDelta) :=
      ((Real.contDiff_besselI_int 0).differentiable (by simp)).differentiableAt.comp
        (σTildeSq, absDelta) (by fun_prop (disch := exact hσμ))
    exact h1.mul h2
  have hQ_diff : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦
        (1 - marcumQ1 (marcumScale p.1 μb * rb)
          (Real.sqrt (2 * γth / (p.1 * (1 - μb ^ 2))))) ^ Lb)
      (σTildeSq, absDelta) := by
    have h1d := ((hasDerivAt_marcumQ1_block_sigmaTildeSq (rb := rb) hσ hμ hγ).const_sub 1).pow Lb
    exact (h1d.comp_hasFDerivAt (σTildeSq, absDelta)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).differentiableAt
  exact hasFDerivAt_of_differentiableAt_and_partials (hpdf_diff.mul hQ_diff)
    (hasDerivAt_blockOutageIntegrand_sigmaTildeSq Lb hσ hμ₀ hμ hγ)
    (hasDerivAt_blockOutageIntegrand_absDelta Lb hσ.ne' hμ₀ absDelta γth rb)

private theorem continuous_blockCommonEnvelopePDF_right (σTildeSq μb absDelta : ℝ) :
    Continuous (fun rb : ℝ ↦ blockCommonEnvelopePDF σTildeSq μb absDelta rb) := by
  have heq : (fun rb : ℝ ↦ blockCommonEnvelopePDF σTildeSq μb absDelta rb) =
      fun rb : ℝ ↦
        2 * rb / (σTildeSq * μb ^ 2) * Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) *
          Real.besselI (0 : ℕ) (2 * rb * absDelta / (σTildeSq * μb ^ 2)) := by
    ext rb; simp [blockCommonEnvelopePDF_def]
  rw [heq]
  refine (by fun_prop : Continuous fun rb : ℝ ↦
    2 * rb / (σTildeSq * μb ^ 2) *
      Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2))).mul ?_
  exact (Real.continuous_besselI_natCast 0).comp (by fun_prop)

private theorem continuous_blockOutageIntegrandDerivSigma (Lb : ℕ) (σTildeSq μb absDelta γth : ℝ) :
    Continuous (fun rb : ℝ ↦ blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb) := by
  have hb : 0 ≤ Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))) := Real.sqrt_nonneg _
  have hQ : Continuous (fun rb : ℝ ↦
      marcumQ1 (marcumScale σTildeSq μb * rb)
        (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) :=
    (continuous_marcumQ1_left hb).comp (continuous_const.mul continuous_id)
  have h0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have h1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
  have hI0 : Continuous (fun rb : ℝ ↦
      Real.besselI 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2))) := h0.comp (by fun_prop)
  have hI1 : Continuous (fun rb : ℝ ↦
      Real.besselI 1 (2 * rb * absDelta / (σTildeSq * μb ^ 2))) := h1.comp (by fun_prop)
  have hpdf := continuous_blockCommonEnvelopePDF_right σTildeSq μb absDelta
  have hpdf_sigma : Continuous (fun rb : ℝ ↦
      blockCommonEnvelopePDFDerivSigma σTildeSq μb absDelta rb) := by
    have heq : (fun rb : ℝ ↦ blockCommonEnvelopePDFDerivSigma σTildeSq μb absDelta rb) =
        fun rb : ℝ ↦
          blockCommonEnvelopePDF σTildeSq μb absDelta rb *
            (-1 / σTildeSq + (rb ^ 2 + absDelta ^ 2) / (σTildeSq ^ 2 * μb ^ 2) -
              2 * rb * absDelta / (σTildeSq ^ 2 * μb ^ 2) *
                (Real.besselI 1 (2 * rb * absDelta / (σTildeSq * μb ^ 2)) /
                  Real.besselI 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2)))) :=
      funext fun rb ↦ blockCommonEnvelopePDFDerivSigma_def σTildeSq μb absDelta rb
    rw [heq]
    have hrat1 : Continuous (fun rb : ℝ ↦
        -1 / σTildeSq + (rb ^ 2 + absDelta ^ 2) / (σTildeSq ^ 2 * μb ^ 2)) := by fun_prop
    have hrat2 : Continuous (fun rb : ℝ ↦
        2 * rb * absDelta / (σTildeSq ^ 2 * μb ^ 2)) := by fun_prop
    exact hpdf.mul (hrat1.sub (hrat2.mul (hI1.div hI0 fun _ ↦
      (Real.besselI_zero_left_pos _).ne')))
  have hQ_sigma : Continuous (fun rb : ℝ ↦ marcumQ1BlockDerivSigma σTildeSq μb γth rb) := by
    set b := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
    have heq : (fun rb : ℝ ↦ marcumQ1BlockDerivSigma σTildeSq μb γth rb) =
        fun rb : ℝ ↦
          b / (2 * σTildeSq) *
            Real.exp (-((marcumScale σTildeSq μb * rb) ^ 2 + b ^ 2) / 2) *
            (b * Real.besselI 0 (marcumScale σTildeSq μb * rb * b) -
              marcumScale σTildeSq μb * rb *
                Real.besselI 1 (marcumScale σTildeSq μb * rb * b)) :=
      funext fun rb ↦ marcumQ1BlockDerivSigma_def σTildeSq μb γth rb
    rw [heq]
    have hexp : Continuous (fun rb : ℝ ↦
        b / (2 * σTildeSq) *
          Real.exp (-((marcumScale σTildeSq μb * rb) ^ 2 + b ^ 2) / 2)) := by fun_prop
    have hlin : Continuous (fun rb : ℝ ↦ marcumScale σTildeSq μb * rb) := by fun_prop
    exact hexp.mul ((continuous_const.mul (h0.comp (by fun_prop))).sub
      (hlin.mul (h1.comp (by fun_prop))))
  have heq : (fun rb : ℝ ↦ blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb) =
      fun rb : ℝ ↦
        blockCommonEnvelopePDFDerivSigma σTildeSq μb absDelta rb *
          (1 - marcumQ1 (marcumScale σTildeSq μb * rb)
            (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) ^ Lb -
        blockCommonEnvelopePDF σTildeSq μb absDelta rb *
          ((Lb : ℝ) *
            (1 - marcumQ1 (marcumScale σTildeSq μb * rb)
              (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) ^ (Lb - 1) *
            marcumQ1BlockDerivSigma σTildeSq μb γth rb) :=
    funext fun rb ↦ blockOutageIntegrandDerivSigma_def Lb σTildeSq μb absDelta γth rb
  rw [heq]
  exact (hpdf_sigma.mul ((continuous_const.sub hQ).pow Lb)).sub
    (hpdf.mul ((continuous_const.mul ((continuous_const.sub hQ).pow (Lb - 1))).mul hQ_sigma))

private theorem continuous_blockOutageIntegrandDerivDelta (Lb : ℕ) (σTildeSq μb absDelta γth : ℝ) :
    Continuous (fun rb : ℝ ↦ blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb) := by
  have hb : 0 ≤ Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))) := Real.sqrt_nonneg _
  have hQ : Continuous (fun rb : ℝ ↦
      marcumQ1 (marcumScale σTildeSq μb * rb)
        (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) :=
    (continuous_marcumQ1_left hb).comp (continuous_const.mul continuous_id)
  have h0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have h1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
  have hI0 : Continuous (fun rb : ℝ ↦
      Real.besselI 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2))) := h0.comp (by fun_prop)
  have hI1 : Continuous (fun rb : ℝ ↦
      Real.besselI 1 (2 * rb * absDelta / (σTildeSq * μb ^ 2))) := h1.comp (by fun_prop)
  have hpdf := continuous_blockCommonEnvelopePDF_right σTildeSq μb absDelta
  have heq : (fun rb : ℝ ↦ blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb) =
      fun rb : ℝ ↦
        blockCommonEnvelopePDF σTildeSq μb absDelta rb *
          (-(2 * absDelta / (σTildeSq * μb ^ 2)) +
            2 * rb / (σTildeSq * μb ^ 2) *
              (Real.besselI 1 (2 * rb * absDelta / (σTildeSq * μb ^ 2)) /
                Real.besselI 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2)))) *
          (1 - marcumQ1 (marcumScale σTildeSq μb * rb)
            (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) ^ Lb :=
    funext fun rb ↦ blockOutageIntegrandDerivDelta_def Lb σTildeSq μb absDelta γth rb
  rw [heq]
  have hlin : Continuous (fun rb : ℝ ↦ 2 * rb / (σTildeSq * μb ^ 2)) := by fun_prop
  exact (hpdf.mul (continuous_const.add (hlin.mul (hI1.div hI0 fun _ ↦
    (Real.besselI_zero_left_pos _).ne')))).mul ((continuous_const.sub hQ).pow Lb)

private theorem blockCommonEnvelopePDF_le_gaussian {σ₀ σ μb D d rb : ℝ}
    (hσ₀ : 0 < σ₀) (hσ_lb : σ₀ / 2 < σ) (hσ_ub : σ < 2 * σ₀)
    (hμ₀ : μb ≠ 0) (hD : |d| ≤ D) (hrb : 0 < rb) :
    let v₀ := σ₀ * μb ^ 2
    blockCommonEnvelopePDF σ μb d rb ≤
      (4 / v₀ * Real.exp (2 * D ^ 2 / v₀)) * (rb * Real.exp (-(1 / (4 * v₀)) * rb ^ 2)) := by
  intro v₀
  have hμ2 : 0 < μb ^ 2 := sq_pos_of_ne_zero hμ₀
  have hv₀ : 0 < v₀ := mul_pos hσ₀ hμ2
  have hσ : 0 < σ := by linarith
  set v := σ * μb ^ 2
  have hv_lb : v₀ / 2 < v := by dsimp only [v, v₀]; nlinarith
  have hv_ub : v < 2 * v₀ := by dsimp only [v, v₀]; nlinarith
  have hv : 0 < v := by linarith
  rw [blockCommonEnvelopePDF_def]
  have h1 : 2 * rb / v ≤ 4 / v₀ * rb := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hv hv₀]; nlinarith
  have h2 : Real.exp (-(rb ^ 2 + d ^ 2) / v) * Real.besselI 0 (2 * rb * d / v) ≤
      Real.exp (2 * D ^ 2 / v₀) * Real.exp (-(1 / (4 * v₀)) * rb ^ 2) := by
    calc
      Real.exp (-(rb ^ 2 + d ^ 2) / v) * Real.besselI 0 (2 * rb * d / v) ≤
          Real.exp (-(rb ^ 2 + d ^ 2) / v) * Real.exp |2 * rb * d / v| :=
        mul_le_mul_of_nonneg_left (besselI_zero_le_exp_abs _) (Real.exp_pos _).le
      _ = Real.exp (-(rb ^ 2 + d ^ 2) / v + |2 * rb * d / v|) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * D ^ 2 / v₀ + -(1 / (4 * v₀)) * rb ^ 2) := by
        apply Real.exp_le_exp.mpr
        have habs : |2 * rb * d / v| = 2 * rb * |d| / v := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hrb, abs_of_pos hv]
        rw [habs, ← add_div]
        have hnum : -(rb ^ 2 + d ^ 2) + 2 * rb * |d| ≤ -rb ^ 2 / 2 + D ^ 2 := by
          have hD2 : d ^ 2 ≤ D ^ 2 := by
            rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) hD 2
          linarith [sq_nonneg (rb - 2 * |d|), sq_abs d]
        have hdiv1 : (-(rb ^ 2 + d ^ 2) + 2 * rb * |d|) / v ≤ (-rb ^ 2 / 2 + D ^ 2) / v :=
          div_le_div_of_nonneg_right hnum hv.le
        have hdiv2 : (-rb ^ 2 / 2 + D ^ 2) / v ≤ 2 * D ^ 2 / v₀ + -(1 / (4 * v₀)) * rb ^ 2 := by
          rw [add_div]
          have ha : -rb ^ 2 / 2 / v ≤ -(1 / (4 * v₀)) * rb ^ 2 := by
            have : rb ^ 2 / (4 * v₀) ≤ rb ^ 2 / (2 * v) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg rb]
            linarith [show -rb ^ 2 / 2 / v = -(rb ^ 2 / (2 * v)) by ring,
              show -(1 / (4 * v₀)) * rb ^ 2 = -(rb ^ 2 / (4 * v₀)) by ring]
          have hb : D ^ 2 / v ≤ 2 * D ^ 2 / v₀ := by
            rw [div_le_div_iff₀ hv hv₀]; nlinarith [sq_nonneg D]
          linarith
        exact hdiv1.trans hdiv2
      _ = Real.exp (2 * D ^ 2 / v₀) * Real.exp (-(1 / (4 * v₀)) * rb ^ 2) := Real.exp_add _ _
  calc
    2 * rb / v * Real.exp (-(rb ^ 2 + d ^ 2) / v) * Real.besselI 0 (2 * rb * d / v) =
        (2 * rb / v) * (Real.exp (-(rb ^ 2 + d ^ 2) / v) * Real.besselI 0 (2 * rb * d / v)) := by
      ring
    _ ≤ (4 / v₀ * rb) * (Real.exp (2 * D ^ 2 / v₀) * Real.exp (-(1 / (4 * v₀)) * rb ^ 2)) :=
      mul_le_mul h1 h2 (mul_nonneg (Real.exp_pos _).le
        (le_of_lt (Real.besselI_zero_left_pos _))) (by positivity)
    _ = (4 / v₀ * Real.exp (2 * D ^ 2 / v₀)) * (rb * Real.exp (-(1 / (4 * v₀)) * rb ^ 2)) := by
      ring

private theorem poly_le_one_add_cube {rb : ℝ} (hrb : 0 ≤ rb) :
    1 ≤ 1 + rb ^ 3 ∧ rb ≤ 1 + rb ^ 3 ∧ rb ^ 2 ≤ 1 + rb ^ 3 := by
  have h0 : 0 ≤ rb ^ 3 := pow_nonneg hrb 3
  refine ⟨by linarith, ?_, ?_⟩
  · rcases le_or_gt rb 1 with h | h
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ rb - 1 by linarith) (show 0 ≤ rb ^ 2 + rb by positivity)]
  · rcases le_or_gt rb 1 with h | h
    · nlinarith
    · linarith [mul_nonneg (show 0 ≤ rb - 1 by linarith) (sq_nonneg rb)]

private theorem abs_blockOutageIntegrandDeriv_le (Lb : ℕ) {σ₀ σ μb δ₀ d γth rb : ℝ}
    (hσ₀ : 0 < σ₀) (hσ_lb : σ₀ / 2 < σ) (hσ_ub : σ < 2 * σ₀)
    (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hd : |d| ≤ |δ₀| + 1) (hγ : 0 < γth) (hrb : 0 < rb) :
    let v₀ := σ₀ * μb ^ 2
    let D := |δ₀| + 1
    let κ₁ := Real.sqrt (4 / (σ₀ * (1 - μb ^ 2)))
    let M₀ := 4 / v₀ * Real.exp (2 * D ^ 2 / v₀)
    let C₁ := 2 / σ₀ + 4 * (1 + D ^ 2) / (σ₀ * v₀) + 8 * D / (σ₀ * v₀) +
      (Lb : ℝ) * (κ₁ * Real.sqrt γth / σ₀) * (κ₁ * Real.sqrt γth + κ₁) +
      4 * D / v₀ + 4 / v₀
    |blockOutageIntegrandDerivSigma Lb σ μb d γth rb| +
      |blockOutageIntegrandDerivDelta Lb σ μb d γth rb| ≤
      (M₀ * C₁) *
        (rb * Real.exp (-(1 / (4 * v₀)) * rb ^ 2) +
          rb ^ 4 * Real.exp (-(1 / (4 * v₀)) * rb ^ 2)) := by
  intro v₀ D κ₁ M₀ C₁
  have h1μ : 0 < 1 - μb ^ 2 := by rw [sub_pos, ← sq_abs]; nlinarith [abs_nonneg μb]
  have hμ2 : 0 < μb ^ 2 := sq_pos_of_ne_zero hμ₀
  have hv₀ : 0 < v₀ := mul_pos hσ₀ hμ2
  have hσ : 0 < σ := by linarith
  set v := σ * μb ^ 2
  have hv_lb : v₀ / 2 < v := by dsimp only [v, v₀]; nlinarith
  have hv : 0 < v := by linarith
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hpdf_nn : 0 ≤ blockCommonEnvelopePDF σ μb d rb :=
    blockCommonEnvelopePDF_nonneg hσ hμ₀ d hrb.le
  have hpdf_le : blockCommonEnvelopePDF σ μb d rb ≤
      M₀ * (rb * Real.exp (-(1 / (4 * v₀)) * rb ^ 2)) :=
    blockCommonEnvelopePDF_le_gaussian hσ₀ hσ_lb hσ_ub hμ₀ hd hrb
  set a := marcumScale σ μb * rb
  set b := Real.sqrt (2 * γth / (σ * (1 - μb ^ 2)))
  have ha_nn : 0 ≤ a := mul_nonneg (marcumScale_pos hσ hμ).le hrb.le
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hQ_nn : 0 ≤ 1 - marcumQ1 a b := one_sub_marcumQ1_nonneg ha_nn hb_nn
  have hQ_le : 1 - marcumQ1 a b ≤ 1 := one_sub_marcumQ1_le_one ha_nn hb_nn
  have hQ_pow_le (k : ℕ) : |(1 - marcumQ1 a b) ^ k| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hQ_nn k)]; exact pow_le_one₀ hQ_nn hQ_le
  set u := 2 * rb * d / v
  have hI_le : |Real.besselI 1 u / Real.besselI 0 u| ≤ 1 :=
    abs_besselI_one_div_besselI_zero_le_one u
  have hinv_σ : 1 / σ ≤ 2 / σ₀ := by rw [div_le_div_iff₀ hσ hσ₀]; linarith
  have hinv_v : 1 / v ≤ 2 / v₀ := by rw [div_le_div_iff₀ hv hv₀]; linarith
  have hinv_σv : 1 / (σ ^ 2 * μb ^ 2) ≤ 4 / (σ₀ * v₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp only [v₀]; nlinarith [sq_nonneg (σ - σ₀ / 2)]
  obtain ⟨hp0, hp1, hp2⟩ := poly_le_one_add_cube hrb.le
  have hDelta_le : |blockOutageIntegrandDerivDelta Lb σ μb d γth rb| ≤
      blockCommonEnvelopePDF σ μb d rb * ((4 * D / v₀ + 4 / v₀) * (1 + rb ^ 3)) := by
    rw [blockOutageIntegrandDerivDelta_def, abs_mul, abs_mul, abs_of_nonneg hpdf_nn]
    have hbr : |-(2 * d / v) + 2 * rb / v * (Real.besselI 1 u / Real.besselI 0 u)| ≤
        (4 * D / v₀ + 4 / v₀) * (1 + rb ^ 3) := by
      have ht1 : |-(2 * d / v)| = 2 * |d| * (1 / v) := by
        rw [abs_neg, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hv]; ring
      have ht2 : |2 * rb / v * (Real.besselI 1 u / Real.besselI 0 u)| =
          2 * rb * (1 / v) * |Real.besselI 1 u / Real.besselI 0 u| := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hrb, abs_of_pos hv]; ring
      calc
        |-(2 * d / v) + 2 * rb / v * (Real.besselI 1 u / Real.besselI 0 u)| ≤
            |-(2 * d / v)| + |2 * rb / v * (Real.besselI 1 u / Real.besselI 0 u)| := abs_add_le _ _
        _ = 2 * |d| * (1 / v) + 2 * rb * (1 / v) * |Real.besselI 1 u / Real.besselI 0 u| := by
          rw [ht1, ht2]
        _ ≤ 2 * D * (2 / v₀) + 2 * rb * (2 / v₀) * 1 := by gcongr
        _ = (4 * D / v₀) * 1 + (4 / v₀) * rb := by ring
        _ ≤ (4 * D / v₀) * (1 + rb ^ 3) + (4 / v₀) * (1 + rb ^ 3) := by gcongr
        _ = (4 * D / v₀ + 4 / v₀) * (1 + rb ^ 3) := by ring
    calc
      blockCommonEnvelopePDF σ μb d rb *
          |-(2 * d / v) + 2 * rb / v * (Real.besselI 1 u / Real.besselI 0 u)| *
          |(1 - marcumQ1 a b) ^ Lb| ≤
        blockCommonEnvelopePDF σ μb d rb * ((4 * D / v₀ + 4 / v₀) * (1 + rb ^ 3)) * 1 := by
        gcongr; exact hQ_pow_le Lb
      _ = blockCommonEnvelopePDF σ μb d rb * ((4 * D / v₀ + 4 / v₀) * (1 + rb ^ 3)) := mul_one _
  have hκ_le : marcumScale σ μb ≤ κ₁ := by
    rw [marcumScale_def]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (mul_pos hσ h1μ) (mul_pos hσ₀ h1μ)]; nlinarith
  have ha_le : a ≤ κ₁ * rb := mul_le_mul_of_nonneg_right hκ_le hrb.le
  have hb_le : b ≤ κ₁ * Real.sqrt γth := by
    dsimp only [b, κ₁]
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hσ h1μ) (mul_pos hσ₀ h1μ)]
    nlinarith [mul_pos hγ h1μ]
  have hκ₁_nn : 0 ≤ κ₁ := Real.sqrt_nonneg _
  have hQ_deriv_le : |marcumQ1BlockDerivSigma σ μb γth rb| ≤
      (κ₁ * Real.sqrt γth / σ₀) * (κ₁ * Real.sqrt γth + κ₁) * (1 + rb ^ 3) := by
    rw [marcumQ1BlockDerivSigma_def]
    have hsplit : b / (2 * σ) * Real.exp (-(a ^ 2 + b ^ 2) / 2) *
        (b * Real.besselI 0 (a * b) - a * Real.besselI 1 (a * b)) =
        (b / (2 * σ)) *
          (b * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b)) -
            a * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b))) := by ring
    rw [hsplit, abs_mul, abs_of_nonneg (div_nonneg hb_nn (by positivity))]
    have hb_div : b / (2 * σ) ≤ κ₁ * Real.sqrt γth / σ₀ := by
      have h2σ : 1 / (2 * σ) ≤ 1 / σ₀ := by rw [div_le_div_iff₀ (by positivity) hσ₀]; linarith
      simpa [div_eq_mul_inv] using mul_le_mul hb_le h2σ (by positivity) (by positivity)
    have hinner : |b * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b)) -
        a * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b))| ≤
        (κ₁ * Real.sqrt γth + κ₁) * (1 + rb ^ 3) := by
      have hterm1 : b * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b)) ≤
          (κ₁ * Real.sqrt γth) * 1 :=
        mul_le_mul hb_le (exp_neg_quad_mul_besselI_zero_le_one a b)
          (mul_nonneg (Real.exp_nonneg _) (Real.besselI_zero_left_pos _).le) (by positivity)
      have hterm2 : a * |Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b)| ≤
          (κ₁ * rb) * 1 :=
        mul_le_mul ha_le (abs_exp_neg_quad_mul_besselI_one_le_one a b) (abs_nonneg _)
          (by positivity)
      calc
        |b * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b)) -
            a * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b))| ≤
          |b * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b))| +
            |a * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b))| := abs_sub _ _
        _ = b * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b)) +
            a * |Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b)| := by
          rw [abs_mul, abs_of_nonneg hb_nn,
            abs_of_pos (mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)),
            abs_mul, abs_of_nonneg ha_nn]
        _ ≤ (κ₁ * Real.sqrt γth) * 1 + (κ₁ * rb) * 1 := add_le_add hterm1 hterm2
        _ = (κ₁ * Real.sqrt γth) * 1 + κ₁ * rb := by ring
        _ ≤ (κ₁ * Real.sqrt γth) * (1 + rb ^ 3) + κ₁ * (1 + rb ^ 3) := by gcongr
        _ = (κ₁ * Real.sqrt γth + κ₁) * (1 + rb ^ 3) := by ring
    calc
      b / (2 * σ) *
          |b * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 0 (a * b)) -
            a * (Real.exp (-(a ^ 2 + b ^ 2) / 2) * Real.besselI 1 (a * b))| ≤
        (κ₁ * Real.sqrt γth / σ₀) * ((κ₁ * Real.sqrt γth + κ₁) * (1 + rb ^ 3)) :=
        mul_le_mul hb_div hinner (abs_nonneg _) (by positivity)
      _ = (κ₁ * Real.sqrt γth / σ₀) * (κ₁ * Real.sqrt γth + κ₁) * (1 + rb ^ 3) := by ring
  have hpdf_sigma_le : |blockCommonEnvelopePDFDerivSigma σ μb d rb| ≤
      blockCommonEnvelopePDF σ μb d rb *
        ((2 / σ₀ + 4 * (1 + D ^ 2) / (σ₀ * v₀) + 8 * D / (σ₀ * v₀)) * (1 + rb ^ 3)) := by
    rw [blockCommonEnvelopePDFDerivSigma_def, abs_mul, abs_of_nonneg hpdf_nn]
    refine mul_le_mul_of_nonneg_left ?_ hpdf_nn
    have hd2 : d ^ 2 ≤ D ^ 2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg d) hd 2
    have hσ2μ : 0 < σ ^ 2 * μb ^ 2 := by positivity
    have ht1 : |-1 / σ| = 1 / σ := by rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hσ)]
    have ht2 : |(rb ^ 2 + d ^ 2) / (σ ^ 2 * μb ^ 2)| =
        (rb ^ 2 + d ^ 2) * (1 / (σ ^ 2 * μb ^ 2)) := by
      rw [abs_of_nonneg (div_nonneg (by positivity) hσ2μ.le)]; ring
    have ht3 : |2 * rb * d / (σ ^ 2 * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)| =
        2 * rb * |d| * (1 / (σ ^ 2 * μb ^ 2)) * |Real.besselI 1 u / Real.besselI 0 u| := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hrb, abs_of_pos hσ2μ]
      ring
    calc
      |-1 / σ + (rb ^ 2 + d ^ 2) / (σ ^ 2 * μb ^ 2) -
          2 * rb * d / (σ ^ 2 * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)| ≤
        |-1 / σ + (rb ^ 2 + d ^ 2) / (σ ^ 2 * μb ^ 2)| +
          |2 * rb * d / (σ ^ 2 * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)| := abs_sub _ _
      _ ≤ |-1 / σ| + |(rb ^ 2 + d ^ 2) / (σ ^ 2 * μb ^ 2)| +
          |2 * rb * d / (σ ^ 2 * μb ^ 2) * (Real.besselI 1 u / Real.besselI 0 u)| := by
        gcongr; exact abs_add_le _ _
      _ = 1 / σ + (rb ^ 2 + d ^ 2) * (1 / (σ ^ 2 * μb ^ 2)) +
          2 * rb * |d| * (1 / (σ ^ 2 * μb ^ 2)) * |Real.besselI 1 u / Real.besselI 0 u| := by
        rw [ht1, ht2, ht3]
      _ ≤ 2 / σ₀ + (rb ^ 2 + D ^ 2) * (4 / (σ₀ * v₀)) +
          2 * rb * D * (4 / (σ₀ * v₀)) * 1 := by gcongr
      _ = (2 / σ₀) * 1 + (4 / (σ₀ * v₀)) * rb ^ 2 +
          (4 * D ^ 2 / (σ₀ * v₀)) * 1 + (8 * D / (σ₀ * v₀)) * rb := by ring
      _ ≤ (2 / σ₀) * (1 + rb ^ 3) + (4 / (σ₀ * v₀)) * (1 + rb ^ 3) +
          (4 * D ^ 2 / (σ₀ * v₀)) * (1 + rb ^ 3) + (8 * D / (σ₀ * v₀)) * (1 + rb ^ 3) := by
        gcongr
      _ = (2 / σ₀ + 4 * (1 + D ^ 2) / (σ₀ * v₀) + 8 * D / (σ₀ * v₀)) * (1 + rb ^ 3) := by ring
  have hSigma_le : |blockOutageIntegrandDerivSigma Lb σ μb d γth rb| ≤
      blockCommonEnvelopePDF σ μb d rb *
        ((2 / σ₀ + 4 * (1 + D ^ 2) / (σ₀ * v₀) + 8 * D / (σ₀ * v₀) +
          (Lb : ℝ) * (κ₁ * Real.sqrt γth / σ₀) * (κ₁ * Real.sqrt γth + κ₁)) *
          (1 + rb ^ 3)) := by
    rw [blockOutageIntegrandDerivSigma_def]
    have hprod2 : |blockCommonEnvelopePDF σ μb d rb *
        ((Lb : ℝ) * (1 - marcumQ1 a b) ^ (Lb - 1) * marcumQ1BlockDerivSigma σ μb γth rb)| =
        blockCommonEnvelopePDF σ μb d rb *
          ((Lb : ℝ) * |(1 - marcumQ1 a b) ^ (Lb - 1)| *
            |marcumQ1BlockDerivSigma σ μb γth rb|) := by
      rw [abs_mul, abs_of_nonneg hpdf_nn, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg Lb)]
    calc
      |blockCommonEnvelopePDFDerivSigma σ μb d rb * (1 - marcumQ1 a b) ^ Lb -
          blockCommonEnvelopePDF σ μb d rb *
            ((Lb : ℝ) * (1 - marcumQ1 a b) ^ (Lb - 1) * marcumQ1BlockDerivSigma σ μb γth rb)| ≤
        |blockCommonEnvelopePDFDerivSigma σ μb d rb| * |(1 - marcumQ1 a b) ^ Lb| +
          blockCommonEnvelopePDF σ μb d rb *
            ((Lb : ℝ) * |(1 - marcumQ1 a b) ^ (Lb - 1)| *
              |marcumQ1BlockDerivSigma σ μb γth rb|) := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, hprod2]
      _ ≤ (blockCommonEnvelopePDF σ μb d rb *
            ((2 / σ₀ + 4 * (1 + D ^ 2) / (σ₀ * v₀) + 8 * D / (σ₀ * v₀)) * (1 + rb ^ 3))) * 1 +
          blockCommonEnvelopePDF σ μb d rb *
            ((Lb : ℝ) * 1 *
              ((κ₁ * Real.sqrt γth / σ₀) * (κ₁ * Real.sqrt γth + κ₁) * (1 + rb ^ 3))) := by
        gcongr
        · exact hQ_pow_le Lb
        · exact hQ_pow_le (Lb - 1)
      _ = blockCommonEnvelopePDF σ μb d rb *
            ((2 / σ₀ + 4 * (1 + D ^ 2) / (σ₀ * v₀) + 8 * D / (σ₀ * v₀) +
              (Lb : ℝ) * (κ₁ * Real.sqrt γth / σ₀) * (κ₁ * Real.sqrt γth + κ₁)) *
              (1 + rb ^ 3)) := by ring
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  calc
    |blockOutageIntegrandDerivSigma Lb σ μb d γth rb| +
        |blockOutageIntegrandDerivDelta Lb σ μb d γth rb| ≤
      blockCommonEnvelopePDF σ μb d rb * (C₁ * (1 + rb ^ 3)) := by
      dsimp only [C₁]; linarith
    _ ≤ (M₀ * (rb * Real.exp (-(1 / (4 * v₀)) * rb ^ 2))) * (C₁ * (1 + rb ^ 3)) :=
      mul_le_mul_of_nonneg_right hpdf_le (by positivity)
    _ = (M₀ * C₁) *
        (rb * Real.exp (-(1 / (4 * v₀)) * rb ^ 2) +
          rb ^ 4 * Real.exp (-(1 / (4 * v₀)) * rb ^ 2)) := by ring

private theorem integrableOn_gaussian_dom {c₀ C : ℝ} (hc₀ : 0 < c₀) :
    IntegrableOn
      (fun rb : ℝ ↦ C * (rb * Real.exp (-c₀ * rb ^ 2) + rb ^ 4 * Real.exp (-c₀ * rb ^ 2)))
      (Ioi 0) volume := by
  have h1 : IntegrableOn (fun rb : ℝ ↦ rb * Real.exp (-c₀ * rb ^ 2)) (Ioi 0) volume := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hc₀ (s := 1) (by norm_num)).congr_fun
      (fun rb _ ↦ by simp) measurableSet_Ioi
  have h4 : IntegrableOn (fun rb : ℝ ↦ rb ^ 4 * Real.exp (-c₀ * rb ^ 2)) (Ioi 0) volume := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hc₀ (s := 4) (by norm_num)).congr_fun
      (fun rb _ ↦ by norm_cast) measurableSet_Ioi
  exact (h1.add h4).const_mul C

/-- Joint Fréchet derivative of the single-block outage integral
$(\tilde{\sigma}^2, |\delta|) \mapsto J_b(\tilde{\sigma}^2, |\delta|)$ under the integral sign on
$(0, \infty)$ for $\tilde{\sigma}^2 > 0$, $\mu_b \ne 0$, $|\mu_b| < 1$, and
$\gamma_{\mathrm{th}} > 0$. -/
theorem hasFDerivAt_blockOutageIntegral (Lb : ℕ) {σTildeSq μb absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hγ : 0 < γth) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦ blockOutageIntegral Lb p.1 μb p.2 γth)
      (blockOutageDerivSigma Lb σTildeSq μb absDelta γth •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        blockOutageDerivDelta Lb σTildeSq μb absDelta γth •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (σTildeSq, absDelta) := by
  let F : ℝ × ℝ → ℝ → ℝ := fun p rb ↦
    blockCommonEnvelopePDF p.1 μb p.2 rb *
      (1 - marcumQ1 (marcumScale p.1 μb * rb)
        (Real.sqrt (2 * γth / (p.1 * (1 - μb ^ 2))))) ^ Lb
  let F' : ℝ × ℝ → ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p rb ↦
    blockOutageIntegrandDerivSigma Lb p.1 μb p.2 γth rb • ContinuousLinearMap.fst ℝ ℝ ℝ +
      blockOutageIntegrandDerivDelta Lb p.1 μb p.2 γth rb • ContinuousLinearMap.snd ℝ ℝ ℝ
  let s : Set (ℝ × ℝ) := Ioo (σTildeSq / 2) (2 * σTildeSq) ×ˢ Ioo (absDelta - 1) (absDelta + 1)
  have hs : s ∈ 𝓝 (σTildeSq, absDelta) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      (Ioo_mem_nhds (by linarith) (by linarith))
  have hp₀_mem : (σTildeSq, absDelta) ∈ s :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let v₀ := σTildeSq * μb ^ 2
  have hv₀ : 0 < v₀ := mul_pos hσ (sq_pos_of_ne_zero hμ₀)
  have hc₀ : 0 < 1 / (4 * v₀) := by positivity
  let D := |absDelta| + 1
  let κ₁ := Real.sqrt (4 / (σTildeSq * (1 - μb ^ 2)))
  let M₀ := 4 / v₀ * Real.exp (2 * D ^ 2 / v₀)
  let C₁ := 2 / σTildeSq + 4 * (1 + D ^ 2) / (σTildeSq * v₀) + 8 * D / (σTildeSq * v₀) +
    (Lb : ℝ) * (κ₁ * Real.sqrt γth / σTildeSq) * (κ₁ * Real.sqrt γth + κ₁) +
    4 * D / v₀ + 4 / v₀
  let bound : ℝ → ℝ := fun rb ↦
    (M₀ * C₁) *
      (rb * Real.exp (-(1 / (4 * v₀)) * rb ^ 2) +
        rb ^ 4 * Real.exp (-(1 / (4 * v₀)) * rb ^ 2))
  have hbound_int : IntegrableOn bound (Ioi 0) volume := integrableOn_gaussian_dom hc₀
  have hF_meas : ∀ᶠ p in 𝓝 (σTildeSq, absDelta),
      AEStronglyMeasurable (F p) (volume.restrict (Ioi 0)) := by
    refine Eventually.of_forall fun p ↦ ?_
    have hb : 0 ≤ Real.sqrt (2 * γth / (p.1 * (1 - μb ^ 2))) := Real.sqrt_nonneg _
    exact ((continuous_blockCommonEnvelopePDF_right p.1 μb p.2).mul
      ((continuous_const.sub
        ((continuous_marcumQ1_left hb).comp (continuous_const.mul continuous_id))).pow
          Lb)).aestronglyMeasurable
  have hF_int : IntegrableOn (F (σTildeSq, absDelta)) (Ioi 0) volume := by
    have h_abs := integrableOn_blockOutageIntegrand Lb hσ hμ₀ hμ (abs_nonneg absDelta) (γth := γth)
    refine h_abs.congr_fun (fun rb _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]; congr 1
    rw [blockCommonEnvelopePDF_def, blockCommonEnvelopePDF_def, sq_abs]; congr 1
    rcases abs_choice absDelta with h | h
    · rw [h]
    · rw [h, mul_neg, neg_div]
      have hneg := Real.besselI_int_neg 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2))
      norm_num at hneg; exact hneg
  have hSigma_cont := continuous_blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth
  have hDelta_cont := continuous_blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth
  have hF'_meas : AEStronglyMeasurable (F' (σTildeSq, absDelta)) (volume.restrict (Ioi 0)) :=
    ((hSigma_cont.smul continuous_const).add
      (hDelta_cont.smul continuous_const)).aestronglyMeasurable
  have h_bound_sum : ∀ rb ∈ Ioi (0 : ℝ), ∀ p ∈ s,
      |blockOutageIntegrandDerivSigma Lb p.1 μb p.2 γth rb| +
        |blockOutageIntegrandDerivDelta Lb p.1 μb p.2 γth rb| ≤ bound rb := by
    intro rb hrb ⟨σ, d⟩ hp
    have hd : |d| ≤ |absDelta| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hp.2.1, hp.2.2, neg_abs_le absDelta, le_abs_self absDelta]
    exact abs_blockOutageIntegrandDeriv_le Lb hσ hp.1.1 hp.1.2 hμ₀ hμ hd hγ hrb
  have hnorm_fst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simp [Prod.norm_def]
  have hnorm_snd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by simp [Prod.norm_def]
  have h_bound : ∀ᵐ rb ∂volume.restrict (Ioi 0), ∀ p ∈ s, ‖F' p rb‖ ≤ bound rb := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb hrb p hp
    dsimp only [F']
    calc
      ‖blockOutageIntegrandDerivSigma Lb p.1 μb p.2 γth rb • ContinuousLinearMap.fst ℝ ℝ ℝ +
          blockOutageIntegrandDerivDelta Lb p.1 μb p.2 γth rb • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
        ‖blockOutageIntegrandDerivSigma Lb p.1 μb p.2 γth rb • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
          ‖blockOutageIntegrandDerivDelta Lb p.1 μb p.2 γth rb • ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
        norm_add_le _ _
      _ = |blockOutageIntegrandDerivSigma Lb p.1 μb p.2 γth rb| *
            ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
          |blockOutageIntegrandDerivDelta Lb p.1 μb p.2 γth rb| *
            ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |blockOutageIntegrandDerivSigma Lb p.1 μb p.2 γth rb| * 1 +
          |blockOutageIntegrandDerivDelta Lb p.1 μb p.2 γth rb| * 1 := by gcongr
      _ = |blockOutageIntegrandDerivSigma Lb p.1 μb p.2 γth rb| +
          |blockOutageIntegrandDerivDelta Lb p.1 μb p.2 γth rb| := by ring
      _ ≤ bound rb := h_bound_sum rb hrb p hp
  have h_diff : ∀ᵐ rb ∂volume.restrict (Ioi 0), ∀ p ∈ s, HasFDerivAt (F · rb) (F' p rb) p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb _ ⟨σ, d⟩ hp
    exact hasFDerivAt_blockOutageIntegrand Lb (by linarith [hp.1.1]) hμ₀ hμ hγ
  have hLeibniz := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff
  have hSigma_int : IntegrableOn
      (fun rb : ℝ ↦ blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb)
      (Ioi 0) volume := by
    refine hbound_int.mono' hSigma_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb hrb
    rw [Real.norm_eq_abs]
    linarith [h_bound_sum rb hrb (σTildeSq, absDelta) hp₀_mem,
      abs_nonneg (blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb)]
  have hDelta_int : IntegrableOn
      (fun rb : ℝ ↦ blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb)
      (Ioi 0) volume := by
    refine hbound_int.mono' hDelta_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb hrb
    rw [Real.norm_eq_abs]
    linarith [h_bound_sum rb hrb (σTildeSq, absDelta) hp₀_mem,
      abs_nonneg (blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb)]
  refine (by simpa only [blockOutageIntegral_def, F] using hLeibniz :
    HasFDerivAt (fun p : ℝ × ℝ ↦ blockOutageIntegral Lb p.1 μb p.2 γth)
      (∫ rb in Ioi (0 : ℝ), F' (σTildeSq, absDelta) rb)
      (σTildeSq, absDelta)).congr_fderiv ?_
  dsimp only [F']
  rw [integral_add (hSigma_int.smul_const _) (hDelta_int.smul_const _),
    integral_smul_const, integral_smul_const,
    ← blockOutageDerivSigma_def, ← blockOutageDerivDelta_def]

/-- Leibniz differentiation under the integral sign for $\frac{\partial J_b}{\partial
\tilde{\sigma}^2}$ (Appendix A, Eq. (31)):
$$\frac{\partial J_b(\tilde{\sigma}^2, |\delta|)}{\partial \tilde{\sigma}^2} =
\int_0^\infty \frac{\partial}{\partial \tilde{\sigma}^2}\Bigl(
f_b(r_b; \tilde{\sigma}^2, |\delta|)\bigl[1 - Q_1(a(\tilde{\sigma}^2),
b(\tilde{\sigma}^2))\bigr]^{L_b}\Bigr)\,\mathrm{d}r_b.$$ -/
theorem hasDerivAt_blockOutageIntegral_sigmaTildeSq (Lb : ℕ) {σTildeSq μb absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hγ : 0 < γth) :
    HasDerivAt (fun s : ℝ ↦ blockOutageIntegral Lb s μb absDelta γth)
      (blockOutageDerivSigma Lb σTildeSq μb absDelta γth) σTildeSq := by
  have hF : HasFDerivAt (fun p : ℝ × ℝ ↦ blockOutageIntegral Lb p.1 μb p.2 γth)
      (blockOutageDerivSigma Lb σTildeSq μb absDelta γth • ContinuousLinearMap.fst ℝ ℝ ℝ +
        blockOutageDerivDelta Lb σTildeSq μb absDelta γth • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((fun s : ℝ ↦ (s, absDelta)) σTildeSq) :=
    hasFDerivAt_blockOutageIntegral Lb hσ hμ₀ hμ hγ
  have h := hF.comp_hasDerivAt σTildeSq
    (HasDerivAt.prodMk (hasDerivAt_id' σTildeSq) (hasDerivAt_const σTildeSq absDelta))
  simpa [Function.comp_def] using h

/-- Integrability of the $|\delta|$-derivative integrand `blockOutageIntegrandDerivDelta` on
$(0, \infty)$. -/
theorem integrableOn_blockOutageIntegrandDerivDelta (Lb : ℕ) {σTildeSq μb absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hγ : 0 < γth) :
    IntegrableOn
      (fun rb : ℝ ↦ blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth rb)
      (Ioi 0) volume := by
  let v₀ := σTildeSq * μb ^ 2
  have hv₀ : 0 < v₀ := mul_pos hσ (sq_pos_of_ne_zero hμ₀)
  have hc₀ : 0 < 1 / (4 * v₀) := by positivity
  let D := |absDelta| + 1
  let κ₁ := Real.sqrt (4 / (σTildeSq * (1 - μb ^ 2)))
  let M₀ := 4 / v₀ * Real.exp (2 * D ^ 2 / v₀)
  let C₁ := 2 / σTildeSq + 4 * (1 + D ^ 2) / (σTildeSq * v₀) + 8 * D / (σTildeSq * v₀) +
    (Lb : ℝ) * (κ₁ * Real.sqrt γth / σTildeSq) * (κ₁ * Real.sqrt γth + κ₁) +
    4 * D / v₀ + 4 / v₀
  have hbound_int := integrableOn_gaussian_dom (C := M₀ * C₁) hc₀
  refine hbound_int.mono'
    (continuous_blockOutageIntegrandDerivDelta Lb σTildeSq μb absDelta γth).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb hrb
  have hsum := abs_blockOutageIntegrandDeriv_le Lb hσ (by linarith : σTildeSq / 2 < σTildeSq)
    (by linarith : σTildeSq < 2 * σTildeSq) hμ₀ hμ (by linarith : |absDelta| ≤ |absDelta| + 1)
    hγ hrb
  rw [Real.norm_eq_abs]
  linarith [abs_nonneg (blockOutageIntegrandDerivSigma Lb σTildeSq μb absDelta γth rb)]

/-- Leibniz differentiation under the integral sign for $\frac{\partial J_b}{\partial |\delta|}$
(Appendix A, Eq. (32), `\label{eq:A_dPout_ddelta}`):
$$\frac{\partial J_b(\tilde{\sigma}^2, |\delta|)}{\partial |\delta|} =
\int_0^\infty f_b(r_b; \tilde{\sigma}^2, |\delta|)\left[-\frac{2|\delta|}{\tilde{\sigma}^2\mu_b^2} +
\frac{2 r_b}{\tilde{\sigma}^2\mu_b^2}\,\frac{I_1(u)}{I_0(u)}\right]
\bigl[1 - Q_1(a, b)\bigr]^{L_b}\,\mathrm{d}r_b.$$ -/
theorem hasDerivAt_blockOutageIntegral_absDelta (Lb : ℕ) {σTildeSq μb absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hγ : 0 < γth) :
    HasDerivAt (fun d : ℝ ↦ blockOutageIntegral Lb σTildeSq μb d γth)
      (blockOutageDerivDelta Lb σTildeSq μb absDelta γth) absDelta := by
  have hF : HasFDerivAt (fun p : ℝ × ℝ ↦ blockOutageIntegral Lb p.1 μb p.2 γth)
      (blockOutageDerivSigma Lb σTildeSq μb absDelta γth • ContinuousLinearMap.fst ℝ ℝ ℝ +
        blockOutageDerivDelta Lb σTildeSq μb absDelta γth • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((fun d : ℝ ↦ (σTildeSq, d)) absDelta) :=
    hasFDerivAt_blockOutageIntegral Lb hσ hμ₀ hμ hγ
  have h := hF.comp_hasDerivAt absDelta
    (HasDerivAt.prodMk (hasDerivAt_const absDelta σTildeSq) (hasDerivAt_id' absDelta))
  simpa [Function.comp_def] using h

end LeibnizBlockOutageIntegral

end Papers.arxiv_2605_22053
