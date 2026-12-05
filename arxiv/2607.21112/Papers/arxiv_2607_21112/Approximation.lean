module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "Exact ensemble
   controllability for neural differential equations via neural interpolation",
   arXiv:2607.21112, https://arxiv.org/abs/2607.21112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_21112.Auxiliary
import Mathlib.Topology.TietzeExtension

/-!
# Approximate Delta-Sequences and Uniform Convolution Approximation (`arXiv:2607.21112`)

Formalization of the approximate $\delta$-sequence and uniform convolution approximation theory on
compact subsets of $\mathrm{Fin}\, d \to \mathbb{R}$ from Section 2 of Martin Gugat,
*"Exact ensemble controllability for neural differential equations via neural interpolation"*
(`arXiv:2607.21112`).

Given $M > 0$, we normalize the depth-$2$ localized kernel $G_0(x, y)$ over the $\ell_\infty$
closed ball $B_M(y) = \{x \in \mathrm{Fin}\, d \to \mathbb{R} : \|x - y\|_\infty \le M\}$ to obtain
$\tilde G_0(x, y)$, establish its strict positivity, unit integral, two-sided normalizing integral
estimates, and uniform exponential concentration on off-diagonal annuli
$\{x \in B_M(y) : \|x - y\|_\infty \ge 1 / n\}$, and deduce uniform convergence of the neural
convolution integrals to any continuous target function on any compact set $K$ (both for globally
defined continuous functions $f : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$ and for
continuous functions $f : K \to \mathbb{R}$ via Tietze extension).

## Main declarations

- `Papers.arxiv_2607_21112.volume_closedBall_fin` and
  `Papers.arxiv_2607_21112.volume_closedBall_fin_toReal`: Lebesgue volume $(2M)^d$ of the
  $\ell_\infty$ closed ball $B_M(y)$ in $\mathrm{Fin}\, d \to \mathbb{R}$.
- `Papers.arxiv_2607_21112.normalizedKernelG0`,
  `Papers.arxiv_2607_21112.integral_kernelG0_closedBall_pos`,
  `Papers.arxiv_2607_21112.normalizedKernelG0_pos`,
  `Papers.arxiv_2607_21112.normalizedKernelG0_nonneg`, and
  `Papers.arxiv_2607_21112.integral_normalizedKernelG0_closedBall`: normalized kernel
  $\tilde G_0(x, y)$, strict positivity of the normalizing integral, positivity of $\tilde G_0$,
  and unit mass on $B_M(y)$.
- `Papers.arxiv_2607_21112.half_mul_pow_le_integral_kernelG0_closedBall`,
  `Papers.arxiv_2607_21112.integral_kernelG0_closedBall_le_two_mul_pow`, and
  `Papers.arxiv_2607_21112.kernelG0_closedBall_integral_bounds`: two-sided volume bounds on
  $\int_{B_M(y)} G_0(x, y)\, dx$.
- `Papers.arxiv_2607_21112.not_g0_unscaled_seq_le_four_exp_at_three` and
  `Papers.arxiv_2607_21112.exists_closedBall_point_not_g0_unscaled_seq_le_four_exp`:
  counterexample to the unscaled intermediate bound $g_0(\gamma_1^{(n)}(x_j - y_j), h_1^{(n)}) \le
  4 \exp(-\gamma_1^{(n)} / n)$ for $\gamma_1^{(n)} = n^2$, $h_1^{(n)} = n$ at $d = n = 3$.
- `Papers.arxiv_2607_21112.approxGamma1`, `Papers.arxiv_2607_21112.approxH1`,
  `Papers.arxiv_2607_21112.approxGamma2`, `Papers.arxiv_2607_21112.approxH2`,
  `Papers.arxiv_2607_21112.integral_normalizedKernelG0_annulus_le`, and
  `Papers.arxiv_2607_21112.tendsto_integral_normalizedKernelG0_annulus_zero`: repaired
  positive parameter sequences and uniform off-diagonal annulus concentration of $\tilde G_0$.
- `Papers.arxiv_2607_21112.tendstoUniformlyOn_integral_normalizedKernelG0`,
  `Papers.arxiv_2607_21112.tendsto_sSup_abs_sub_integral_normalizedKernelG0`,
  `Papers.arxiv_2607_21112.exists_approx_params_tendsto_sSup_zero`, and
  `Papers.arxiv_2607_21112.exists_extension_and_approx_params_tendsto_sSup_zero`: uniform
  convolution approximation on compact sets $K \subseteq \mathrm{Fin}\, d \to \mathbb{R}$.

## Source correspondence

- `\label{remark1}` and normalized kernel definition (`main__5_.tex`, Section 2):
  `Papers.arxiv_2607_21112.volume_closedBall_fin`,
  `Papers.arxiv_2607_21112.volume_closedBall_fin_toReal`,
  `Papers.arxiv_2607_21112.normalizedKernelG0`,
  `Papers.arxiv_2607_21112.integrableOn_kernelG0_closedBall`,
  `Papers.arxiv_2607_21112.integral_kernelG0_closedBall_pos`,
  `Papers.arxiv_2607_21112.normalizedKernelG0_nonneg`,
  `Papers.arxiv_2607_21112.normalizedKernelG0_pos`,
  `Papers.arxiv_2607_21112.integral_normalizedKernelG0_closedBall`,
  `Papers.arxiv_2607_21112.half_mul_pow_le_integral_kernelG0_closedBall`,
  `Papers.arxiv_2607_21112.integral_kernelG0_closedBall_le_two_mul_pow`,
  `Papers.arxiv_2607_21112.kernelG0_closedBall_integral_bounds`.
- `\label{gtildeprop}`:
  `Papers.arxiv_2607_21112.approxGamma1`,
  `Papers.arxiv_2607_21112.approxH1`,
  `Papers.arxiv_2607_21112.approxGamma2`,
  `Papers.arxiv_2607_21112.approxH2`,
  `Papers.arxiv_2607_21112.integral_normalizedKernelG0_annulus_le`,
  `Papers.arxiv_2607_21112.tendsto_integral_normalizedKernelG0_annulus_zero`.
- `\label{convolution}`:
  `Papers.arxiv_2607_21112.bddAbove_image_abs_sub_integral_normalizedKernelG0`,
  `Papers.arxiv_2607_21112.tendstoUniformlyOn_integral_normalizedKernelG0`,
  `Papers.arxiv_2607_21112.tendsto_sSup_abs_sub_integral_normalizedKernelG0`,
  `Papers.arxiv_2607_21112.exists_approx_params_tendsto_sSup_zero`,
  `Papers.arxiv_2607_21112.exists_extension_and_approx_params_tendsto_sSup_zero`.

## Formalization Notes

- In the proof of `\label{gtildeprop}` (`main__5_.tex`, lines 1097–1098 and 1124–1128), setting
  $\gamma_1^{(n)} = n^2$ and $h_1^{(n)} = n$ and writing $1 + \cosh(h_1^{(n)}) \le 2\exp(h_1^{(n)})$
  omits the factor $2$ from $\cosh(2 h_1^{(n)})$; consequently, for $|x_j - y_j| = 1 / n$ one has
  $g_0(\gamma_1^{(n)}(x_j - y_j), h_1^{(n)}) = g_0(n, n) \ge 1 / 2$, refuting the intermediate
  inequality $g_0(\gamma_1^{(n)}(x_j - y_j), h_1^{(n)}) \le 4\exp(-\gamma_1^{(n)} / n)$ for $n \ge
  3$ (`not_g0_unscaled_seq_le_four_exp_at_three`). Scaling $\gamma_1^{(n)}$ by an additional factor
  of $2$ (`approxGamma1`) restores exponential decay at radius $1 / n$ and leaves both
  `\label{gtildeprop}` and `\label{convolution}` intact as stated.
-/

public section

namespace Papers.arxiv_2607_21112

/-! ### Volume of $\ell_\infty$ closed balls and normalized kernel `\tilde G_0` -/

/-- The Lebesgue volume of the $\ell_\infty$ closed ball $B_M(y)$ of radius $M \ge 0$ in
$\mathrm{Fin}\, d \to \mathbb{R}$ equals $\mathrm{ENNReal.ofReal}((2 M)^d)$. -/
theorem volume_closedBall_fin {d : ℕ} (y : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    MeasureTheory.volume (Metric.closedBall y M) = ENNReal.ofReal ((2 * M) ^ d) := by
  simpa [Fintype.card_fin] using Real.volume_pi_closedBall y hM

/-- The real-valued Lebesgue volume of the $\ell_\infty$ closed ball $B_M(y)$ of radius $M \ge 0$
in $\mathrm{Fin}\, d \to \mathbb{R}$ equals $(2 M)^d$. -/
theorem volume_closedBall_fin_toReal {d : ℕ} (y : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    (MeasureTheory.volume (Metric.closedBall y M)).toReal = (2 * M) ^ d := by
  rw [volume_closedBall_fin y hM, ENNReal.toReal_ofReal (by positivity)]

private lemma continuous_kernelG0_left {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (y : Fin d → ℝ) :
    Continuous (fun z ↦ kernelG0 γ₁ h₁ γ₂ h₂ z y) := by
  simp_rw [kernelG0_def, innerSum_def]
  refine ((contDiff_g0_left hh₂ (n := 0)).comp (contDiff_const.mul ?_)).continuous
  refine (ContDiff.sum fun j _ ↦ (contDiff_g0_left hh₁ (n := 0)).comp ?_).sub contDiff_const
  exact contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).sub contDiff_const)

/-- For $h_1 \neq 0$ and $h_2 \neq 0$, $z \mapsto G_0(z, y)$ is Bochner integrable on every
$\ell_\infty$ closed ball $B_M(y)$ with respect to Lebesgue measure. -/
theorem integrableOn_kernelG0_closedBall {d : ℕ} {γ₁ h₁ γ₂ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (M : ℝ) (y : Fin d → ℝ) :
    MeasureTheory.IntegrableOn (fun z ↦ kernelG0 γ₁ h₁ γ₂ h₂ z y)
      (Metric.closedBall y M) MeasureTheory.volume := by
  exact (continuous_kernelG0_left hh₁ hh₂ y).continuousOn.integrableOn_compact
    (isCompact_closedBall y M)

/-- For $M > 0$, $h_1 \neq 0$, and $h_2 > 0$, the normalizing integral
$\int_{B_M(y)} G_0(z, y)\, dz$ is strictly positive. -/
theorem integral_kernelG0_closedBall_pos {d : ℕ} {M γ₁ h₁ γ₂ h₂ : ℝ}
    (hM : 0 < M) (hh₁ : h₁ ≠ 0) (hh₂ : 0 < h₂) (y : Fin d → ℝ) :
    0 < ∫ z in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ z y := by
  have hcomp : IsCompact (Metric.closedBall y M) := isCompact_closedBall y M
  have hne : (Metric.closedBall y M).Nonempty := Metric.nonempty_closedBall.mpr hM.le
  have hcont : ContinuousOn (fun z ↦ kernelG0 γ₁ h₁ γ₂ h₂ z y) (Metric.closedBall y M) :=
    (continuous_kernelG0_left hh₁ hh₂.ne' y).continuousOn
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp.exists_isMinOn hne hcont
  set c := kernelG0 γ₁ h₁ γ₂ h₂ z₀ y
  have hc_pos : 0 < c := kernelG0_pos hh₂ z₀ y
  have hint_c : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ ↦ c)
      (Metric.closedBall y M) MeasureTheory.volume :=
    continuousOn_const.integrableOn_compact hcomp
  have hint_k : MeasureTheory.IntegrableOn (fun z ↦ kernelG0 γ₁ h₁ γ₂ h₂ z y)
      (Metric.closedBall y M) MeasureTheory.volume :=
    integrableOn_kernelG0_closedBall hh₁ hh₂.ne' M y
  have hmono : ∫ _ in Metric.closedBall y M, c ≤
      ∫ z in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ z y :=
    MeasureTheory.setIntegral_mono_on hint_c hint_k Metric.isClosed_closedBall.measurableSet
      fun z hz ↦ hz₀_min hz
  have hconst : ∫ _ in Metric.closedBall y M, c = ((2 * M) ^ d) * c := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
      volume_closedBall_fin_toReal y hM.le, smul_eq_mul]
  have hpos : 0 < ((2 * M) ^ d) * c := by positivity
  linarith

/-- Normalized localized kernel
$\tilde G_0(x, y) = \left(\int_{B_M(y)} G_0(z, y)\, dz\right)^{-1} G_0(x, y)$ on the
$\ell_\infty$ closed ball $B_M(y)$. -/
noncomputable def normalizedKernelG0 {d : ℕ} (M γ₁ h₁ γ₂ h₂ : ℝ) (x y : Fin d → ℝ) : ℝ :=
  (∫ z in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ z y)⁻¹ * kernelG0 γ₁ h₁ γ₂ h₂ x y

/-- Definitional unfolding of `normalizedKernelG0`. -/
theorem normalizedKernelG0_def {d : ℕ} (M γ₁ h₁ γ₂ h₂ : ℝ) (x y : Fin d → ℝ) :
    normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y =
      (∫ z in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ z y)⁻¹ * kernelG0 γ₁ h₁ γ₂ h₂ x y := by
  rfl

/-- Continuity of $x \mapsto \tilde G_0(x, y)$ whenever $h_1 \neq 0$ and $h_2 \neq 0$. -/
theorem continuous_normalizedKernelG0_left {d : ℕ} (M : ℝ) {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (y : Fin d → ℝ) :
    Continuous (fun x ↦ normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y) := by
  simp_rw [normalizedKernelG0_def]
  exact continuous_const.mul (continuous_kernelG0_left hh₁ hh₂ y)

/-- Bochner integrability of $x \mapsto \tilde G_0(x, y)$ on $B_M(y)$ whenever $h_1 \neq 0$ and
$h_2 \neq 0$. -/
theorem integrableOn_normalizedKernelG0_closedBall {d : ℕ} (M : ℝ) {γ₁ h₁ γ₂ h₂ : ℝ}
    (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (y : Fin d → ℝ) :
    MeasureTheory.IntegrableOn (fun x ↦ normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y)
      (Metric.closedBall y M) MeasureTheory.volume :=
  (continuous_normalizedKernelG0_left M hh₁ hh₂ y).continuousOn.integrableOn_compact
    (isCompact_closedBall y M)

/-- Strict positivity of $\tilde G_0(x, y)$ for all $x, y \in \mathrm{Fin}\, d \to \mathbb{R}$
when $M > 0$, $h_1 \neq 0$, and $h_2 > 0$. -/
theorem normalizedKernelG0_pos {d : ℕ} {M γ₁ h₁ γ₂ h₂ : ℝ}
    (hM : 0 < M) (hh₁ : h₁ ≠ 0) (hh₂ : 0 < h₂) (x y : Fin d → ℝ) :
    0 < normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y := by
  rw [normalizedKernelG0_def]
  exact mul_pos (inv_pos.mpr (integral_kernelG0_closedBall_pos hM hh₁ hh₂ y))
    (kernelG0_pos hh₂ x y)

/-- Nonnegativity of $\tilde G_0(x, y)$ for all $x, y \in \mathrm{Fin}\, d \to \mathbb{R}$ when
$M > 0$, $h_1 \neq 0$, and $h_2 > 0$. -/
theorem normalizedKernelG0_nonneg {d : ℕ} {M γ₁ h₁ γ₂ h₂ : ℝ}
    (hM : 0 < M) (hh₁ : h₁ ≠ 0) (hh₂ : 0 < h₂) (x y : Fin d → ℝ) :
    0 ≤ normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y :=
  (normalizedKernelG0_pos hM hh₁ hh₂ x y).le

/-- Unit normalization $\int_{B_M(y)} \tilde G_0(x, y)\, dx = 1$ when $M > 0$, $h_1 \neq 0$, and
$h_2 > 0$. -/
theorem integral_normalizedKernelG0_closedBall {d : ℕ} {M γ₁ h₁ γ₂ h₂ : ℝ}
    (hM : 0 < M) (hh₁ : h₁ ≠ 0) (hh₂ : 0 < h₂) (y : Fin d → ℝ) :
    ∫ x in Metric.closedBall y M, normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y = 1 := by
  simp_rw [normalizedKernelG0_def]
  rw [MeasureTheory.integral_const_mul,
    inv_mul_cancel₀ (integral_kernelG0_closedBall_pos hM hh₁ hh₂ y).ne']

/-! ### Two-sided bounds on the normalizing integral -/

/-- Upper bound $\int_{B_M(y)} G_0(x, y)\, dx \le (2 M)^d$ for $M \ge 0$, $h_1 \neq 0$, and
$h_2 > 0$. -/
theorem integral_kernelG0_closedBall_le_two_mul_pow {d : ℕ} {M γ₁ h₁ γ₂ h₂ : ℝ}
    (hM : 0 ≤ M) (hh₁ : h₁ ≠ 0) (hh₂ : 0 < h₂) (y : Fin d → ℝ) :
    ∫ x in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ x y ≤ (2 * M) ^ d := by
  have hcomp : IsCompact (Metric.closedBall y M) := isCompact_closedBall y M
  have hint_k :=
    integrableOn_kernelG0_closedBall (γ₁ := γ₁) (γ₂ := γ₂) hh₁ hh₂.ne' M y
  have hint_one : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ ↦ (1 : ℝ))
      (Metric.closedBall y M) MeasureTheory.volume :=
    continuousOn_const.integrableOn_compact hcomp
  have hle : ∫ x in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ x y ≤
      ∫ _ in Metric.closedBall y M, (1 : ℝ) :=
    MeasureTheory.setIntegral_mono_on hint_k hint_one Metric.isClosed_closedBall.measurableSet
      fun x _ ↦ kernelG0_le_one hh₂ x y
  have hone : ∫ _ in Metric.closedBall y M, (1 : ℝ) = (2 * M) ^ d := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
      volume_closedBall_fin_toReal y hM, smul_eq_mul, mul_one]
  exact hle.trans_eq hone

/-- Lower bound $\frac{1}{2}\left(2 \frac{h_1}{\gamma_1 d}\right)^d \le
\int_{B_M(y)} G_0(x, y)\, dx$ when $d \ge 1$, $\gamma_1, \gamma_2 > 0$, $h_1 \ge d / 2$,
$h_1 / (\gamma_1 d) \le M$, and
$h_2 = \frac{d}{d + 1}\left(1 - \frac{d}{\cosh(2 h_1)}\right)\gamma_2$. -/
theorem half_mul_pow_le_integral_kernelG0_closedBall {d : ℕ} (hd : 1 ≤ d)
    {M γ₁ h₁ γ₂ h₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hh₁ : (d : ℝ) / 2 ≤ h₁) (hrM : h₁ / (γ₁ * (d : ℝ)) ≤ M)
    (hh₂ : h₂ = ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * h₁)) * γ₂)
    (y : Fin d → ℝ) :
    ((1 : ℝ) / 2) * (2 * (h₁ / (γ₁ * (d : ℝ)))) ^ d ≤
      ∫ x in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ x y := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hh₁_pos : 0 < h₁ := by linarith
  set lam := h₁ / γ₁
  have hlam_pos : 0 < lam := div_pos hh₁_pos hγ₁
  have hlam_mul : lam * 1 * γ₁ = h₁ := by
    dsimp [lam]
    field_simp [hγ₁.ne']
  have hh₂_eq : h₂ = h2Param d lam 1 γ₁ γ₂ := by
    rw [hh₂, h2Param_def]
    have h2 : 2 * lam * 1 * γ₁ = 2 * h₁ := by linarith
    rw [h2]
  have hh₁_lam : (d : ℝ) / 2 ≤ lam * 1 * γ₁ := hlam_mul.symm ▸ hh₁
  have hh₂_pos : 0 < h₂ := hh₂_eq ▸ h2Param_pos hd hh₁_lam hγ₂
  set r := h₁ / (γ₁ * (d : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_eq : r = lam * 1 / (d : ℝ) := by
    dsimp [r, lam]
    ring
  have hcomp_r : IsCompact (Metric.closedBall y r) := isCompact_closedBall y r
  have hint_half : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ ↦ (1 : ℝ) / 2)
      (Metric.closedBall y r) MeasureTheory.volume :=
    continuousOn_const.integrableOn_compact hcomp_r
  have hint_M :=
    integrableOn_kernelG0_closedBall (γ₁ := γ₁) (γ₂ := γ₂) hh₁_pos.ne' hh₂_pos.ne' M y
  have hint_r : MeasureTheory.IntegrableOn (fun x ↦ kernelG0 γ₁ h₁ γ₂ h₂ x y)
      (Metric.closedBall y r) MeasureTheory.volume :=
    hint_M.mono_set (Metric.closedBall_subset_closedBall hrM)
  have hlower_r : ∫ _ in Metric.closedBall y r, ((1 : ℝ) / 2) ≤
      ∫ x in Metric.closedBall y r, kernelG0 γ₁ h₁ γ₂ h₂ x y := by
    refine MeasureTheory.setIntegral_mono_on hint_half hint_r
      Metric.isClosed_closedBall.measurableSet fun x hx ↦ ?_
    have hx_norm : ‖x - y‖ ≤ lam * 1 / (d : ℝ) := by
      rw [← hr_eq]
      exact mem_closedBall_iff_norm.mp hx
    have hbound := half_le_kernelG0_of_norm_le hd hlam_pos zero_lt_one hγ₁ hγ₂ hh₁_lam hx_norm
    rwa [hlam_mul, ← hh₂_eq] at hbound
  have hmono_M : ∫ x in Metric.closedBall y r, kernelG0 γ₁ h₁ γ₂ h₂ x y ≤
      ∫ x in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ x y := by
    refine MeasureTheory.setIntegral_mono_set hint_M ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦ kernelG0_nonneg hh₂_pos x y
    · exact Filter.Eventually.of_forall fun x hx ↦ Metric.closedBall_subset_closedBall hrM hx
  have hconst_r : ∫ _ in Metric.closedBall y r, ((1 : ℝ) / 2) =
      ((1 : ℝ) / 2) * (2 * r) ^ d := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
      volume_closedBall_fin_toReal y hr_pos.le, smul_eq_mul, mul_comm]
  linarith

/-- Combined two-sided bounds
$\frac{1}{2}\left(2 \frac{h_1}{\gamma_1 d}\right)^d \le \int_{B_M(y)} G_0(x, y)\, dx \le (2 M)^d$
under the parameter regime $d \ge 1$, $\gamma_1, \gamma_2 > 0$, $h_1 \ge d / 2$,
$h_1 / (\gamma_1 d) \le M$, and
$h_2 = \frac{d}{d + 1}\left(1 - \frac{d}{\cosh(2 h_1)}\right)\gamma_2$. -/
theorem kernelG0_closedBall_integral_bounds {d : ℕ} (hd : 1 ≤ d)
    {M γ₁ h₁ γ₂ h₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hh₁ : (d : ℝ) / 2 ≤ h₁) (hrM : h₁ / (γ₁ * (d : ℝ)) ≤ M)
    (hh₂ : h₂ = ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * h₁)) * γ₂)
    (y : Fin d → ℝ) :
    ((1 : ℝ) / 2) * (2 * (h₁ / (γ₁ * (d : ℝ)))) ^ d ≤
      ∫ x in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ x y ∧
    ∫ x in Metric.closedBall y M, kernelG0 γ₁ h₁ γ₂ h₂ x y ≤ (2 * M) ^ d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hh₁_pos : 0 < h₁ := by linarith
  have hr_pos : 0 < h₁ / (γ₁ * (d : ℝ)) := by positivity
  have hM_nonneg : 0 ≤ M := hr_pos.le.trans hrM
  have hh₂_pos : 0 < h₂ := by
    rw [hh₂]
    have hc_pos := one_sub_div_cosh_pos hd hh₁
    positivity
  exact ⟨half_mul_pow_le_integral_kernelG0_closedBall hd hγ₁ hγ₂ hh₁ hrM hh₂ y,
    integral_kernelG0_closedBall_le_two_mul_pow hM_nonneg hh₁_pos.ne' hh₂_pos y⟩

/-! ### Counterexample to the unscaled intermediate bound for $\gamma_1^{(n)} = n^2$ -/

/-- Counterexample at $n = 3$ to the intermediate estimate
$g_0(\gamma_1^{(n)}(x_j - y_j), h_1^{(n)}) \le 4 \exp(-\gamma_1^{(n)} / n)$ for the unscaled
parameter choice $\gamma_1^{(n)} = n^2$ and $h_1^{(n)} = n$ at $|x_j - y_j| = 1 / n$:
$g_0(3, 3) \ge 1 / 2 > 4 \exp(-3)$. -/
theorem not_g0_unscaled_seq_le_four_exp_at_three :
    ¬ (g0 ((3 : ℝ) ^ 2 * ((1 : ℝ) / 3)) 3 ≤
      4 * Real.exp (-((3 : ℝ) ^ 2 * ((1 : ℝ) / 3)))) := by
  have harg : (3 : ℝ) ^ 2 * ((1 : ℝ) / 3) = 3 := by norm_num
  rw [harg]
  have hg0 : (1 : ℝ) / 2 ≤ g0 3 3 := half_le_g0_self (by norm_num)
  have hexp3 : (13 : ℝ) ≤ Real.exp 3 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
    have heval : (∑ i ∈ Finset.range 4, (3 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 13 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hexp_neg : 4 * Real.exp (-3) < (1 : ℝ) / 2 := by
    rw [Real.exp_neg]
    have he3_pos : 0 < Real.exp 3 := Real.exp_pos 3
    have hinv : (Real.exp 3)⁻¹ ≤ (13 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp3
    linarith
  linarith

/-- Genuine-carrier witness in $\mathrm{Fin}\, 3 \to \mathbb{R}$ ($d = 3$, $n = 3 \ge d$, $M = 1$,
$y = 0$) showing that $x = (1/3, 1/3, 1/3) \in B_1(0)$ satisfies $\|x - y\|_\infty \ge 1 / 3$ and
$|x_0 - y_0| \ge 1 / 3$, while $g_0(3^2 (x_0 - y_0), 3) > 4 \exp(-3^2 / 3)$. -/
theorem exists_closedBall_point_not_g0_unscaled_seq_le_four_exp :
    ∃ x : Fin 3 → ℝ,
      x ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1 ∧
      (1 : ℝ) / 3 ≤ ‖x - (0 : Fin 3 → ℝ)‖ ∧
      (1 : ℝ) / 3 ≤ |x 0 - (0 : Fin 3 → ℝ) 0| ∧
      ¬ (g0 ((3 : ℝ) ^ 2 * (x 0 - (0 : Fin 3 → ℝ) 0)) 3 ≤
        4 * Real.exp (-((3 : ℝ) ^ 2 * ((1 : ℝ) / 3)))) := by
  refine ⟨fun _ ↦ (1 : ℝ) / 3, ?_, ?_, ?_, ?_⟩
  · rw [mem_closedBall_iff_norm, sub_zero, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    norm_num
  · rw [sub_zero]
    refine le_trans ?_ (norm_le_pi_norm (fun _ : Fin 3 ↦ (1 : ℝ) / 3) 0)
    norm_num
  · norm_num
  · simpa [sub_zero] using not_g0_unscaled_seq_le_four_exp_at_three

/-! ### Repaired parameter sequences and off-diagonal annulus concentration -/

/-- Repaired inner scaling sequence $\gamma_1^{(n)} = 2 (n + d + 1)^2$. -/
def approxGamma1 (d n : ℕ) : ℝ :=
  2 * ((n : ℝ) + (d : ℝ) + 1) ^ 2

/-- Definitional unfolding of `approxGamma1`. -/
theorem approxGamma1_def (d n : ℕ) :
    approxGamma1 d n = 2 * ((n : ℝ) + (d : ℝ) + 1) ^ 2 := by
  rfl

/-- Repaired inner shift sequence $h_1^{(n)} = n + d + 1$. -/
def approxH1 (d n : ℕ) : ℝ :=
  (n : ℝ) + (d : ℝ) + 1

/-- Definitional unfolding of `approxH1`. -/
theorem approxH1_def (d n : ℕ) :
    approxH1 d n = (n : ℝ) + (d : ℝ) + 1 := by
  rfl

/-- Outer scaling sequence $\gamma_2^{(n)} = n + d + 1$. -/
def approxGamma2 (d n : ℕ) : ℝ :=
  (n : ℝ) + (d : ℝ) + 1

/-- Definitional unfolding of `approxGamma2`. -/
theorem approxGamma2_def (d n : ℕ) :
    approxGamma2 d n = (n : ℝ) + (d : ℝ) + 1 := by
  rfl

/-- Outer shift sequence
$h_2^{(n)} = \frac{d}{d + 1}\left(1 - \frac{d}{\cosh(2 h_1^{(n)})}\right)\gamma_2^{(n)}$. -/
noncomputable def approxH2 (d n : ℕ) : ℝ :=
  ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * approxH1 d n)) * approxGamma2 d n

/-- Definitional unfolding of `approxH2`. -/
theorem approxH2_def (d n : ℕ) :
    approxH2 d n =
      ((d : ℝ) / ((d : ℝ) + 1)) * (1 - (d : ℝ) / Real.cosh (2 * approxH1 d n)) *
        approxGamma2 d n := by
  rfl

/-- Strict positivity of `approxGamma1 d n` for all $d, n \in \mathbb{N}$. -/
theorem approxGamma1_pos (d n : ℕ) : 0 < approxGamma1 d n := by
  rw [approxGamma1_def]
  positivity

/-- Strict positivity of `approxH1 d n` for all $d, n \in \mathbb{N}$. -/
theorem approxH1_pos (d n : ℕ) : 0 < approxH1 d n := by
  rw [approxH1_def]
  positivity

/-- Strict positivity of `approxGamma2 d n` for all $d, n \in \mathbb{N}$. -/
theorem approxGamma2_pos (d n : ℕ) : 0 < approxGamma2 d n := by
  rw [approxGamma2_def]
  positivity

/-- Strict positivity of `approxH2 d n` whenever $d \ge 1$. -/
theorem approxH2_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) : 0 < approxH2 d n := by
  rw [approxH2_def]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hh₁_ge : (d : ℝ) / 2 ≤ approxH1 d n := by
    rw [approxH1_def]
    linarith
  have hc_pos := one_sub_div_cosh_pos hd hh₁_ge
  have hγ₂_pos := approxGamma2_pos d n
  positivity

/-- Joint strict positivity of all four parameter sequences $(\gamma_1^{(n)}, h_1^{(n)},
\gamma_2^{(n)}, h_2^{(n)})$ for every $d \ge 1$ and $n \in \mathbb{N}$. -/
theorem approxParams_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    0 < approxGamma1 d n ∧ 0 < approxH1 d n ∧ 0 < approxGamma2 d n ∧ 0 < approxH2 d n :=
  ⟨approxGamma1_pos d n, approxH1_pos d n, approxGamma2_pos d n, approxH2_pos hd n⟩

private lemma kernelG0_approxParams_le_four_mul_exp {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {x y : Fin d → ℝ} (hdist : (1 : ℝ) / (n : ℝ) ≤ ‖x - y‖) :
    kernelG0 (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) x y ≤
      4 * Real.exp (-(((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set m : ℝ := (n : ℝ) + (d : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  set lam : ℝ := 1 / (2 * m)
  have hlam_pos : 0 < lam := by positivity
  have hlam_mul : lam * 1 * approxGamma1 d n = approxH1 d n := by
    rw [approxGamma1_def, approxH1_def]
    dsimp [lam, m]
    field_simp [hm_pos.ne']
  have hh₂_eq : h2Param d lam 1 (approxGamma1 d n) (approxGamma2 d n) = approxH2 d n := by
    rw [h2Param_def, approxH2_def]
    have h2 : 2 * lam * 1 * approxGamma1 d n = 2 * approxH1 d n := by linarith
    rw [h2]
  have hh₁_ge : (d : ℝ) / 2 ≤ lam * 1 * approxGamma1 d n := by
    rw [hlam_mul, approxH1_def]
    linarith
  have hexp_2m : 8 * ((d : ℝ) + 1) < Real.exp (2 * m) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * m) 3
    have heval : (∑ i ∈ Finset.range 3, (2 * m) ^ i / (Nat.factorial i : ℝ)) =
        1 + 2 * m + 2 * m ^ 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    have hn1_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm_ge : (d : ℝ) + 2 ≤ m := by
      dsimp [m]
      linarith
    have hquad : 8 * ((d : ℝ) + 1) < 1 + 2 * m + 2 * m ^ 2 := by nlinarith
    linarith
  have hfour_exp : 4 * Real.exp (-2 * m) < 1 / (2 * ((d : ℝ) + 1)) := by
    rw [show -2 * m = -(2 * m) by ring, Real.exp_neg, lt_div_iff₀ (by positivity)]
    have hexp_pos : 0 < Real.exp (2 * m) := Real.exp_pos (2 * m)
    calc
      4 * (Real.exp (2 * m))⁻¹ * (2 * ((d : ℝ) + 1))
        = (8 * ((d : ℝ) + 1)) / Real.exp (2 * m) := by ring
      _ < 1 := (div_lt_one hexp_pos).mpr hexp_2m
  set κ := kappaParam d 2 lam 1 (approxGamma1 d n)
  have hκ_prod : κ * approxH2 d n = (1 - 4 * Real.exp (-2 * m)) * m - approxH2 d n := by
    have hc_pos : 0 < 1 - (d : ℝ) / Real.cosh (2 * approxH1 d n) :=
      one_sub_div_cosh_pos hd (hlam_mul ▸ hh₁_ge)
    have h2 : 2 * lam * 1 * approxGamma1 d n = 2 * approxH1 d n := by linarith
    have hexp_arg : -2 * ((2 : ℝ) - 1) * lam * 1 * approxGamma1 d n = -2 * m := by
      have : lam * 1 * approxGamma1 d n = m := by
        rw [hlam_mul, approxH1_def]
      linarith
    dsimp [κ]
    rw [kappaParam_def, hexp_arg, h2, approxH2_def, approxGamma2_def]
    dsimp [m]
    generalize 1 - (d : ℝ) / Real.cosh (2 * approxH1 d n) = c₀ at hc_pos ⊢
    field_simp [hd_pos.ne', hc_pos.ne']
  have hh₂_lt : approxH2 d n < ((d : ℝ) / ((d : ℝ) + 1)) * m := by
    rw [approxH2_def, approxGamma2_def]
    dsimp [m]
    have hdiv_pos : 0 < (d : ℝ) / Real.cosh (2 * approxH1 d n) :=
      div_pos hd_pos (Real.cosh_pos _)
    have hsub_lt : 1 - (d : ℝ) / Real.cosh (2 * approxH1 d n) < 1 := by linarith
    have hfac_pos : 0 < ((d : ℝ) / ((d : ℝ) + 1)) * ((n : ℝ) + (d : ℝ) + 1) := by positivity
    nlinarith
  have hκh₂_gt : m / (2 * ((d : ℝ) + 1)) < κ * approxH2 d n := by
    have hcoef : 1 / (2 * ((d : ℝ) + 1)) <
        1 - 4 * Real.exp (-2 * m) - (d : ℝ) / ((d : ℝ) + 1) := by
      have hid : 1 - (d : ℝ) / ((d : ℝ) + 1) = 2 * (1 / (2 * ((d : ℝ) + 1))) := by
        field_simp
        ring
      linarith
    have hmul : (1 / (2 * ((d : ℝ) + 1))) * m <
        (1 - 4 * Real.exp (-2 * m) - (d : ℝ) / ((d : ℝ) + 1)) * m :=
      mul_lt_mul_of_pos_right hcoef hm_pos
    have hdiv_eq : m / (2 * ((d : ℝ) + 1)) = (1 / (2 * ((d : ℝ) + 1))) * m := by ring
    have hsub_eq : (1 - 4 * Real.exp (-2 * m) - (d : ℝ) / ((d : ℝ) + 1)) * m =
        (1 - 4 * Real.exp (-2 * m)) * m - ((d : ℝ) / ((d : ℝ) + 1)) * m := by ring
    rw [hdiv_eq, hκ_prod]
    linarith
  have hh₂_pos : 0 < approxH2 d n := approxH2_pos hd n
  have hκ_pos : 0 < κ := by
    have hpos : 0 < κ * approxH2 d n :=
      (by positivity : 0 < m / (2 * ((d : ℝ) + 1))).trans hκh₂_gt
    exact (mul_pos_iff_of_pos_right hh₂_pos).mp hpos
  have hdist_lam : 2 * lam * 1 ≤ ‖x - y‖ := by
    have h1 : 2 * lam * 1 = 1 / m := by
      dsimp [lam]
      field_simp [hm_pos.ne']
    rw [h1]
    have hnm : (n : ℝ) ≤ m := by
      dsimp [m]
      linarith
    exact (one_div_le_one_div_of_le hn_pos hnm).trans hdist
  have hdecay := kernelG0_le_four_mul_exp_of_norm_ge hd one_lt_two hlam_pos zero_lt_one
    (approxGamma1_pos d n) (approxGamma2_pos d n) hh₁_ge hκ_pos hdist_lam
  rw [hlam_mul, hh₂_eq] at hdecay
  refine hdecay.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  change -2 * κ * approxH2 d n ≤ -(((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1))
  have h2 : ((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1) = 2 * (m / (2 * ((d : ℝ) + 1))) := by
    dsimp [m]
    field_simp
  have h3 : -2 * κ * approxH2 d n = -(2 * (κ * approxH2 d n)) := by ring
  linarith

private lemma measurableSet_annulus {d : ℕ} (y : Fin d → ℝ) (M r : ℝ) :
    MeasurableSet {x ∈ Metric.closedBall y M | r ≤ ‖x - y‖} := by
  have hclosed : IsClosed {x : Fin d → ℝ | r ≤ ‖x - y‖} :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  exact (Metric.isClosed_closedBall.inter hclosed).measurableSet

/-- Uniform quantitative upper bound (independent of the center $y \in \mathrm{Fin}\, d \to
\mathbb{R}$) on the off-diagonal annulus integral of $\tilde G_0$ for $d \ge 1$, $M > 0$,
$n \ge 1$, and $1 / (2 M d) \le n + d + 1$. -/
theorem integral_normalizedKernelG0_annulus_le {d n : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M)
    (hn : 1 ≤ n) (hMn : 1 / (2 * M * (d : ℝ)) ≤ (n : ℝ) + (d : ℝ) + 1)
    (y : Fin d → ℝ) :
    ∫ x in {x ∈ Metric.closedBall y M | (1 : ℝ) / (n : ℝ) ≤ ‖x - y‖},
      normalizedKernelG0 M (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n)
        (approxH2 d n) x y ≤
      8 * (2 * M * (d : ℝ)) ^ d * ((n : ℝ) + (d : ℝ) + 1) ^ d *
        Real.exp (-(((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  set m : ℝ := (n : ℝ) + (d : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  set A : Set (Fin d → ℝ) := {x ∈ Metric.closedBall y M | (1 : ℝ) / (n : ℝ) ≤ ‖x - y‖}
  have hA_sub : A ⊆ Metric.closedBall y M := fun _ hx ↦ hx.1
  have hA_meas : MeasurableSet A := measurableSet_annulus y M ((1 : ℝ) / (n : ℝ))
  have hh₁_pos := approxH1_pos d n
  have hh₂_pos := approxH2_pos hd n
  have hint_A : MeasureTheory.IntegrableOn
      (fun x ↦ kernelG0 (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) x y)
      A MeasureTheory.volume :=
    (integrableOn_kernelG0_closedBall hh₁_pos.ne' hh₂_pos.ne' M y).mono_set hA_sub
  set B : ℝ := 4 * Real.exp (-(m / ((d : ℝ) + 1)))
  have hB_pos : 0 < B := by positivity
  have hint_B_M : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ ↦ B)
      (Metric.closedBall y M) MeasureTheory.volume :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall y M)
  have hint_B_A : MeasureTheory.IntegrableOn (fun _ : Fin d → ℝ ↦ B) A MeasureTheory.volume :=
    hint_B_M.mono_set hA_sub
  have hnum_le_A :
      ∫ x in A, kernelG0 (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) x y ≤
        ∫ _ in A, B :=
    MeasureTheory.setIntegral_mono_on hint_A hint_B_A hA_meas fun x hx ↦
      kernelG0_approxParams_le_four_mul_exp hd hn hx.2
  have hnum_le_M : ∫ _ in A, B ≤ ∫ _ in Metric.closedBall y M, B := by
    refine MeasureTheory.setIntegral_mono_set hint_B_M ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ hB_pos.le
    · exact Filter.Eventually.of_forall hA_sub
  have hconst_B : ∫ _ in Metric.closedBall y M, B = (2 * M) ^ d * B := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
      volume_closedBall_fin_toReal y hM.le, smul_eq_mul]
  have hnum_bound :
      ∫ x in A, kernelG0 (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) x y ≤
        (2 * M) ^ d * B :=
    (hnum_le_A.trans hnum_le_M).trans_eq hconst_B
  have hr_eq : approxH1 d n / (approxGamma1 d n * (d : ℝ)) = 1 / (2 * m * (d : ℝ)) := by
    rw [approxH1_def, approxGamma1_def]
    dsimp [m]
    field_simp [hm_pos.ne', hd_pos.ne']
  have hrM : approxH1 d n / (approxGamma1 d n * (d : ℝ)) ≤ M := by
    rw [hr_eq, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hMn (by positivity : 0 ≤ 2 * M * (d : ℝ))
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hh₁_ge : (d : ℝ) / 2 ≤ approxH1 d n := by
    rw [approxH1_def]
    linarith
  have hden_ge := half_mul_pow_le_integral_kernelG0_closedBall hd (approxGamma1_pos d n)
    (approxGamma2_pos d n) hh₁_ge hrM (approxH2_def d n) y
  have hden_pos := integral_kernelG0_closedBall_pos
    (γ₁ := approxGamma1 d n) (γ₂ := approxGamma2 d n) hM hh₁_pos.ne' hh₂_pos y
  have hlow_simp : ((1 : ℝ) / 2) * (2 * (approxH1 d n / (approxGamma1 d n * (d : ℝ)))) ^ d =
      1 / (2 * (m * (d : ℝ)) ^ d) := by
    have htwo_div : 2 * (1 / (2 * m * (d : ℝ))) = (m * (d : ℝ))⁻¹ := by
      field_simp [hm_pos.ne', hd_pos.ne']
    rw [hr_eq, htwo_div, inv_pow]
    ring
  rw [hlow_simp] at hden_ge
  have hlow_pos : 0 < 1 / (2 * (m * (d : ℝ)) ^ d) := by positivity
  simp_rw [normalizedKernelG0_def]
  rw [MeasureTheory.integral_const_mul]
  have hinv_le : (∫ z in Metric.closedBall y M,
      kernelG0 (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) z y)⁻¹ ≤
      2 * (m * (d : ℝ)) ^ d := by
    have := inv_anti₀ hlow_pos hden_ge
    rwa [one_div, inv_inv] at this
  have hnum_nonneg : 0 ≤ ∫ x in A,
      kernelG0 (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) x y :=
    MeasureTheory.setIntegral_nonneg hA_meas fun x _ ↦ kernelG0_nonneg hh₂_pos x y
  calc
    (∫ z in Metric.closedBall y M,
        kernelG0 (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) z y)⁻¹ *
      ∫ x in A, kernelG0 (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) x y
      ≤ (2 * (m * (d : ℝ)) ^ d) * ((2 * M) ^ d * B) :=
        mul_le_mul hinv_le hnum_bound hnum_nonneg (by positivity)
    _ = 8 * (2 * M * (d : ℝ)) ^ d * m ^ d * Real.exp (-(m / ((d : ℝ) + 1))) := by
        dsimp [B]
        rw [mul_pow, mul_pow, mul_pow]
        ring

private lemma tendsto_approxAnnulusBound_zero (d : ℕ) (M : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ 8 * (2 * M * (d : ℝ)) ^ d * ((n : ℝ) + (d : ℝ) + 1) ^ d *
        Real.exp (-(((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1))))
      Filter.atTop (nhds 0) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  set u : ℕ → ℝ := fun n ↦ ((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1)
  have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop := by
    have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + ((d : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop ((d : ℝ) + 1) tendsto_natCast_atTop_atTop
    have heq : u = fun n : ℕ ↦ ((n : ℝ) + ((d : ℝ) + 1)) / ((d : ℝ) + 1) := by
      ext n
      dsimp [u]
      ring
    rw [heq]
    exact hadd.atTop_div_const hd1_pos
  have hpow_exp : Filter.Tendsto (fun n : ℕ ↦ u n ^ d * Real.exp (-u n)) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hu_top
  have hrew : (fun n : ℕ ↦ 8 * (2 * M * (d : ℝ)) ^ d * ((n : ℝ) + (d : ℝ) + 1) ^ d *
        Real.exp (-(((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1)))) =
      fun n : ℕ ↦ (8 * (2 * M * (d : ℝ)) ^ d * ((d : ℝ) + 1) ^ d) *
        (u n ^ d * Real.exp (-u n)) := by
    ext n
    have hm_pow : ((n : ℝ) + (d : ℝ) + 1) ^ d = ((d : ℝ) + 1) ^ d * u n ^ d := by
      have hm : (n : ℝ) + (d : ℝ) + 1 = ((d : ℝ) + 1) * u n := by
        dsimp [u]
        field_simp [hd1_pos.ne']
      rw [hm, mul_pow]
    have hu_eq : ((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1) = u n := rfl
    rw [hm_pow, hu_eq]
    ring
  rw [hrew]
  simpa using tendsto_const_nhds.mul hpow_exp

/-- Off-diagonal annulus concentration of the normalized kernel $\tilde G_0$: for $d \ge 1$,
$M > 0$, and $y \in \mathrm{Fin}\, d \to \mathbb{R}$,
$\lim_{n \to \infty} \int_{\{x \in B_M(y) : \|x - y\|_\infty \ge 1 / n\}} \tilde G_0^{(n)}(x, y)\,
dx = 0$. -/
theorem tendsto_integral_normalizedKernelG0_annulus_zero {d : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M)
    (y : Fin d → ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ x in {x ∈ Metric.closedBall y M | (1 : ℝ) / (n : ℝ) ≤ ‖x - y‖},
        normalizedKernelG0 M (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n)
          (approxH2 d n) x y)
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_approxAnnulusBound_zero d M) ?_ ?_
  · filter_upwards with n
    exact MeasureTheory.setIntegral_nonneg (measurableSet_annulus y M ((1 : ℝ) / (n : ℝ)))
      fun x _ ↦ normalizedKernelG0_nonneg hM (approxH1_pos d n).ne' (approxH2_pos hd n) x y
  · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (1 / (2 * M * (d : ℝ)))
    filter_upwards [Filter.eventually_ge_atTop (max 1 N₀)] with n hn
    have hn1 : 1 ≤ n := le_of_max_le_left hn
    have hnN₀ : N₀ ≤ n := le_of_max_le_right hn
    have hMn : 1 / (2 * M * (d : ℝ)) ≤ (n : ℝ) + (d : ℝ) + 1 := by
      have hcast : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₀
      linarith
    exact integral_normalizedKernelG0_annulus_le hd hM hn1 hMn y

/-! ### Uniform convolution approximation on compact sets -/

/-- For any compact $K \subseteq \mathrm{Fin}\, d \to \mathbb{R}$, $M > 0$, $h_1 \neq 0$,
$h_2 > 0$, and continuous $f : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$, the uniform
approximation error set $\{|f(y) - \int_{B_M(y)} f(x) \tilde G_0(x, y)\, dx| : y \in K\}$ is
bounded above. -/
theorem bddAbove_image_abs_sub_integral_normalizedKernelG0 {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) {M γ₁ h₁ γ₂ h₂ : ℝ} (hM : 0 < M) (hh₁ : h₁ ≠ 0) (hh₂ : 0 < h₂)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    BddAbove ((fun y ↦ |f y - ∫ x in Metric.closedBall y M,
      f x * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y|) '' K) := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  set R' : ℝ := max R 0 + M
  have hcomp_B : IsCompact (Metric.closedBall (0 : Fin d → ℝ) R') :=
    isCompact_closedBall 0 R'
  obtain ⟨C, hC⟩ := hcomp_B.exists_bound_of_continuousOn hf.continuousOn
  set C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  refine ⟨2 * C', ?_⟩
  rintro _ ⟨y, hyK, rfl⟩
  have hyR : ‖y‖ ≤ max R 0 := by
    have hy0 := mem_closedBall_iff_norm.mp (hKR hyK)
    rw [sub_zero] at hy0
    exact hy0.trans (le_max_left R 0)
  have hyB : y ∈ Metric.closedBall (0 : Fin d → ℝ) R' := by
    rw [mem_closedBall_iff_norm, sub_zero]
    linarith
  have hfy : |f y| ≤ C' := by
    have := hC y hyB
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left C 0)
  have hint_prod : MeasureTheory.IntegrableOn
      (fun x ↦ f x * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y)
      (Metric.closedBall y M) MeasureTheory.volume :=
    (hf.mul (continuous_normalizedKernelG0_left M hh₁ hh₂.ne' y)).continuousOn.integrableOn_compact
      (isCompact_closedBall y M)
  have hint_bound : MeasureTheory.IntegrableOn
      (fun x ↦ C' * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y)
      (Metric.closedBall y M) MeasureTheory.volume :=
    (continuous_const.mul
      (continuous_normalizedKernelG0_left M hh₁ hh₂.ne' y)).continuousOn.integrableOn_compact
      (isCompact_closedBall y M)
  have hint_norm : |∫ x in Metric.closedBall y M, f x * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y| ≤
      C' := by
    calc
      |∫ x in Metric.closedBall y M, f x * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y|
        = ‖∫ x in Metric.closedBall y M, f x * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Metric.closedBall y M, ‖f x * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x in Metric.closedBall y M, C' * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y := by
          refine MeasureTheory.setIntegral_mono_on hint_prod.norm hint_bound
            Metric.isClosed_closedBall.measurableSet fun x hx ↦ ?_
          have hxB : x ∈ Metric.closedBall (0 : Fin d → ℝ) R' := by
            rw [mem_closedBall_iff_norm, sub_zero]
            have hxM := mem_closedBall_iff_norm.mp hx
            have htri := norm_add_le (x - y) y
            rw [sub_add_cancel] at htri
            linarith
          have hfx : |f x| ≤ C' := by
            have := hC x hxB
            rw [Real.norm_eq_abs] at this
            exact this.trans (le_max_left C 0)
          have hnn :=
            normalizedKernelG0_nonneg (γ₁ := γ₁) (γ₂ := γ₂) hM hh₁ hh₂ x y
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right hfx hnn
      _ = C' := by
          rw [MeasureTheory.integral_const_mul,
            integral_normalizedKernelG0_closedBall hM hh₁ hh₂ y, mul_one]
  calc
    |f y - ∫ x in Metric.closedBall y M, f x * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y|
      ≤ |f y| + |∫ x in Metric.closedBall y M, f x * normalizedKernelG0 M γ₁ h₁ γ₂ h₂ x y| :=
        abs_sub _ _
    _ ≤ 2 * C' := by linarith

/-- Uniform convergence on any compact set $K \subseteq \mathrm{Fin}\, d \to \mathbb{R}$ of the
normalized neural convolution integrals $\int_{B_M(y)} f(x) \tilde G_0^{(n)}(x, y)\, dx$ to any
continuous function $f : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$ when $d \ge 1$ and
$M > 0$. -/
theorem tendstoUniformlyOn_integral_normalizedKernelG0 {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {M : ℝ} (hM : 0 < M)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    TendstoUniformlyOn
      (fun (n : ℕ) (y : Fin d → ℝ) ↦ ∫ x in Metric.closedBall y M,
        f x * normalizedKernelG0 M (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n)
          (approxH2 d n) x y)
      f Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  set R' : ℝ := max R 0 + M
  set B : Set (Fin d → ℝ) := Metric.closedBall 0 R'
  have hcomp_B : IsCompact B := isCompact_closedBall 0 R'
  have hunif : UniformContinuousOn f B :=
    hcomp_B.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨C, hC⟩ := hcomp_B.exists_bound_of_continuousOn hf.continuousOn
  set C' : ℝ := max C 0 + 1
  have hC'_pos : 0 < C' := by positivity
  have hann_lim := tendsto_approxAnnulusBound_zero d M
  have hev_ann : ∀ᶠ n : ℕ in Filter.atTop,
      2 * C' * (8 * (2 * M * (d : ℝ)) ^ d * ((n : ℝ) + (d : ℝ) + 1) ^ d *
        Real.exp (-(((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1)))) < ε / 2 := by
    have hmul0 : Filter.Tendsto
        (fun n : ℕ ↦ 2 * C' * (8 * (2 * M * (d : ℝ)) ^ d * ((n : ℝ) + (d : ℝ) + 1) ^ d *
          Real.exp (-(((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1)))))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hann_lim
    exact hmul0.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / (2 * M * (d : ℝ)))
  filter_upwards [hev_ann, Filter.eventually_ge_atTop (max 1 (max N₁ N₂))] with n hn_ann hn_ge
  intro y hyK
  have hn1 : 1 ≤ n := le_of_max_le_left hn_ge
  have hnN₁ : N₁ ≤ n := le_of_max_le_left (le_of_max_le_right hn_ge)
  have hnN₂ : N₂ ≤ n := le_of_max_le_right (le_of_max_le_right hn_ge)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hinv_lt_δ : (1 : ℝ) / (n : ℝ) < δ := by
    have hgt : 1 / δ < (n : ℝ) := hN₁.trans_le (by exact_mod_cast hnN₁)
    exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hδ_pos).mp hgt |> fun h ↦ by linarith)
  have hMn : 1 / (2 * M * (d : ℝ)) ≤ (n : ℝ) + (d : ℝ) + 1 := by
    have hcast : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₂
    linarith
  have hyR : ‖y‖ ≤ max R 0 := by
    have hy0 := mem_closedBall_iff_norm.mp (hKR hyK)
    rw [sub_zero] at hy0
    exact hy0.trans (le_max_left R 0)
  have hyB : y ∈ B := by
    rw [mem_closedBall_iff_norm, sub_zero]
    linarith
  have hh₁_pos := approxH1_pos d n
  have hh₂_pos := approxH2_pos hd n
  set K_n : (Fin d → ℝ) → ℝ := fun x ↦
    normalizedKernelG0 M (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n) (approxH2 d n) x y
  have hcont_Kn : Continuous K_n :=
    continuous_normalizedKernelG0_left M hh₁_pos.ne' hh₂_pos.ne' y
  have hint_Kn : MeasureTheory.IntegrableOn K_n (Metric.closedBall y M) MeasureTheory.volume :=
    integrableOn_normalizedKernelG0_closedBall M hh₁_pos.ne' hh₂_pos.ne' y
  have hint_fy : MeasureTheory.IntegrableOn (fun x ↦ f y * K_n x)
      (Metric.closedBall y M) MeasureTheory.volume :=
    (continuous_const.mul hcont_Kn).continuousOn.integrableOn_compact (isCompact_closedBall y M)
  have hint_fx : MeasureTheory.IntegrableOn (fun x ↦ f x * K_n x)
      (Metric.closedBall y M) MeasureTheory.volume :=
    (hf.mul hcont_Kn).continuousOn.integrableOn_compact (isCompact_closedBall y M)
  have hunit : ∫ x in Metric.closedBall y M, K_n x = 1 :=
    integral_normalizedKernelG0_closedBall hM hh₁_pos.ne' hh₂_pos y
  have hdiff_eq : f y - ∫ x in Metric.closedBall y M, f x * K_n x =
      ∫ x in Metric.closedBall y M, (f y - f x) * K_n x := by
    have hfy_int : f y = ∫ x in Metric.closedBall y M, f y * K_n x := by
      rw [MeasureTheory.integral_const_mul, hunit, mul_one]
    conv_lhs => rw [hfy_int]
    rw [← MeasureTheory.integral_sub hint_fy hint_fx]
    refine MeasureTheory.setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
      fun x _ ↦ ?_
    ring
  set A : Set (Fin d → ℝ) := {x ∈ Metric.closedBall y M | (1 : ℝ) / (n : ℝ) ≤ ‖x - y‖}
  have hA_meas : MeasurableSet A := measurableSet_annulus y M ((1 : ℝ) / (n : ℝ))
  have hA_sub : A ⊆ Metric.closedBall y M := fun _ hx ↦ hx.1
  have hint_ind : MeasureTheory.IntegrableOn (Set.indicator A K_n)
      (Metric.closedBall y M) MeasureTheory.volume :=
    hint_Kn.indicator hA_meas
  have hint_maj : MeasureTheory.IntegrableOn
      (fun x ↦ (ε / 2) * K_n x + (2 * C') * Set.indicator A K_n x)
      (Metric.closedBall y M) MeasureTheory.volume :=
    (hint_Kn.const_mul (ε / 2)).add (hint_ind.const_mul (2 * C'))
  have hint_abs : MeasureTheory.IntegrableOn (fun x ↦ ‖(f y - f x) * K_n x‖)
      (Metric.closedBall y M) MeasureTheory.volume :=
    (hint_fy.sub hint_fx).congr_fun
      (fun x _ ↦ by simp only [Pi.sub_apply]; ring)
      Metric.isClosed_closedBall.measurableSet |>.norm
  have hpointwise : ∀ x ∈ Metric.closedBall y M,
      ‖(f y - f x) * K_n x‖ ≤ (ε / 2) * K_n x + (2 * C') * Set.indicator A K_n x := by
    intro x hxM
    have hKn_nn : 0 ≤ K_n x := normalizedKernelG0_nonneg hM hh₁_pos.ne' hh₂_pos x y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKn_nn]
    have hxB : x ∈ B := by
      rw [mem_closedBall_iff_norm, sub_zero]
      have hx_norm := mem_closedBall_iff_norm.mp hxM
      have htri := norm_add_le (x - y) y
      rw [sub_add_cancel] at htri
      linarith
    by_cases hx_far : (1 : ℝ) / (n : ℝ) ≤ ‖x - y‖
    · have hxA : x ∈ A := ⟨hxM, hx_far⟩
      rw [Set.indicator_of_mem hxA]
      have hfy_le : |f y| ≤ C' := by
        have := hC y hyB
        rw [Real.norm_eq_abs] at this
        linarith [le_max_left C 0]
      have hfx_le : |f x| ≤ C' := by
        have := hC x hxB
        rw [Real.norm_eq_abs] at this
        linarith [le_max_left C 0]
      have hsub_le : |f y - f x| ≤ 2 * C' := by
        calc
          |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
          _ ≤ 2 * C' := by linarith
      have h1 : |f y - f x| * K_n x ≤ (2 * C') * K_n x :=
        mul_le_mul_of_nonneg_right hsub_le hKn_nn
      have h2 : 0 ≤ (ε / 2) * K_n x := mul_nonneg (half_pos hε).le hKn_nn
      linarith
    · push Not at hx_far
      have hx_notA : x ∉ A := fun h ↦ hx_far.not_ge h.2
      rw [Set.indicator_of_notMem hx_notA, mul_zero, add_zero]
      have hdist_xy : dist y x < δ := by
        rw [dist_comm, dist_eq_norm]
        exact hx_far.trans hinv_lt_δ
      have hclose : |f y - f x| ≤ ε / 2 := by
        have := hδ y hyB x hxB hdist_xy
        rw [Real.dist_eq] at this
        exact this.le
      exact mul_le_mul_of_nonneg_right hclose hKn_nn
  have hint_le : |f y - ∫ x in Metric.closedBall y M, f x * K_n x| ≤
      (ε / 2) + (2 * C') * ∫ x in A, K_n x := by
    rw [hdiff_eq]
    calc
      |∫ x in Metric.closedBall y M, (f y - f x) * K_n x|
        = ‖∫ x in Metric.closedBall y M, (f y - f x) * K_n x‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Metric.closedBall y M, ‖(f y - f x) * K_n x‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x in Metric.closedBall y M,
            ((ε / 2) * K_n x + (2 * C') * Set.indicator A K_n x) :=
          MeasureTheory.setIntegral_mono_on hint_abs hint_maj
            Metric.isClosed_closedBall.measurableSet hpointwise
      _ = (ε / 2) + (2 * C') * ∫ x in A, K_n x := by
          rw [MeasureTheory.integral_add (hint_Kn.const_mul (ε / 2))
            (hint_ind.const_mul (2 * C')),
            MeasureTheory.integral_const_mul, hunit, mul_one,
            MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator hA_meas,
            Set.inter_eq_self_of_subset_right hA_sub]
  have hann_le := integral_normalizedKernelG0_annulus_le hd hM hn1 hMn y
  have hmul_le : (2 * C') * ∫ x in A, K_n x ≤
      2 * C' * (8 * (2 * M * (d : ℝ)) ^ d * ((n : ℝ) + (d : ℝ) + 1) ^ d *
        Real.exp (-(((n : ℝ) + (d : ℝ) + 1) / ((d : ℝ) + 1)))) :=
    mul_le_mul_of_nonneg_left hann_le (by positivity)
  rw [Real.dist_eq]
  linarith

/-- Uniform supremum convergence
$\lim_{n \to \infty} \sup_{y \in K} |f(y) - \int_{B_M(y)} f(x) \tilde G_0^{(n)}(x, y)\, dx| = 0$
on any nonempty compact set $K \subseteq \mathrm{Fin}\, d \to \mathbb{R}$ for $d \ge 1$, $M > 0$,
and continuous $f : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$. -/
theorem tendsto_sSup_abs_sub_integral_normalizedKernelG0 {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKne : K.Nonempty) {M : ℝ} (hM : 0 < M)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun n : ℕ ↦ sSup ((fun y ↦ |f y - ∫ x in Metric.closedBall y M,
        f x * normalizedKernelG0 M (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n)
          (approxH2 d n) x y|) '' K))
      Filter.atTop (nhds 0) := by
  have hunif := tendstoUniformlyOn_integral_normalizedKernelG0 hd hK hM hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
  set g : (Fin d → ℝ) → ℝ := fun y ↦ |f y - ∫ x in Metric.closedBall y M,
    f x * normalizedKernelG0 M (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n)
      (approxH2 d n) x y|
  have hbdd : BddAbove (g '' K) :=
    bddAbove_image_abs_sub_integral_normalizedKernelG0 hK hM (approxH1_pos d n).ne'
      (approxH2_pos hd n) hf
  obtain ⟨y₀, hy₀⟩ := hKne
  have hsup_nonneg : 0 ≤ sSup (g '' K) :=
    (abs_nonneg _).trans (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
  have hsup_le : sSup (g '' K) ≤ ε / 2 := by
    refine csSup_le ⟨g y₀, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hyK, rfl⟩
    have hy_lt := hn y hyK
    rw [Real.dist_eq] at hy_lt
    exact hy_lt.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith

/-- Existence of strictly positive parameter sequences
$(\gamma_1^{(n)}, h_1^{(n)}, \gamma_2^{(n)}, h_2^{(n)})$ whose normalized kernels $\tilde G_0$
approximate any continuous $f : (\mathrm{Fin}\, d \to \mathbb{R}) \to \mathbb{R}$ uniformly in
supremum norm over any nonempty compact $K \subseteq \mathrm{Fin}\, d \to \mathbb{R}$ when
$d \ge 1$ and $M > 0$. -/
theorem exists_approx_params_tendsto_sSup_zero {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKne : K.Nonempty) {M : ℝ} (hM : 0 < M)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    ∃ γ₁ h₁ γ₂ h₂ : ℕ → ℝ,
      (∀ n, 0 < γ₁ n ∧ 0 < h₁ n ∧ 0 < γ₂ n ∧ 0 < h₂ n) ∧
      (∀ n, BddAbove ((fun y ↦ |f y - ∫ x in Metric.closedBall y M,
        f x * normalizedKernelG0 M (γ₁ n) (h₁ n) (γ₂ n) (h₂ n) x y|) '' K)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ sSup ((fun y ↦ |f y - ∫ x in Metric.closedBall y M,
          f x * normalizedKernelG0 M (γ₁ n) (h₁ n) (γ₂ n) (h₂ n) x y|) '' K))
        Filter.atTop (nhds 0) :=
  ⟨approxGamma1 d, approxH1 d, approxGamma2 d, approxH2 d,
    approxParams_pos hd,
    fun n ↦ bddAbove_image_abs_sub_integral_normalizedKernelG0 hK hM
      (approxH1_pos d n).ne' (approxH2_pos hd n) hf,
    tendsto_sSup_abs_sub_integral_normalizedKernelG0 hd hK hKne hM hf⟩

/-- Uniform convolution approximation for a continuous function $f : K \to \mathbb{R}$ defined on
a nonempty compact subset $K \subseteq \mathrm{Fin}\, d \to \mathbb{R}$ ($d \ge 1$, $M > 0$): by
Tietze extension there exist a continuous extension $f_{\mathrm{ext}} : (\mathrm{Fin}\, d \to
\mathbb{R}) \to \mathbb{R}$ agreeing with $f$ on $K$ and strictly positive parameter sequences
$(\gamma_1^{(n)}, h_1^{(n)}, \gamma_2^{(n)}, h_2^{(n)})$ such that
$\sup_{y \in K} |f(y) - \int_{B_M(y)} f_{\mathrm{ext}}(x) \tilde G_0^{(n)}(x, y)\, dx| \to 0$ as
$n \to \infty$. -/
theorem exists_extension_and_approx_params_tendsto_sSup_zero {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    {f : K → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 < M) :
    ∃ (fExt : (Fin d → ℝ) → ℝ) (γ₁ h₁ γ₂ h₂ : ℕ → ℝ),
      Continuous fExt ∧
      (∀ y : K, fExt y = f y) ∧
      (∀ n, 0 < γ₁ n ∧ 0 < h₁ n ∧ 0 < γ₂ n ∧ 0 < h₂ n) ∧
      (∀ n, BddAbove ((fun y : K ↦ |f y - ∫ x in Metric.closedBall (y : Fin d → ℝ) M,
        fExt x * normalizedKernelG0 M (γ₁ n) (h₁ n) (γ₂ n) (h₂ n) x y|) '' Set.univ)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ sSup ((fun y : K ↦ |f y - ∫ x in Metric.closedBall (y : Fin d → ℝ) M,
          fExt x * normalizedKernelG0 M (γ₁ n) (h₁ n) (γ₂ n) (h₂ n) x y|) '' Set.univ))
        Filter.atTop (nhds 0) := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK.isClosed ⟨f, hf⟩
  have hg_eq : ∀ y : K, (g : (Fin d → ℝ) → ℝ) y = f y := fun y ↦
    congr_fun (congr_arg DFunLike.coe hg) y
  have himage_eq : ∀ n : ℕ,
      ((fun y : K ↦ |f y - ∫ x in Metric.closedBall (y : Fin d → ℝ) M,
        g x * normalizedKernelG0 M (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n)
          (approxH2 d n) x y|) '' Set.univ) =
      ((fun y : Fin d → ℝ ↦ |g y - ∫ x in Metric.closedBall y M,
        g x * normalizedKernelG0 M (approxGamma1 d n) (approxH1 d n) (approxGamma2 d n)
          (approxH2 d n) x y|) '' K) := by
    intro n
    ext r
    constructor
    · rintro ⟨y, _, rfl⟩
      exact ⟨y.1, y.2, by dsimp only; rw [hg_eq y]⟩
    · rintro ⟨y, hyK, rfl⟩
      exact ⟨⟨y, hyK⟩, Set.mem_univ _, by dsimp only; rw [hg_eq ⟨y, hyK⟩]⟩
  refine ⟨g, approxGamma1 d, approxH1 d, approxGamma2 d, approxH2 d,
    g.continuous, hg_eq, approxParams_pos hd, ?_, ?_⟩
  · intro n
    rw [himage_eq n]
    exact bddAbove_image_abs_sub_integral_normalizedKernelG0 hK hM
      (approxH1_pos d n).ne' (approxH2_pos hd n) g.continuous
  · simp_rw [himage_eq]
    exact tendsto_sSup_abs_sub_integral_normalizedKernelG0 hd hK hKne hM g.continuous

end Papers.arxiv_2607_21112
