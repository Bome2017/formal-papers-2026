module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14073.SCGFAndSymmetry

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Non-Equilibrium Cumulants and Homogeneous Variances

Exact cumulant equations, second-order SCGF expansions, homogeneous variances (including
local-height cumulants), and the counterexample to the $\zeta$-independence claim in Eq. (E.5)
for extended Brownian hard rods. Large-deviation asymptotics live in
`Papers.arxiv_2607_14073.LargeDeviationAsymptotics` and vacuum Gumbel scaling lives in
`Papers.arxiv_2607_14073.VacuumGumbelAsymptotics`.

## Main declarations

- `IsMeanTracerPos`, `IsMeanCurrent`, `existsUnique_meanTracerPos`, `existsUnique_meanCurrent`:
  nonlinear integral equations for the rescaled mean tracer position $\xi_0$ and integrated
  current $j_0$, unique existence, sign characterizations, and hard-rod scaling relation.
- `varianceKernelAnnealed`, `varianceKernelQuenched`, `varianceSlopeL`, `tracerVariance`,
  `currentVariance`: annealed and quenched variance kernels, slope factor $L(x)$, and
  tracer-position / integrated-current variance formulas.
- `hasDerivAt_chiAnnealed_B_zero`, `hasDerivAt_chiQuenched_B_zero`,
  `hasDerivAt_chiAnnealed_deriv_B_zero`, `hasDerivAt_chiQuenched_deriv_B_zero`: first- and
  second-order expansions of $\chi_{\mathcal{A}}$ and $\chi_{\mathcal{Q}}$ at $B = 0$.
- `isCriticalPoint2_tracerTrial_annealed_zero`, `isCriticalPoint2_tracerTrial_quenched_zero`,
  `isCriticalPoint2_currentTrial_annealed_zero`, `isCriticalPoint2_currentTrial_quenched_zero`,
  `hasDerivAt_tracerTrial_envelope_annealed`, `hasDerivAt_tracerTrial_envelope_quenched`,
  `hasDerivAt_currentTrial_envelope_annealed`, `hasDerivAt_currentTrial_envelope_quenched`,
  `hasDerivAt_tracer_mean_annealed`, `hasDerivAt_tracer_mean_quenched`,
  `hasDerivAt_current_mean_annealed`, `hasDerivAt_current_mean_quenched`,
  `hasDerivAt_tracer_variance_annealed`, `hasDerivAt_tracer_variance_quenched`,
  `hasDerivAt_current_variance_annealed`, `hasDerivAt_current_variance_quenched`: general
  non-equilibrium saddle-point critical-point, envelope, mean, and variance derivations.
- `integral_erfcHalf_mul_neg_Ioi_zero`, `varianceKernelAnnealed_zero`,
  `varianceKernelQuenched_zero`, `currentVariance_annealed_uniform`,
  `currentVariance_quenched_uniform`, `tracerVariance_annealed_uniform`,
  `tracerVariance_quenched_uniform`, `annealed_quenched_variance_sqrt_two`: exact homogeneous
  cumulants and the $\sqrt{2}$ annealed-to-quenched variance ratio.
- `localHeightMeanUniform`, `localHeightVariance`,
  `isCriticalPoint2_localHeightTrial_annealed_uniform_zero`,
  `isCriticalPoint2_localHeightTrial_quenched_uniform_zero`,
  `hasDerivAt_localHeight_mean_annealed_uniform`, `hasDerivAt_localHeight_mean_quenched_uniform`,
  `hasDerivAt_localHeight_variance_annealed_uniform`,
  `hasDerivAt_localHeight_variance_quenched_uniform`, `varianceKernelQuenched_uniform`,
  `localHeightVariance_quenched_uniform`, `localHeightVariance_annealed_uniform`,
  `localHeightVariance_annealed_uniform_gt_of_ne_zero`,
  `localHeightVariance_annealed_uniform_eq_iff`,
  `erratum_eqE5_annealed_localHeight_variance_counterexample`, `cumulants_domain_witness`:
  homogeneous local-height mean and variance, exact $\zeta$-independence in the quenched ensemble,
  sharp $\zeta$-dependent annealed variance, counterexamples to Eq. (E.5), and domain witness.

## Source correspondence

- `arXiv:2607.14073v1` (`letter.tex`, line 115, Eqs. (E.4)--(E.6), Eqs. (E.12)--(E.17);
  `supplement.tex`, Section 4, Eqs. (59)--(64)).

## Formalization notes

- Eq. (E.5) (`letter.tex`, line 254, `arXiv:2607.14073v1`) states that the homogeneous annealed
  local-height variance is $\zeta$-independent and equal to $2\bar{\rho}(1-a\bar{\rho})/\sqrt{\pi}$.
  In fact it strictly exceeds this value for all $\zeta \ne 0$; see
  `localHeightVariance_annealed_uniform`, `localHeightVariance_annealed_uniform_eq_iff`, and
  `erratum_eqE5_annealed_localHeight_variance_counterexample`, and `README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real
open scoped Interval

/-! ## Non-Equilibrium Mean Integral Equations -/

/-- Integral equation $\xi_0 = \frac{\bar{r}_- - \bar{r}_+}{\bar{r}_+} \int_{\xi_0}^\infty
H(u)\,\mathrm{d}u$ for the rescaled mean tracer position (`letter.tex`, Eq. (E.12);
`supplement.tex`, Eq. (60)). -/
def IsMeanTracerPos (rMinus rPlus ξ₀ : ℝ) : Prop :=
  ξ₀ = ((rMinus - rPlus) / rPlus) * erfcHalfTail ξ₀

theorem isMeanTracerPos_def (rMinus rPlus ξ₀ : ℝ) :
    IsMeanTracerPos rMinus rPlus ξ₀ ↔
      ξ₀ = ((rMinus - rPlus) / rPlus) * erfcHalfTail ξ₀ := by rw [IsMeanTracerPos]

@[simp]
theorem isMeanTracerPos_iff (rMinus rPlus ξ₀ : ℝ) :
    IsMeanTracerPos rMinus rPlus ξ₀ ↔
      ξ₀ = ((rMinus - rPlus) / rPlus) * erfcHalfTail ξ₀ := isMeanTracerPos_def rMinus rPlus ξ₀

/-- Integral equation $j_0 = \frac{\bar{r}_- - \bar{r}_+}{1 + a\bar{r}_+}
\int_{aj_0}^\infty H(u)\,\mathrm{d}u$ for the rescaled mean integrated current (`letter.tex`,
Eq. (E.13); `supplement.tex`, Eq. (62)). -/
def IsMeanCurrent (a rMinus rPlus j₀ : ℝ) : Prop :=
  j₀ = ((rMinus - rPlus) / (1 + a * rPlus)) * erfcHalfTail (a * j₀)

theorem isMeanCurrent_def (a rMinus rPlus j₀ : ℝ) :
    IsMeanCurrent a rMinus rPlus j₀ ↔
      j₀ = ((rMinus - rPlus) / (1 + a * rPlus)) * erfcHalfTail (a * j₀) := by rw [IsMeanCurrent]

@[simp]
theorem isMeanCurrent_iff (a rMinus rPlus j₀ : ℝ) :
    IsMeanCurrent a rMinus rPlus j₀ ↔
      j₀ = ((rMinus - rPlus) / (1 + a * rPlus)) * erfcHalfTail (a * j₀) :=
  isMeanCurrent_def a rMinus rPlus j₀

/-- Equivalence between `IsMeanTracerPos` and the $B = 0$ saddle condition
$\bar{r}_- T(\xi_0) - \bar{r}_+ T(-\xi_0) = 0$. -/
theorem isMeanTracerPos_iff_deriv_B_zero {rMinus rPlus : ℝ} (hp : rPlus ≠ 0) (ξ₀ : ℝ) :
    IsMeanTracerPos rMinus rPlus ξ₀ ↔
      rMinus * erfcHalfTail ξ₀ - rPlus * erfcHalfTail (-ξ₀) = 0 := by
  rw [isMeanTracerPos_def, show erfcHalfTail (-ξ₀) = ξ₀ + erfcHalfTail ξ₀ by
    linarith [erfcHalfTail_neg_sub ξ₀] ]
  constructor <;> intro h
  · have := congrArg (rPlus * ·) h; rw [← mul_assoc, mul_div_cancel₀ _ hp] at this; linarith
  · rw [div_mul_eq_mul_div, eq_div_iff hp]; linarith

/-- Equivalence between `IsMeanCurrent` and the $B = 0$ saddle condition
$\bar{r}_- T(aj_0) - \bar{r}_+ T(-aj_0) - j_0 = 0$. -/
theorem isMeanCurrent_iff_deriv_B_zero {a rMinus rPlus : ℝ} (hden : 1 + a * rPlus ≠ 0) (j₀ : ℝ) :
    IsMeanCurrent a rMinus rPlus j₀ ↔
      rMinus * erfcHalfTail (a * j₀) - rPlus * erfcHalfTail (-(a * j₀)) - j₀ = 0 := by
  rw [isMeanCurrent_def, show erfcHalfTail (-(a * j₀)) = a * j₀ + erfcHalfTail (a * j₀) by
    linarith [erfcHalfTail_neg_sub (a * j₀)] ]
  constructor <;> intro h
  · have := congrArg ((1 + a * rPlus) * ·) h
    rw [← mul_assoc, mul_div_cancel₀ _ hden] at this; linarith
  · rw [div_mul_eq_mul_div, eq_div_iff hden]; linarith

/-- Unified unique-root solver for $x = c \int_{kx}^\infty H(u)\,\mathrm{d}u$ when $k \ge 0$ and
$1 + ck > 0$. -/
private theorem existsUnique_fixedPoint_erfcHalfTail {c k : ℝ} (hk : 0 ≤ k)
    (hck : 0 < 1 + c * k) :
    ∃! x : ℝ, x = c * erfcHalfTail (k * x) := by
  let f : ℝ → ℝ := fun x ↦ x - c * erfcHalfTail (k * x)
  have hderiv : ∀ x : ℝ, HasDerivAt f (1 + c * k * erfcHalf (k * x)) x := fun x ↦ by
    have hk_lin : HasDerivAt (fun t : ℝ ↦ k * t) k x := by simpa using (hasDerivAt_id x).const_mul k
    exact ((hasDerivAt_id x).sub (((hasDerivAt_erfcHalfTail (k * x)).comp x hk_lin).const_mul
      c)).congr_deriv (by ring)
  have hderiv_pos : ∀ x : ℝ, 0 < 1 + c * k * erfcHalf (k * x) := fun x ↦ by
    rcases le_or_gt 0 (c * k) with h | h
    · linarith [mul_nonneg h (erfcHalf_pos (k * x)).le]
    · linarith [mul_lt_mul_of_neg_left (erfcHalf_lt_one (k * x)) h]
  have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hderiv hderiv_pos
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hex : ∃ x : ℝ, f x = 0 := by
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · let x₁ : ℝ := c * erfcHalfTail 0 / (1 + c * k)
      have hx₁_le : x₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hc_neg.le (erfcHalfTail_pos 0).le) hck.le
      have hT_le : erfcHalfTail (k * x₁) ≤ -(k * x₁) + erfcHalfTail 0 := by
        have := strictAnti_erfcHalfTail.antitone
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hk hx₁_le))
        linarith [erfcHalfTail_neg_sub (k * x₁)]
      have hfx₁ : f x₁ ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hT_le (neg_nonneg.mpr hc_neg.le)
        have hval : (1 + c * k) * x₁ = c * erfcHalfTail 0 := by dsimp [x₁]; field_simp [hck.ne']
        change x₁ - c * erfcHalfTail (k * x₁) ≤ 0; nlinarith
      have hf0 : 0 ≤ f 0 := by
        change 0 - c * erfcHalfTail (k * 0) ≥ 0; rw [mul_zero]
        linarith [mul_nonpos_of_nonpos_of_nonneg hc_neg.le (erfcHalfTail_pos 0).le]
      obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc hx₁_le hcont.continuousOn ⟨hfx₁, hf0⟩
      exact ⟨x₀, hx₀⟩
    · exact ⟨0, by simp [f]⟩
    · let x₂ : ℝ := c * erfcHalfTail 0
      have hx₂_ge : 0 ≤ x₂ := mul_nonneg hc_pos.le (erfcHalfTail_pos 0).le
      have hT_le : erfcHalfTail (k * x₂) ≤ erfcHalfTail 0 :=
        strictAnti_erfcHalfTail.antitone (mul_nonneg hk hx₂_ge)
      have hf0 : f 0 ≤ 0 := by
        change 0 - c * erfcHalfTail (k * 0) ≤ 0; rw [mul_zero]
        linarith [mul_nonneg hc_pos.le (erfcHalfTail_pos 0).le]
      have hfx₂ : 0 ≤ f x₂ := by
        change x₂ - c * erfcHalfTail (k * x₂) ≥ 0
        have := mul_le_mul_of_nonneg_left hT_le hc_pos.le; dsimp [x₂] at this ⊢; linarith
      obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc hx₂_ge hcont.continuousOn ⟨hf0, hfx₂⟩
      exact ⟨x₀, hx₀⟩
  obtain ⟨x₀, hx₀⟩ := hex
  exact ⟨x₀, sub_eq_zero.mp hx₀, fun x hx ↦ hmono.injective ((sub_eq_zero.mpr hx).trans hx₀.symm)⟩

/-- Unique existence of the mean tracer-position solution $\xi_0$ for $\bar{r}_- > 0$ and
$\bar{r}_+ > 0$ (`letter.tex`, Eq. (E.12); `supplement.tex`, Eq. (60)). -/
theorem existsUnique_meanTracerPos {rMinus rPlus : ℝ} (hm : 0 < rMinus) (hp : 0 < rPlus) :
    ∃! ξ₀ : ℝ, IsMeanTracerPos rMinus rPlus ξ₀ := by
  simp only [isMeanTracerPos_iff]
  have hck : 0 < 1 + ((rMinus - rPlus) / rPlus) * 1 := by
    rw [show 1 + ((rMinus - rPlus) / rPlus) * 1 = rMinus / rPlus by field_simp [hp.ne']; ring]
    exact div_pos hm hp
  simpa only [one_mul] using existsUnique_fixedPoint_erfcHalfTail zero_le_one hck

/-- Unique existence of the mean integrated-current solution $j_0$ for $a \ge 0$,
$\bar{r}_- \ge 0$, and $\bar{r}_+ \ge 0$ (`letter.tex`, Eq. (E.13); `supplement.tex`, Eq. (62)). -/
theorem existsUnique_meanCurrent {a rMinus rPlus : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ rMinus)
    (hp : 0 ≤ rPlus) :
    ∃! j₀ : ℝ, IsMeanCurrent a rMinus rPlus j₀ := by
  simp only [isMeanCurrent_iff]
  have hden : 0 < 1 + a * rPlus := by linarith [mul_nonneg ha hp]
  have hck : 0 < 1 + ((rMinus - rPlus) / (1 + a * rPlus)) * a := by
    rw [show 1 + ((rMinus - rPlus) / (1 + a * rPlus)) * a =
      (1 + a * rMinus) / (1 + a * rPlus) by field_simp [hden.ne']; ring]
    exact div_pos (by linarith [mul_nonneg ha hm]) hden
  exact existsUnique_fixedPoint_erfcHalfTail ha hck

/-- Sign characterization of the mean tracer position: $\xi_0 > 0 \iff \bar{r}_+ < \bar{r}_-$. -/
theorem meanTracerPos_pos_iff {rMinus rPlus ξ₀ : ℝ} (hp : 0 < rPlus)
    (h : IsMeanTracerPos rMinus rPlus ξ₀) :
    0 < ξ₀ ↔ rPlus < rMinus := by
  rw [isMeanTracerPos_def] at h
  rw [h, mul_pos_iff_of_pos_right (erfcHalfTail_pos ξ₀), div_pos_iff_of_pos_right hp, sub_pos]

/-- Zero characterization of the mean tracer position: $\xi_0 = 0 \iff \bar{r}_- = \bar{r}_+$. -/
theorem meanTracerPos_eq_zero_iff {rMinus rPlus ξ₀ : ℝ} (hp : 0 < rPlus)
    (h : IsMeanTracerPos rMinus rPlus ξ₀) :
    ξ₀ = 0 ↔ rMinus = rPlus := by
  rw [isMeanTracerPos_def] at h
  rw [h, mul_eq_zero, or_iff_left (erfcHalfTail_pos ξ₀).ne', div_eq_zero_iff,
    or_iff_left hp.ne', sub_eq_zero]

/-- Negative-sign characterization of the mean tracer position:
$\xi_0 < 0 \iff \bar{r}_- < \bar{r}_+$. -/
theorem meanTracerPos_neg_iff {rMinus rPlus ξ₀ : ℝ} (hp : 0 < rPlus)
    (h : IsMeanTracerPos rMinus rPlus ξ₀) :
    ξ₀ < 0 ↔ rMinus < rPlus := by
  rw [isMeanTracerPos_def] at h; have hT := erfcHalfTail_pos ξ₀
  refine ⟨fun hlt ↦ by_contra fun hge ↦ ?_,
    fun hlt ↦ h ▸ mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hlt) hp) hT⟩
  push Not at hge; linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hge) hp.le) hT.le]

/-- Sign characterization of the mean integrated current: $j_0 > 0 \iff \bar{r}_+ < \bar{r}_-$. -/
theorem meanCurrent_pos_iff {a rMinus rPlus j₀ : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ rPlus)
    (h : IsMeanCurrent a rMinus rPlus j₀) :
    0 < j₀ ↔ rPlus < rMinus := by
  have hden : 0 < 1 + a * rPlus := by linarith [mul_nonneg ha hp]
  rw [isMeanCurrent_def] at h
  rw [h, mul_pos_iff_of_pos_right (erfcHalfTail_pos (a * j₀)),
    div_pos_iff_of_pos_right hden, sub_pos]

/-- Zero characterization of the mean integrated current: $j_0 = 0 \iff \bar{r}_- = \bar{r}_+$. -/
theorem meanCurrent_eq_zero_iff {a rMinus rPlus j₀ : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ rPlus)
    (h : IsMeanCurrent a rMinus rPlus j₀) :
    j₀ = 0 ↔ rMinus = rPlus := by
  have hden : 0 < 1 + a * rPlus := by linarith [mul_nonneg ha hp]
  rw [isMeanCurrent_def] at h
  rw [h, mul_eq_zero, or_iff_left (erfcHalfTail_pos (a * j₀)).ne', div_eq_zero_iff,
    or_iff_left hden.ne', sub_eq_zero]

/-- Negative-sign characterization of the mean integrated current:
$j_0 < 0 \iff \bar{r}_- < \bar{r}_+$. -/
theorem meanCurrent_neg_iff {a rMinus rPlus j₀ : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ rPlus)
    (h : IsMeanCurrent a rMinus rPlus j₀) :
    j₀ < 0 ↔ rMinus < rPlus := by
  have hden : 0 < 1 + a * rPlus := by linarith [mul_nonneg ha hp]
  rw [isMeanCurrent_def] at h; have hT := erfcHalfTail_pos (a * j₀)
  refine ⟨fun hlt ↦ by_contra fun hge ↦ ?_,
    fun hlt ↦ h ▸ mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr hlt) hden) hT⟩
  push Not at hge; linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hge) hden.le) hT.le]

/-- Scaling relation reducing the mean current equation for $a \ne 0$ to the mean tracer equation
with shifted densities $1 + a\bar{r}_\mp$. -/
theorem isMeanCurrent_iff_isMeanTracerPos {a rMinus rPlus j₀ : ℝ} (ha : a ≠ 0) :
    IsMeanCurrent a rMinus rPlus j₀ ↔
      IsMeanTracerPos (1 + a * rMinus) (1 + a * rPlus) (a * j₀) := by
  rw [isMeanCurrent_def, isMeanTracerPos_def]
  have hnum : (1 + a * rMinus - (1 + a * rPlus)) / (1 + a * rPlus) =
      a * ((rMinus - rPlus) / (1 + a * rPlus)) := by ring
  rw [hnum, mul_assoc a]
  exact ⟨fun h ↦ congrArg (a * ·) h, fun h ↦ mul_left_cancel₀ ha h⟩

/-! ## Variance Kernels, Non-Equilibrium Variances & Second-Order SCGF Derivatives -/

/-- Improper integrability of $H(u)H(-u)$ on $(x, \infty)$ for every $x \in \mathbb{R}$. -/
theorem integrableOn_erfcHalf_mul_neg_Ioi (x : ℝ) :
    IntegrableOn (fun u : ℝ ↦ erfcHalf u * erfcHalf (-u)) (Ioi x) := by
  refine (integrableOn_erfcHalf_Ioi x).mono'
    ((continuous_erfcHalf.mul (continuous_erfcHalf.comp continuous_neg)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (mul_nonneg (erfcHalf_nonneg u) (erfcHalf_nonneg (-u)))]
  exact mul_le_of_le_one_right (erfcHalf_nonneg u) (erfcHalf_le_one (-u))

/-- Annealed variance kernel $K_{\mathcal{A}}(x) = \bar{r}_- \int_x^\infty H(u)\,\mathrm{d}u +
\bar{r}_+ \int_{-x}^\infty H(u)\,\mathrm{d}u$ (`letter.tex`, Eq. (E.15); `supplement.tex`,
Eq. (64)). -/
def varianceKernelAnnealed (rMinus rPlus x : ℝ) : ℝ :=
  rMinus * erfcHalfTail x + rPlus * erfcHalfTail (-x)

theorem varianceKernelAnnealed_def (rMinus rPlus x : ℝ) :
    varianceKernelAnnealed rMinus rPlus x =
      rMinus * erfcHalfTail x + rPlus * erfcHalfTail (-x) := by
  rw [varianceKernelAnnealed]

/-- Quenched variance kernel $K_{\mathcal{Q}}(x) = \bar{r}_- \int_x^\infty H(u)H(-u)\,\mathrm{d}u +
\bar{r}_+ \int_{-x}^\infty H(u)H(-u)\,\mathrm{d}u$ (`letter.tex`, Eq. (E.16); `supplement.tex`,
Eq. (64)). -/
def varianceKernelQuenched (rMinus rPlus x : ℝ) : ℝ :=
  rMinus * (∫ u in Ioi x, erfcHalf u * erfcHalf (-u)) +
    rPlus * (∫ u in Ioi (-x), erfcHalf u * erfcHalf (-u))

theorem varianceKernelQuenched_def (rMinus rPlus x : ℝ) :
    varianceKernelQuenched rMinus rPlus x =
      rMinus * (∫ u in Ioi x, erfcHalf u * erfcHalf (-u)) +
        rPlus * (∫ u in Ioi (-x), erfcHalf u * erfcHalf (-u)) := by
  rw [varianceKernelQuenched]

/-- Slope factor $L(x) = \bar{r}_- H(x) + \bar{r}_+ H(-x)$ (`letter.tex`, Eq. (E.17);
`supplement.tex`, Eq. (64)). -/
def varianceSlopeL (rMinus rPlus x : ℝ) : ℝ :=
  rMinus * erfcHalf x + rPlus * erfcHalf (-x)

theorem varianceSlopeL_def (rMinus rPlus x : ℝ) :
    varianceSlopeL rMinus rPlus x = rMinus * erfcHalf x + rPlus * erfcHalf (-x) := by
  rw [varianceSlopeL]

/-- Rescaled variance $\langle z_t^2\rangle / \sqrt{t} = K(\xi_0) / [L(\xi_0)]^2$ of the tracer
position (`letter.tex`, Eq. (E.14); `supplement.tex`, Eq. (63)). -/
def tracerVariance (K : ℝ → ℝ → ℝ → ℝ) (rMinus rPlus ξ₀ : ℝ) : ℝ :=
  K rMinus rPlus ξ₀ / (varianceSlopeL rMinus rPlus ξ₀) ^ 2

theorem tracerVariance_def (K : ℝ → ℝ → ℝ → ℝ) (rMinus rPlus ξ₀ : ℝ) :
    tracerVariance K rMinus rPlus ξ₀ =
      K rMinus rPlus ξ₀ / (varianceSlopeL rMinus rPlus ξ₀) ^ 2 := by
  rw [tracerVariance]

/-- Rescaled variance $\langle Q_t^2\rangle / \sqrt{t} = K(aj_0) / [1 + aL(aj_0)]^2$ of the
integrated current (`letter.tex`, Eq. (E.14); `supplement.tex`, Eq. (63)). -/
def currentVariance (K : ℝ → ℝ → ℝ → ℝ) (a rMinus rPlus j₀ : ℝ) : ℝ :=
  K rMinus rPlus (a * j₀) / (1 + a * varianceSlopeL rMinus rPlus (a * j₀)) ^ 2

theorem currentVariance_def (K : ℝ → ℝ → ℝ → ℝ) (a rMinus rPlus j₀ : ℝ) :
    currentVariance K a rMinus rPlus j₀ =
      K rMinus rPlus (a * j₀) / (1 + a * varianceSlopeL rMinus rPlus (a * j₀)) ^ 2 := by
  rw [currentVariance]

/-- First $B$-derivative of $\chi_{\mathcal{A}}(\xi, B)$ at $B = 0$. -/
theorem hasDerivAt_chiAnnealed_B_zero (rMinus rPlus ξ : ℝ) :
    HasDerivAt (fun b ↦ chiAnnealed rMinus rPlus ξ b)
      (rMinus * erfcHalfTail ξ - rPlus * erfcHalfTail (-ξ)) 0 := by
  simpa using hasDerivAt_chiAnnealed_B rMinus rPlus ξ 0

/-- First $B$-derivative of $\chi_{\mathcal{Q}}(\xi, B)$ at $B = 0$, matching the annealed mean
(`letter.tex`, line 292). -/
theorem hasDerivAt_chiQuenched_B_zero (rMinus rPlus ξ : ℝ) :
    HasDerivAt (fun b ↦ chiQuenched rMinus rPlus ξ b)
      (rMinus * erfcHalfTail ξ - rPlus * erfcHalfTail (-ξ)) 0 := by
  simpa [← erfcHalfTail_def] using hasDerivAt_chiQuenched_B rMinus rPlus ξ 0

/-- Second $B$-derivative of $\chi_{\mathcal{A}}(\xi, B)$ at $B = 0$ equals
$K_{\mathcal{A}}(\xi)$. -/
theorem hasDerivAt_chiAnnealed_deriv_B_zero (rMinus rPlus ξ : ℝ) :
    HasDerivAt
      (fun b ↦ rMinus * Real.exp b * erfcHalfTail ξ -
        rPlus * Real.exp (-b) * erfcHalfTail (-ξ))
      (varianceKernelAnnealed rMinus rPlus ξ) 0 := by
  have h1 := ((Real.hasDerivAt_exp (0 : ℝ)).const_mul rMinus).mul_const (erfcHalfTail ξ)
  have h2 := (((Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).const_mul
    rPlus).mul_const (erfcHalfTail (-ξ))
  refine (h1.sub h2).congr_deriv ?_
  rw [varianceKernelAnnealed_def]
  simp only [neg_zero, Real.exp_zero, mul_one]
  ring

/-- `deriv` form of the second $B$-derivative of $\chi_{\mathcal{A}}(\xi, B)$ at $B = 0$. -/
theorem hasDerivAt_deriv_chiAnnealed_B_zero (rMinus rPlus ξ : ℝ) :
    HasDerivAt (deriv (fun b ↦ chiAnnealed rMinus rPlus ξ b))
      (varianceKernelAnnealed rMinus rPlus ξ) 0 := by
  have hfun : deriv (fun b ↦ chiAnnealed rMinus rPlus ξ b) =
      fun b ↦ rMinus * Real.exp b * erfcHalfTail ξ -
        rPlus * Real.exp (-b) * erfcHalfTail (-ξ) :=
    funext fun b ↦ (hasDerivAt_chiAnnealed_B rMinus rPlus ξ b).deriv
  rw [hfun]
  exact hasDerivAt_chiAnnealed_deriv_B_zero rMinus rPlus ξ

private lemma norm_deriv_exp_erfcHalf_div_le {b u : ℝ} (hb : b ∈ Metric.ball (0 : ℝ) 1) :
    ‖Real.exp b * erfcHalf u * erfcHalf (-u) /
        (1 + (Real.exp b - 1) * erfcHalf u) ^ 2‖ ≤ Real.exp 3 * erfcHalf u := by
  have hb_abs : |b| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hb
  have hlow : Real.exp (-1) ≤ 1 + (Real.exp b - 1) * erfcHalf u :=
    le_trans (le_min (Real.exp_le_exp.mpr (by linarith [neg_abs_le b]))
      (Real.exp_le_one_iff.mpr (by norm_num)))
      (min_exp_one_le_one_add_exp_sub_one_mul_erfcHalf b u)
  have hsq_low : Real.exp (-2) ≤ (1 + (Real.exp b - 1) * erfcHalf u) ^ 2 := by
    have hmul := mul_self_le_mul_self (Real.exp_pos (-1)).le hlow
    rw [← sq, ← sq, ← Real.exp_nat_mul] at hmul; norm_num at hmul; exact hmul
  have hnum_le : Real.exp b * erfcHalf u * erfcHalf (-u) ≤ Real.exp 1 * erfcHalf u := by
    have h1 := mul_le_of_le_one_right
      (mul_nonneg (Real.exp_pos b).le (erfcHalf_nonneg u)) (erfcHalf_le_one (-u))
    have h2 := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [le_abs_self b] : b ≤ 1)) (erfcHalf_nonneg u)
    linarith
  rw [Real.norm_of_nonneg (div_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos b).le (erfcHalf_nonneg u)) (erfcHalf_nonneg (-u)))
    (sq_nonneg _))]
  calc Real.exp b * erfcHalf u * erfcHalf (-u) / (1 + (Real.exp b - 1) * erfcHalf u) ^ 2
      ≤ Real.exp 1 * erfcHalf u / Real.exp (-2) :=
        div_le_div₀ (mul_nonneg (Real.exp_pos 1).le (erfcHalf_nonneg u)) hnum_le
          (Real.exp_pos (-2)) hsq_low
    _ = Real.exp 3 * erfcHalf u := by
        rw [Real.exp_neg, div_inv_eq_mul, mul_right_comm, ← Real.exp_add]; norm_num

private lemma hasDerivAt_integral_chiQuenched_deriv_term_zero (x : ℝ) :
    HasDerivAt
      (fun b : ℝ ↦ Real.exp b *
        (∫ u in Ioi x, erfcHalf u / (1 + (Real.exp b - 1) * erfcHalf u)))
      (∫ u in Ioi x, erfcHalf u * erfcHalf (-u)) 0 := by
  let g : ℝ → ℝ → ℝ := fun b u ↦
    Real.exp b * erfcHalf u / (1 + (Real.exp b - 1) * erfcHalf u)
  let g' : ℝ → ℝ → ℝ := fun b u ↦
    Real.exp b * erfcHalf u * erfcHalf (-u) / (1 + (Real.exp b - 1) * erfcHalf u) ^ 2
  have hmeas' : AEStronglyMeasurable (g' 0) (volume.restrict (Ioi x)) :=
    Continuous.aestronglyMeasurable ((((continuous_const.mul continuous_erfcHalf).mul
      (continuous_erfcHalf.comp continuous_neg)).div
      ((continuous_const.add ((continuous_const.sub continuous_const).mul
        continuous_erfcHalf)).pow 2)
      fun u ↦ pow_ne_zero 2 (one_add_exp_sub_one_mul_erfcHalf_pos 0 u).ne'))
  have hdiff : ∀ᵐ u ∂(volume.restrict (Ioi x)),
      ∀ b ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun t ↦ g t u) (g' b u) b := by
    filter_upwards with u b _
    have hnum := (Real.hasDerivAt_exp b).mul_const (erfcHalf u)
    have hden := (((Real.hasDerivAt_exp b).sub_const 1).mul_const (erfcHalf u)).const_add 1
    refine (hnum.div hden (one_add_exp_sub_one_mul_erfcHalf_pos b u).ne').congr_deriv ?_
    dsimp [g']; rw [erfcHalf_neg]; ring
  have hint0 : IntegrableOn (g 0) (Ioi x) := by simpa [g] using integrableOn_erfcHalf_Ioi x
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun b ↦ Continuous.aestronglyMeasurable
      ((continuous_const.mul continuous_erfcHalf).div (by fun_prop)
        fun u ↦ (one_add_exp_sub_one_mul_erfcHalf_pos b u).ne'))
    hint0 hmeas'
    (Eventually.of_forall fun u b hb ↦ norm_deriv_exp_erfcHalf_div_le hb)
    ((integrableOn_erfcHalf_Ioi x).const_mul (Real.exp 3)) hdiff).2
  refine hmain.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
    dsimp [g]; simp_rw [mul_div_assoc]; rw [integral_const_mul]) |>.congr_deriv ?_
  dsimp [g']; simp only [Real.exp_zero, one_mul, sub_self, zero_mul, add_zero, one_pow, div_one]

/-- Second $B$-derivative of $\chi_{\mathcal{Q}}(\xi, B)$ at $B = 0$ equals
$K_{\mathcal{Q}}(\xi)$. -/
theorem hasDerivAt_chiQuenched_deriv_B_zero (rMinus rPlus ξ : ℝ) :
    HasDerivAt
      (fun b ↦ rMinus * Real.exp b *
          (∫ u in Ioi ξ, erfcHalf u / (1 + (Real.exp b - 1) * erfcHalf u)) -
        rPlus * Real.exp (-b) *
          (∫ u in Ioi (-ξ), erfcHalf u / (1 + (Real.exp (-b) - 1) * erfcHalf u)))
      (varianceKernelQuenched rMinus rPlus ξ) 0 := by
  have h1 := (hasDerivAt_integral_chiQuenched_deriv_term_zero ξ).const_mul rMinus
  have h2 := ((hasDerivAt_integral_chiQuenched_deriv_term_zero (-ξ)).comp_of_eq (0 : ℝ)
    (hasDerivAt_neg (0 : ℝ)) neg_zero.symm).const_mul rPlus
  refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)).congr_deriv ?_
  · dsimp
    ring
  · rw [varianceKernelQuenched_def]
    ring

/-- `deriv` form of the second $B$-derivative of $\chi_{\mathcal{Q}}(\xi, B)$ at $B = 0$. -/
theorem hasDerivAt_deriv_chiQuenched_B_zero (rMinus rPlus ξ : ℝ) :
    HasDerivAt (deriv (fun b ↦ chiQuenched rMinus rPlus ξ b))
      (varianceKernelQuenched rMinus rPlus ξ) 0 := by
  have hfun : deriv (fun b ↦ chiQuenched rMinus rPlus ξ b) =
      fun b ↦ rMinus * Real.exp b *
          (∫ u in Ioi ξ, erfcHalf u / (1 + (Real.exp b - 1) * erfcHalf u)) -
        rPlus * Real.exp (-b) *
          (∫ u in Ioi (-ξ), erfcHalf u / (1 + (Real.exp (-b) - 1) * erfcHalf u)) :=
    funext fun b ↦ (hasDerivAt_chiQuenched_B rMinus rPlus ξ b).deriv
  rw [hfun]
  exact hasDerivAt_chiQuenched_deriv_B_zero rMinus rPlus ξ

/-! ## Non-Equilibrium Saddle-Point Cumulant Derivations (Eqs. (E.12)--(E.17)) -/

private lemma varianceSlopeL_uniform (r x : ℝ) : varianceSlopeL r r x = r := by
  rw [varianceSlopeL_def, erfcHalf_neg]; ring

private lemma currentTrial_eq_localHeight_zero (χ : ℝ → ℝ → ℝ) (a : ℝ) :
    currentTrial χ a = localHeightTrial χ a 0 :=
  funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ currentTrial_eq_localHeightTrial_zero ..

private lemma integral_Ioi_eq_sub_intervalIntegral {f : ℝ → ℝ}
    (hf : ∀ c : ℝ, IntegrableOn f (Ioi c)) (x₀ x₁ : ℝ) :
    ∫ u in Ioi x₁, f u = (∫ u in Ioi x₀, f u) - ∫ u in x₀..x₁, f u := by
  rcases le_total x₀ x₁ with h | h
  · have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hf x₀).mono_set Ioc_subset_Ioi_self) (hf x₁)
    rw [Ioc_union_Ioi_eq_Ioi h, ← intervalIntegral.integral_of_le h] at hu; linarith
  · have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hf x₁).mono_set Ioc_subset_Ioi_self) (hf x₀)
    rw [Ioc_union_Ioi_eq_Ioi h, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_symm x₀ x₁] at hu; linarith

private lemma hasDerivAt_integral_Ioi_comp {F : ℝ → ℝ → ℝ} {x b ε : ℝ → ℝ} {t₀ x' D : ℝ}
    (hcont : ∀ y, Continuous (F y)) (hint : ∀ y c, IntegrableOn (F y) (Ioi c))
    (hx : HasDerivAt x x' t₀) (hD : HasDerivAt (fun t ↦ ∫ u in Ioi (x t₀), F (b t) u) D t₀)
    (hε : Tendsto ε (𝓝 t₀) (𝓝 0)) (hbd : ∀ t u, |F (b t) u - F (b t₀) u| ≤ ε t) :
    HasDerivAt (fun t ↦ ∫ u in Ioi (x t), F (b t) u) (D - F (b t₀) (x t₀) * x') t₀ := by
  have hftc : HasDerivAt (fun t ↦ ∫ u in x t₀..x t, F (b t₀) u) (F (b t₀) (x t₀) * x') t₀ :=
    (intervalIntegral.integral_hasDerivAt_right ((hcont (b t₀)).intervalIntegrable _ _)
      ((hcont (b t₀)).stronglyMeasurableAtFilter _ _) (hcont (b t₀)).continuousAt).comp t₀ hx
  let R : ℝ → ℝ := fun t ↦ ∫ u in x t₀..x t, (F (b t) u - F (b t₀) u)
  have hR : HasDerivAt R 0 t₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm' (Eventually.of_forall fun t ↦ ?_) (by
      simpa using (hε.mono_left nhdsWithin_le_nhds).mul ((hasDerivAt_iff_tendsto_slope.mp hx).norm))
    have hbd_int : ‖R t‖ ≤ ε t * |x t - x t₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
        simpa [Real.norm_eq_abs] using hbd t u
    rw [slope_def_field, show R t₀ = 0 from intervalIntegral.integral_same, sub_zero, norm_div,
      slope_def_field, abs_div, Real.norm_eq_abs (t - t₀)]
    calc ‖R t‖ / |t - t₀| ≤ (ε t * |x t - x t₀|) / |t - t₀| :=
          div_le_div_of_nonneg_right hbd_int (abs_nonneg _)
      _ = ε t * (|x t - x t₀| / |t - t₀|) := by ring
  refine ((hD.sub hftc).sub hR).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      |>.congr_deriv (by ring)
  dsimp [R]; rw [integral_Ioi_eq_sub_intervalIntegral (hint (b t)) (x t₀) (x t),
    intervalIntegral.integral_sub ((hcont (b t)).intervalIntegrable _ _)
      ((hcont (b t₀)).intervalIntegrable _ _)]; ring

private lemma abs_chiQuenchedIntegrand_sub_le (b₁ b₂ u : ℝ) :
    |chiQuenchedIntegrand b₁ u - chiQuenchedIntegrand b₂ u| ≤ |b₁ - b₂| := by
  have hd : ∀ y ∈ (univ : Set ℝ), HasDerivWithinAt (fun t ↦ chiQuenchedIntegrand t u)
      (Real.exp y * erfcHalf u / (1 + (Real.exp y - 1) * erfcHalf u)) univ y := fun y _ ↦
    (((((Real.hasDerivAt_exp y).sub_const 1).mul_const (erfcHalf u)).const_add 1).log
      (one_add_exp_sub_one_mul_erfcHalf_pos y u).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ chiQuenchedIntegrand_def t u) |>.hasDerivWithinAt
  have hbd : ∀ y ∈ (univ : Set ℝ),
      ‖Real.exp y * erfcHalf u / (1 + (Real.exp y - 1) * erfcHalf u)‖ ≤ (1 : ℝ) := fun y _ ↦ by
    have hpos := one_add_exp_sub_one_mul_erfcHalf_pos y u
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos y).le (erfcHalf_nonneg u))
      hpos.le), div_le_one hpos]; linarith [erfcHalf_le_one u]
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (mem_univ b₂) (mem_univ b₁)

private lemma hasDerivAt_chiAnnealed_comp {rMinus rPlus t₀ x' b' : ℝ} {x b : ℝ → ℝ}
    (hx : HasDerivAt x x' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ chiAnnealed rMinus rPlus (x t) (b t))
      ((-rMinus * (Real.exp (b t₀) - 1) * erfcHalf (x t₀) +
          rPlus * (Real.exp (-(b t₀)) - 1) * erfcHalf (-(x t₀))) * x' +
        (rMinus * Real.exp (b t₀) * erfcHalfTail (x t₀) -
          rPlus * Real.exp (-(b t₀)) * erfcHalfTail (-(x t₀))) * b') t₀ := by
  have h1 := ((((Real.hasDerivAt_exp _).comp t₀ hb).sub_const 1).const_mul rMinus).mul
    ((hasDerivAt_erfcHalfTail (x t₀)).comp t₀ hx)
  have h2 := ((((Real.hasDerivAt_exp _).comp t₀ hb.neg).sub_const 1).const_mul rPlus).mul
    ((hasDerivAt_erfcHalfTail (-(x t₀))).comp t₀ hx.neg)
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp; rw [chiAnnealed_def])).congr_deriv (by dsimp; ring)

private lemma hasDerivAt_chiQuenched_comp {rMinus rPlus t₀ x' b' : ℝ} {x b : ℝ → ℝ}
    (hx : HasDerivAt x x' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t ↦ chiQuenched rMinus rPlus (x t) (b t))
      ((-rMinus * chiQuenchedIntegrand (b t₀) (x t₀) +
          rPlus * chiQuenchedIntegrand (-(b t₀)) (-(x t₀))) * x' +
        (rMinus * Real.exp (b t₀) *
            (∫ u in Ioi (x t₀), erfcHalf u / (1 + (Real.exp (b t₀) - 1) * erfcHalf u)) -
          rPlus * Real.exp (-(b t₀)) *
            (∫ u in Ioi (-(x t₀)),
              erfcHalf u / (1 + (Real.exp (-(b t₀)) - 1) * erfcHalf u))) * b') t₀ := by
  have hterm : ∀ {u v : ℝ → ℝ} {u' v' : ℝ}, HasDerivAt u u' t₀ → HasDerivAt v v' t₀ →
      HasDerivAt (fun t ↦ ∫ s in Ioi (u t), chiQuenchedIntegrand (v t) s)
        (Real.exp (v t₀) *
            (∫ s in Ioi (u t₀), erfcHalf s / (1 + (Real.exp (v t₀) - 1) * erfcHalf s)) * v' -
          chiQuenchedIntegrand (v t₀) (u t₀) * u') t₀ := fun {u v u' v'} hu hv ↦ by
    have hD : HasDerivAt (fun t ↦ ∫ s in Ioi (u t₀), chiQuenchedIntegrand (v t) s)
        (Real.exp (v t₀) *
          (∫ s in Ioi (u t₀), erfcHalf s / (1 + (Real.exp (v t₀) - 1) * erfcHalf s)) * v') t₀ :=
      (((hasDerivAt_chiQuenched_B 1 0 (u t₀) (v t₀)).comp t₀ hv).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp; rw [chiQuenched_def]; ring)).congr_deriv (by ring)
    have hε : Tendsto (fun t ↦ |v t - v t₀|) (𝓝 t₀) (𝓝 0) := by
      have h0 : |v t₀ - v t₀| = 0 := by simp
      rw [← h0]; exact (hv.continuousAt.sub (continuousAt_const (y := v t₀))).abs.tendsto
    exact hasDerivAt_integral_Ioi_comp continuous_chiQuenchedIntegrand
      integrableOn_chiQuenchedIntegrand hu hD hε (fun t s ↦ abs_chiQuenchedIntegrand_sub_le _ _ s)
  refine (((hterm hx hb).const_mul rMinus).add ((hterm hx.neg hb.neg).const_mul rPlus)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp; rw [chiQuenched_def])).congr_deriv (by dsimp only [Pi.neg_apply]; ring)

private lemma isCriticalPoint2_tracerTrial_zero {χ : ℝ → ℝ → ℝ} {rMinus rPlus ξ₀ : ℝ}
    (hp : rPlus ≠ 0) (hmean : IsMeanTracerPos rMinus rPlus ξ₀) (h0 : ∀ x, χ x 0 = 0)
    (hB : HasDerivAt (fun b ↦ χ ξ₀ b)
      (rMinus * erfcHalfTail ξ₀ - rPlus * erfcHalfTail (-ξ₀)) 0) :
    IsCriticalPoint2 (tracerTrial χ 0) ξ₀ 0 := by
  rw [isCriticalPoint2_iff]
  refine ⟨(hasDerivAt_const ξ₀ (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; rw [tracerTrial_def, mul_zero, zero_add, h0]), ?_⟩
  exact (hB.congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ by dsimp; rw [tracerTrial_def, mul_zero, zero_add])).congr_deriv
    ((isMeanTracerPos_iff_deriv_B_zero hp ξ₀).mp hmean)

/-- At $\lambda = 0$, $(\xi_0, 0)$ is a critical point of the annealed tracer trial. -/
theorem isCriticalPoint2_tracerTrial_annealed_zero {rMinus rPlus ξ₀ : ℝ} (hp : rPlus ≠ 0)
    (hmean : IsMeanTracerPos rMinus rPlus ξ₀) :
    IsCriticalPoint2 (tracerTrial (chiAnnealed rMinus rPlus) 0) ξ₀ 0 :=
  isCriticalPoint2_tracerTrial_zero hp hmean (chiAnnealed_zero_B rMinus rPlus)
    (hasDerivAt_chiAnnealed_B_zero rMinus rPlus ξ₀)

/-- At $\lambda = 0$, $(\xi_0, 0)$ is a critical point of the quenched tracer trial. -/
theorem isCriticalPoint2_tracerTrial_quenched_zero {rMinus rPlus ξ₀ : ℝ} (hp : rPlus ≠ 0)
    (hmean : IsMeanTracerPos rMinus rPlus ξ₀) :
    IsCriticalPoint2 (tracerTrial (chiQuenched rMinus rPlus) 0) ξ₀ 0 :=
  isCriticalPoint2_tracerTrial_zero hp hmean (chiQuenched_zero_B rMinus rPlus)
    (hasDerivAt_chiQuenched_B_zero rMinus rPlus ξ₀)

private lemma isCriticalPoint2_currentTrial_zero {χ : ℝ → ℝ → ℝ} {a rMinus rPlus j₀ : ℝ}
    (hden : 1 + a * rPlus ≠ 0) (hmean : IsMeanCurrent a rMinus rPlus j₀) (h0 : ∀ x, χ x 0 = 0)
    (hB : HasDerivAt (fun b ↦ χ (a * j₀) b)
      (rMinus * erfcHalfTail (a * j₀) - rPlus * erfcHalfTail (-(a * j₀))) 0) :
    IsCriticalPoint2 (currentTrial χ a 0) (a * j₀) 0 := by
  rw [isCriticalPoint2_iff]
  refine ⟨(hasDerivAt_const (a * j₀) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
    dsimp; rw [currentTrial_def, mul_zero, zero_add, mul_zero, sub_zero, h0]), ?_⟩
  have hlin : HasDerivAt (fun b ↦ (a * j₀) * b) (a * j₀) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (a * j₀)
  have harg : HasDerivAt (fun b : ℝ ↦ 0 - a * b) (-a) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub (0 : ℝ)).congr_deriv (by ring)
  refine ((hlin.add (hB.comp_of_eq (0 : ℝ) harg (by ring))).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by dsimp; rw [currentTrial_def])).congr_deriv ?_
  linear_combination -a * ((isMeanCurrent_iff_deriv_B_zero hden j₀).mp hmean)

/-- At $\lambda = 0$, $(aj_0, 0)$ is a critical point of the annealed current trial. -/
theorem isCriticalPoint2_currentTrial_annealed_zero {a rMinus rPlus j₀ : ℝ}
    (hden : 1 + a * rPlus ≠ 0) (hmean : IsMeanCurrent a rMinus rPlus j₀) :
    IsCriticalPoint2 (currentTrial (chiAnnealed rMinus rPlus) a 0) (a * j₀) 0 :=
  isCriticalPoint2_currentTrial_zero hden hmean (chiAnnealed_zero_B rMinus rPlus)
    (hasDerivAt_chiAnnealed_B_zero rMinus rPlus (a * j₀))

/-- At $\lambda = 0$, $(aj_0, 0)$ is a critical point of the quenched current trial. -/
theorem isCriticalPoint2_currentTrial_quenched_zero {a rMinus rPlus j₀ : ℝ}
    (hden : 1 + a * rPlus ≠ 0) (hmean : IsMeanCurrent a rMinus rPlus j₀) :
    IsCriticalPoint2 (currentTrial (chiQuenched rMinus rPlus) a 0) (a * j₀) 0 :=
  isCriticalPoint2_currentTrial_zero hden hmean (chiQuenched_zero_B rMinus rPlus)
    (hasDerivAt_chiQuenched_B_zero rMinus rPlus (a * j₀))

private lemma hasDerivAt_tracerTrial_envelope_of {χ : ℝ → ℝ → ℝ} {lam₀ ξ' B' dχx dχb : ℝ}
    {ξ B : ℝ → ℝ} (hξ : HasDerivAt ξ ξ' lam₀)
    (hχx : HasDerivAt (fun x ↦ χ x (B lam₀)) dχx (ξ lam₀))
    (hχb : HasDerivAt (fun b ↦ χ (ξ lam₀) b) dχb (B lam₀))
    (hcomp : HasDerivAt (fun lam ↦ χ (ξ lam) (B lam)) (dχx * ξ' + dχb * B') lam₀)
    (hcrit : IsCriticalPoint2 (tracerTrial χ lam₀) (ξ lam₀) (B lam₀)) :
    HasDerivAt (fun lam ↦ tracerTrial χ lam (ξ lam) (B lam)) (ξ lam₀) lam₀ := by
  rcases (isCriticalPoint2_iff _ _ _).mp hcrit with ⟨hx, hb⟩
  have h1 : lam₀ + dχx = 0 :=
    ((((hasDerivAt_id (ξ lam₀)).mul_const lam₀).add hχx).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; rw [tracerTrial_def])).congr_deriv (by ring)
      |>.unique hx
  have h2 : dχb = 0 := ((hχb.const_add (ξ lam₀ * lam₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ by dsimp; rw [tracerTrial_def])).unique hb
  refine (((hξ.mul (hasDerivAt_id lam₀)).add hcomp).congr_of_eventuallyEq
    (Eventually.of_forall fun lam ↦ by dsimp; rw [tracerTrial_def])).congr_deriv ?_
  dsimp only [id_eq]; linear_combination ξ' * h1 + B' * h2

private lemma hasDerivAt_localHeightTrial_envelope_of {χ : ℝ → ℝ → ℝ} {a ζ lam₀ ξ' B' dχx dχb : ℝ}
    {ξ B : ℝ → ℝ} (hξ : HasDerivAt ξ ξ' lam₀) (hB : HasDerivAt B B' lam₀)
    (hχx : HasDerivAt (fun x ↦ χ x (lam₀ - a * B lam₀)) dχx (ξ lam₀))
    (hχb : HasDerivAt (fun b ↦ χ (ξ lam₀) b) dχb (lam₀ - a * B lam₀))
    (hcomp : HasDerivAt (fun lam ↦ χ (ξ lam) (lam - a * B lam))
      (dχx * ξ' + dχb * (1 - a * B')) lam₀)
    (hcrit : IsCriticalPoint2 (localHeightTrial χ a ζ lam₀) (ξ lam₀) (B lam₀)) :
    HasDerivAt (fun lam ↦ localHeightTrial χ a ζ lam (ξ lam) (B lam))
      (deriv (fun b ↦ χ (ξ lam₀) b) (lam₀ - a * B lam₀)) lam₀ := by
  rcases (isCriticalPoint2_iff _ _ _).mp hcrit with ⟨hx, hb⟩
  have h1 : B lam₀ + dχx = 0 :=
    (((((hasDerivAt_id (ξ lam₀)).sub_const ζ).mul_const (B lam₀)).add hχx).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; rw [localHeightTrial_def])).congr_deriv (by ring)
      |>.unique hx
  have h2 : (ξ lam₀ - ζ) - a * dχb = 0 := by
    have hlin : HasDerivAt (fun b ↦ (ξ lam₀ - ζ) * b) (ξ lam₀ - ζ) (B lam₀) := by
      simpa using (hasDerivAt_id (B lam₀)).const_mul (ξ lam₀ - ζ)
    have harg : HasDerivAt (fun b ↦ lam₀ - a * b) (-a) (B lam₀) :=
      (((hasDerivAt_id (B lam₀)).const_mul a).const_sub lam₀).congr_deriv (by ring)
    exact ((hlin.add (hχb.comp (B lam₀) harg)).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by dsimp; rw [localHeightTrial_def])).congr_deriv (by ring)
      |>.unique hb
  rw [hχb.deriv]
  refine ((((hξ.sub_const ζ).mul hB).add hcomp).congr_of_eventuallyEq
    (Eventually.of_forall fun lam ↦ by dsimp; rw [localHeightTrial_def])).congr_deriv ?_
  linear_combination ξ' * h1 + B' * h2

/-- Envelope theorem for the annealed tracer trial along a differentiable saddle curve. -/
theorem hasDerivAt_tracerTrial_envelope_annealed {rMinus rPlus lam₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hξ : HasDerivAt ξ ξ' lam₀) (hB : HasDerivAt B B' lam₀)
    (hcrit : IsCriticalPoint2 (tracerTrial (chiAnnealed rMinus rPlus) lam₀) (ξ lam₀) (B lam₀)) :
    HasDerivAt (fun lam ↦ tracerTrial (chiAnnealed rMinus rPlus) lam (ξ lam) (B lam))
      (ξ lam₀) lam₀ :=
  hasDerivAt_tracerTrial_envelope_of hξ (hasDerivAt_chiAnnealed_xi _ _ _ _)
    (hasDerivAt_chiAnnealed_B _ _ _ _) (hasDerivAt_chiAnnealed_comp hξ hB) hcrit

/-- Envelope theorem for the quenched tracer trial along a differentiable saddle curve. -/
theorem hasDerivAt_tracerTrial_envelope_quenched {rMinus rPlus lam₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hξ : HasDerivAt ξ ξ' lam₀) (hB : HasDerivAt B B' lam₀)
    (hcrit : IsCriticalPoint2 (tracerTrial (chiQuenched rMinus rPlus) lam₀) (ξ lam₀) (B lam₀)) :
    HasDerivAt (fun lam ↦ tracerTrial (chiQuenched rMinus rPlus) lam (ξ lam) (B lam))
      (ξ lam₀) lam₀ :=
  hasDerivAt_tracerTrial_envelope_of hξ (hasDerivAt_chiQuenched_xi _ _ _ _)
    (hasDerivAt_chiQuenched_B _ _ _ _) (hasDerivAt_chiQuenched_comp hξ hB) hcrit

/-- Envelope theorem for the annealed current trial along a differentiable saddle curve. -/
theorem hasDerivAt_currentTrial_envelope_annealed {a rMinus rPlus lam₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hξ : HasDerivAt ξ ξ' lam₀) (hB : HasDerivAt B B' lam₀)
    (hcrit : IsCriticalPoint2 (currentTrial (chiAnnealed rMinus rPlus) a lam₀) (ξ lam₀) (B lam₀)) :
    HasDerivAt (fun lam ↦ currentTrial (chiAnnealed rMinus rPlus) a lam (ξ lam) (B lam))
      (deriv (fun b ↦ chiAnnealed rMinus rPlus (ξ lam₀) b) (lam₀ - a * B lam₀)) lam₀ := by
  rw [currentTrial_eq_localHeight_zero] at hcrit ⊢
  exact hasDerivAt_localHeightTrial_envelope_of hξ hB (hasDerivAt_chiAnnealed_xi _ _ _ _)
    (hasDerivAt_chiAnnealed_B _ _ _ _)
    (hasDerivAt_chiAnnealed_comp hξ (((hasDerivAt_id lam₀).sub (hB.const_mul a)).congr_deriv
      (by ring))) hcrit

/-- Envelope theorem for the quenched current trial along a differentiable saddle curve. -/
theorem hasDerivAt_currentTrial_envelope_quenched {a rMinus rPlus lam₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hξ : HasDerivAt ξ ξ' lam₀) (hB : HasDerivAt B B' lam₀)
    (hcrit : IsCriticalPoint2 (currentTrial (chiQuenched rMinus rPlus) a lam₀) (ξ lam₀) (B lam₀)) :
    HasDerivAt (fun lam ↦ currentTrial (chiQuenched rMinus rPlus) a lam (ξ lam) (B lam))
      (deriv (fun b ↦ chiQuenched rMinus rPlus (ξ lam₀) b) (lam₀ - a * B lam₀)) lam₀ := by
  rw [currentTrial_eq_localHeight_zero] at hcrit ⊢
  exact hasDerivAt_localHeightTrial_envelope_of hξ hB (hasDerivAt_chiQuenched_xi _ _ _ _)
    (hasDerivAt_chiQuenched_B _ _ _ _)
    (hasDerivAt_chiQuenched_comp hξ (((hasDerivAt_id lam₀).sub (hB.const_mul a)).congr_deriv
      (by ring))) hcrit

/-- First $\lambda$-derivative of the annealed tracer SCGF at $\lambda = 0$ equals $\xi_0$. -/
theorem hasDerivAt_tracer_mean_annealed {rMinus rPlus ξ₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ} (hp : rPlus ≠ 0)
    (hmean : IsMeanTracerPos rMinus rPlus ξ₀) (hξ0 : ξ 0 = ξ₀) (hB0 : B 0 = 0)
    (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun lam ↦ tracerTrial (chiAnnealed rMinus rPlus) lam (ξ lam) (B lam)) ξ₀ 0 := by
  simpa [hξ0] using hasDerivAt_tracerTrial_envelope_annealed hξ hB (by
    rw [hξ0, hB0]; exact isCriticalPoint2_tracerTrial_annealed_zero hp hmean)

/-- First $\lambda$-derivative of the quenched tracer SCGF at $\lambda = 0$ equals $\xi_0$. -/
theorem hasDerivAt_tracer_mean_quenched {rMinus rPlus ξ₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ} (hp : rPlus ≠ 0)
    (hmean : IsMeanTracerPos rMinus rPlus ξ₀) (hξ0 : ξ 0 = ξ₀) (hB0 : B 0 = 0)
    (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun lam ↦ tracerTrial (chiQuenched rMinus rPlus) lam (ξ lam) (B lam)) ξ₀ 0 := by
  simpa [hξ0] using hasDerivAt_tracerTrial_envelope_quenched hξ hB (by
    rw [hξ0, hB0]; exact isCriticalPoint2_tracerTrial_quenched_zero hp hmean)

/-- First $\lambda$-derivative of the annealed current SCGF at $\lambda = 0$ equals $j_0$. -/
theorem hasDerivAt_current_mean_annealed {a rMinus rPlus j₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hden : 1 + a * rPlus ≠ 0) (hmean : IsMeanCurrent a rMinus rPlus j₀) (hξ0 : ξ 0 = a * j₀)
    (hB0 : B 0 = 0) (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun lam ↦ currentTrial (chiAnnealed rMinus rPlus) a lam (ξ lam) (B lam)) j₀ 0 := by
  refine (hasDerivAt_currentTrial_envelope_annealed hξ hB (by
    rw [hξ0, hB0]; exact isCriticalPoint2_currentTrial_annealed_zero hden hmean)).congr_deriv ?_
  rw [hξ0, hB0, mul_zero, sub_zero, (hasDerivAt_chiAnnealed_B_zero rMinus rPlus (a * j₀)).deriv]
  linarith [(isMeanCurrent_iff_deriv_B_zero hden j₀).mp hmean]

/-- First $\lambda$-derivative of the quenched current SCGF at $\lambda = 0$ equals $j_0$. -/
theorem hasDerivAt_current_mean_quenched {a rMinus rPlus j₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hden : 1 + a * rPlus ≠ 0) (hmean : IsMeanCurrent a rMinus rPlus j₀) (hξ0 : ξ 0 = a * j₀)
    (hB0 : B 0 = 0) (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun lam ↦ currentTrial (chiQuenched rMinus rPlus) a lam (ξ lam) (B lam)) j₀ 0 := by
  refine (hasDerivAt_currentTrial_envelope_quenched hξ hB (by
    rw [hξ0, hB0]; exact isCriticalPoint2_currentTrial_quenched_zero hden hmean)).congr_deriv ?_
  rw [hξ0, hB0, mul_zero, sub_zero, (hasDerivAt_chiQuenched_B_zero rMinus rPlus (a * j₀)).deriv]
  linarith [(isMeanCurrent_iff_deriv_B_zero hden j₀).mp hmean]

private lemma hasDerivAt_deriv_chiAnnealed_xi_zero {rMinus rPlus x₀ ξ' β' : ℝ} {ξ β : ℝ → ℝ}
    (hξ0 : ξ 0 = x₀) (hβ0 : β 0 = 0) (hξ : HasDerivAt ξ ξ' 0) (hβ : HasDerivAt β β' 0) :
    HasDerivAt (fun t ↦ deriv (fun x ↦ chiAnnealed rMinus rPlus x (β t)) (ξ t))
      (-varianceSlopeL rMinus rPlus x₀ * β') 0 := by
  have h1 := ((((Real.hasDerivAt_exp _).comp 0 hβ).sub_const 1).const_mul (-rMinus)).mul
    ((hasDerivAt_erfcHalf (ξ 0)).comp 0 hξ)
  have h2 := ((((Real.hasDerivAt_exp _).comp 0 hβ.neg).sub_const 1).const_mul rPlus).mul
    ((hasDerivAt_erfcHalf (-(ξ 0))).comp 0 hξ.neg)
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (hasDerivAt_chiAnnealed_xi rMinus rPlus (ξ t) (β t)).deriv)).congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.neg_apply]; rw [hξ0, hβ0, varianceSlopeL_def]
  simp only [neg_zero, Real.exp_zero, sub_self, mul_zero, zero_mul, add_zero, one_mul]; ring

private lemma hasDerivAt_deriv_chiAnnealed_B_comp_zero {rMinus rPlus x₀ ξ' β' : ℝ} {ξ β : ℝ → ℝ}
    (hξ0 : ξ 0 = x₀) (hβ0 : β 0 = 0) (hξ : HasDerivAt ξ ξ' 0) (hβ : HasDerivAt β β' 0) :
    HasDerivAt (fun t ↦ deriv (fun b ↦ chiAnnealed rMinus rPlus (ξ t) b) (β t))
      (varianceKernelAnnealed rMinus rPlus x₀ * β' - varianceSlopeL rMinus rPlus x₀ * ξ') 0 := by
  have h1 := (((Real.hasDerivAt_exp _).comp 0 hβ).const_mul rMinus).mul
    ((hasDerivAt_erfcHalfTail (ξ 0)).comp 0 hξ)
  have h2 := (((Real.hasDerivAt_exp _).comp 0 hβ.neg).const_mul rPlus).mul
    ((hasDerivAt_erfcHalfTail (-(ξ 0))).comp 0 hξ.neg)
  refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    (hasDerivAt_chiAnnealed_B rMinus rPlus (ξ t) (β t)).deriv)).congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.neg_apply]
  rw [hξ0, hβ0, varianceKernelAnnealed_def, varianceSlopeL_def]
  simp only [neg_zero, Real.exp_zero, mul_one]; ring

private lemma hasDerivAt_deriv_chiQuenched_xi_zero {rMinus rPlus x₀ ξ' β' : ℝ} {ξ β : ℝ → ℝ}
    (hξ0 : ξ 0 = x₀) (hβ0 : β 0 = 0) (hξ : HasDerivAt ξ ξ' 0) (hβ : HasDerivAt β β' 0) :
    HasDerivAt (fun t ↦ deriv (fun x ↦ chiQuenched rMinus rPlus x (β t)) (ξ t))
      (-varianceSlopeL rMinus rPlus x₀ * β') 0 := by
  have hterm : ∀ {u v : ℝ → ℝ} {u' v' : ℝ}, v 0 = 0 → HasDerivAt u u' 0 → HasDerivAt v v' 0 →
      HasDerivAt (fun t ↦ chiQuenchedIntegrand (v t) (u t)) (erfcHalf (u 0) * v') 0 :=
    fun {u v u' v'} hv0 hu hv ↦ by
      have hin := ((((Real.hasDerivAt_exp _).comp 0 hv).sub_const 1).mul
        ((hasDerivAt_erfcHalf (u 0)).comp 0 hu)).const_add 1
      refine ((hin.log (by dsimp; rw [hv0]; simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ chiQuenchedIntegrand_def (v t) (u t))).congr_deriv ?_
      dsimp; rw [hv0]; simp [mul_comm]
  refine (((hterm hβ0 hξ hβ).const_mul (-rMinus)).add
    ((hterm (by dsimp; rw [hβ0, neg_zero]) hξ.neg hβ.neg).const_mul rPlus)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (hasDerivAt_chiQuenched_xi rMinus rPlus (ξ t) (β t)).deriv)).congr_deriv ?_
  dsimp only [Pi.neg_apply]; rw [hξ0, varianceSlopeL_def]; ring

private lemma hasDerivAt_deriv_chiQuenched_B_comp_zero {rMinus rPlus x₀ ξ' β' : ℝ} {ξ β : ℝ → ℝ}
    (hξ0 : ξ 0 = x₀) (hβ0 : β 0 = 0) (hξ : HasDerivAt ξ ξ' 0) (hβ : HasDerivAt β β' 0) :
    HasDerivAt (fun t ↦ deriv (fun b ↦ chiQuenched rMinus rPlus (ξ t) b) (β t))
      (varianceKernelQuenched rMinus rPlus x₀ * β' - varianceSlopeL rMinus rPlus x₀ * ξ') 0 := by
  let q : ℝ → ℝ → ℝ := fun y s ↦
    Real.exp y * erfcHalf s / (1 + (Real.exp y - 1) * erfcHalf s)
  have hq_cont : ∀ y, Continuous (q y) := fun y ↦ (continuous_const.mul continuous_erfcHalf).div
    (by fun_prop) fun s ↦ (one_add_exp_sub_one_mul_erfcHalf_pos y s).ne'
  have hq_int : ∀ y c, IntegrableOn (q y) (Ioi c) := fun y c ↦
    Integrable.congr ((integrableOn_erfcHalf_div_one_add y c).const_mul (Real.exp y))
      (Eventually.of_forall fun s ↦ by dsimp [q]; rw [mul_div_assoc])
  have hq_sub : ∀ y s, |q y s - erfcHalf s| ≤ |Real.exp y - 1| / min (Real.exp y) 1 := fun y s ↦ by
    have hpos := one_add_exp_sub_one_mul_erfcHalf_pos y s
    have heq : q y s - erfcHalf s =
        (Real.exp y - 1) * (erfcHalf s * (1 - erfcHalf s)) /
          (1 + (Real.exp y - 1) * erfcHalf s) := by
      dsimp [q]; rw [div_sub' hpos.ne']; congr 1; ring
    rw [heq, abs_div, abs_mul, abs_of_pos hpos,
      abs_of_nonneg (mul_nonneg (erfcHalf_nonneg s) (sub_nonneg.mpr (erfcHalf_le_one s)))]
    exact div_le_div₀ (abs_nonneg _)
      (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [erfcHalf_nonneg s, erfcHalf_le_one s]))
      (lt_min (Real.exp_pos y) zero_lt_one) (min_exp_one_le_one_add_exp_sub_one_mul_erfcHalf y s)
  have hterm : ∀ {u v : ℝ → ℝ} {u' v' : ℝ}, v 0 = 0 → HasDerivAt u u' 0 → HasDerivAt v v' 0 →
      HasDerivAt (fun t ↦ ∫ s in Ioi (u t), q (v t) s)
        ((∫ s in Ioi (u 0), erfcHalf s * erfcHalf (-s)) * v' - erfcHalf (u 0) * u') 0 :=
    fun {u v u' v'} hv0 hu hv ↦ by
      have hD : HasDerivAt (fun t ↦ ∫ s in Ioi (u 0), q (v t) s)
          ((∫ s in Ioi (u 0), erfcHalf s * erfcHalf (-s)) * v') 0 :=
        ((hasDerivAt_integral_chiQuenched_deriv_term_zero (u 0)).comp_of_eq 0 hv
          hv0.symm).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
            dsimp [q]; simp_rw [mul_div_assoc]; exact integral_const_mul _ _)
      have hε : Tendsto (fun t ↦ |Real.exp (v t) - 1| / min (Real.exp (v t)) 1) (𝓝 0) (𝓝 0) := by
        have h0 : |Real.exp (v 0) - 1| / min (Real.exp (v 0)) 1 = 0 := by
          rw [hv0, Real.exp_zero]; norm_num
        have hc : ContinuousAt (fun t ↦ Real.exp (v t)) 0 :=
          Real.continuous_exp.continuousAt.comp hv.continuousAt
        have hcont_ε : ContinuousAt (fun t ↦ |Real.exp (v t) - 1| / min (Real.exp (v t)) 1) 0 :=
          ((hc.sub continuousAt_const).abs).div (hc.min continuousAt_const)
            (by rw [hv0, Real.exp_zero]; norm_num)
        have ht := hcont_ε.tendsto
        rwa [h0] at ht
      refine (hasDerivAt_integral_Ioi_comp hq_cont hq_int hu hD hε fun t s ↦ by
        simpa [q, hv0] using hq_sub (v t) s).congr_deriv (by simp [q, hv0])
  refine (((hterm hβ0 hξ hβ).const_mul rMinus).sub
    ((hterm (by dsimp; rw [hβ0, neg_zero]) hξ.neg hβ.neg).const_mul rPlus)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      rw [(hasDerivAt_chiQuenched_B rMinus rPlus (ξ t) (β t)).deriv]
      dsimp [q]; simp_rw [mul_div_assoc, integral_const_mul]; ring)).congr_deriv ?_
  dsimp only [Pi.neg_apply]; rw [hξ0, varianceKernelQuenched_def, varianceSlopeL_def]; ring

private lemma hasDerivAt_tracer_variance_of {χ : ℝ → ℝ → ℝ} {L Kval ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hL : L ≠ 0) (hχx : ∀ lam, DifferentiableAt ℝ (fun x ↦ χ x (B lam)) (ξ lam))
    (hχb : ∀ lam, DifferentiableAt ℝ (fun b ↦ χ (ξ lam) b) (B lam))
    (hd1 : HasDerivAt (fun lam ↦ deriv (fun x ↦ χ x (B lam)) (ξ lam)) (-L * B') 0)
    (hd2 : HasDerivAt (fun lam ↦ deriv (fun b ↦ χ (ξ lam) b) (B lam)) (Kval * B' - L * ξ') 0)
    (hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ), IsCriticalPoint2 (tracerTrial χ lam) (ξ lam) (B lam)) :
    B' = 1 / L ∧ ξ' = Kval / L ^ 2 := by
  have hs1 : ∀ᶠ lam in 𝓝 (0 : ℝ), lam + deriv (fun x ↦ χ x (B lam)) (ξ lam) = 0 := by
    filter_upwards [hcrit] with lam hlam
    exact ((((hasDerivAt_id (ξ lam)).mul_const lam).add (hχx lam).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; rw [tracerTrial_def])).congr_deriv (by ring)
      |>.unique ((isCriticalPoint2_iff _ _ _).mp hlam).1
  have hB'_eq : B' = 1 / L := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).add hd1).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hs1)
    rw [eq_div_iff hL]; linarith
  have hs2 : ∀ᶠ lam in 𝓝 (0 : ℝ), deriv (fun b ↦ χ (ξ lam) b) (B lam) = 0 := by
    filter_upwards [hcrit] with lam hlam
    exact (((hχb lam).hasDerivAt.const_add (ξ lam * lam)).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by dsimp; rw [tracerTrial_def])).unique
      ((isCriticalPoint2_iff _ _ _).mp hlam).2
  refine ⟨hB'_eq, ?_⟩
  have h0 := hd2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hs2)
  rw [hB'_eq] at h0; rw [eq_div_iff (pow_ne_zero 2 hL)]
  have hmul : L * ξ' = Kval / L := by linarith [show Kval * (1 / L) = Kval / L by ring]
  have hmul2 := congrArg (· * L) hmul; rw [div_mul_cancel₀ _ hL] at hmul2
  linarith [show ξ' * L ^ 2 = L * ξ' * L by ring]

private lemma hasDerivAt_localHeight_variance_of {χ : ℝ → ℝ → ℝ} {a ζ L Kval ξ' B' : ℝ}
    {ξ B : ℝ → ℝ} (hden : 1 + a * L ≠ 0) (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0)
    (hχx : ∀ lam, DifferentiableAt ℝ (fun x ↦ χ x (lam - a * B lam)) (ξ lam))
    (hχb : ∀ lam, DifferentiableAt ℝ (fun b ↦ χ (ξ lam) b) (lam - a * B lam))
    (hd1 : HasDerivAt (fun lam ↦ deriv (fun x ↦ χ x (lam - a * B lam)) (ξ lam))
      (-L * (1 - a * B')) 0)
    (hd2 : HasDerivAt (fun lam ↦ deriv (fun b ↦ χ (ξ lam) b) (lam - a * B lam))
      (Kval * (1 - a * B') - L * ξ') 0)
    (hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ), IsCriticalPoint2 (localHeightTrial χ a ζ lam) (ξ lam) (B lam)) :
    B' = L / (1 + a * L) ∧ ξ' = a * Kval / (1 + a * L) ^ 2 ∧
      HasDerivAt (fun lam ↦ deriv (fun b ↦ χ (ξ lam) b) (lam - a * B lam))
        (Kval / (1 + a * L) ^ 2) 0 := by
  have hs1 : ∀ᶠ lam in 𝓝 (0 : ℝ), B lam + deriv (fun x ↦ χ x (lam - a * B lam)) (ξ lam) = 0 := by
    filter_upwards [hcrit] with lam hlam
    exact (((((hasDerivAt_id (ξ lam)).sub_const ζ).mul_const (B lam)).add
      (hχx lam).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; rw [localHeightTrial_def])).congr_deriv (by ring)
      |>.unique ((isCriticalPoint2_iff _ _ _).mp hlam).1
  have hB'_eq : B' = L / (1 + a * L) := by
    have h0 := (hB.add hd1).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hs1)
    rw [eq_div_iff hden]; linarith
  have hs2 : ∀ᶠ lam in 𝓝 (0 : ℝ),
      (ξ lam - ζ) - a * deriv (fun b ↦ χ (ξ lam) b) (lam - a * B lam) = 0 := by
    filter_upwards [hcrit] with lam hlam
    have hlin : HasDerivAt (fun b ↦ (ξ lam - ζ) * b) (ξ lam - ζ) (B lam) := by
      simpa using (hasDerivAt_id (B lam)).const_mul (ξ lam - ζ)
    have harg : HasDerivAt (fun b ↦ lam - a * b) (-a) (B lam) :=
      (((hasDerivAt_id (B lam)).const_mul a).const_sub lam).congr_deriv (by ring)
    exact ((hlin.add ((hχb lam).hasDerivAt.comp (B lam) harg)).congr_of_eventuallyEq
      (Eventually.of_forall fun b ↦ by dsimp; rw [localHeightTrial_def])).congr_deriv (by ring)
      |>.unique ((isCriticalPoint2_iff _ _ _).mp hlam).2
  have h1 : 1 - a * (L / (1 + a * L)) = 1 / (1 + a * L) := by field_simp [hden]; ring
  have hξ'_eq : ξ' = a * Kval / (1 + a * L) ^ 2 := by
    have h0 := ((hξ.sub_const ζ).sub (hd2.const_mul a)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hs2)
    rw [hB'_eq, h1] at h0
    have hmul : (1 + a * L) * ξ' = a * Kval / (1 + a * L) := by
      linarith [show (1 + a * L) * ξ' - a * Kval / (1 + a * L) =
        ξ' - a * (Kval * (1 / (1 + a * L)) - L * ξ') by ring]
    rw [eq_div_iff (pow_ne_zero 2 hden)]
    have hmul2 := congrArg (· * (1 + a * L)) hmul; rw [div_mul_cancel₀ _ hden] at hmul2
    linarith [show ξ' * (1 + a * L) ^ 2 = (1 + a * L) * ξ' * (1 + a * L) by ring]
  refine ⟨hB'_eq, hξ'_eq, hd2.congr_deriv ?_⟩
  rw [hB'_eq, hξ'_eq]; field_simp [hden]; ring

/-- Non-equilibrium annealed tracer variance along a differentiable saddle curve near $\lambda = 0$
(`letter.tex`, Eqs. (E.14)--(E.17); `supplement.tex`, Eqs. (63)--(64)). -/
theorem hasDerivAt_tracer_variance_annealed {rMinus rPlus ξ₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hL : varianceSlopeL rMinus rPlus ξ₀ ≠ 0) (hξ0 : ξ 0 = ξ₀) (hB0 : B 0 = 0)
    (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0)
    (hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ),
      IsCriticalPoint2 (tracerTrial (chiAnnealed rMinus rPlus) lam) (ξ lam) (B lam)) :
    B' = 1 / varianceSlopeL rMinus rPlus ξ₀ ∧
      ξ' = tracerVariance varianceKernelAnnealed rMinus rPlus ξ₀ := by
  simpa only [tracerVariance_def] using hasDerivAt_tracer_variance_of hL
    (fun lam ↦ (hasDerivAt_chiAnnealed_xi _ _ _ _).differentiableAt)
    (fun lam ↦ (hasDerivAt_chiAnnealed_B _ _ _ _).differentiableAt)
    (hasDerivAt_deriv_chiAnnealed_xi_zero hξ0 hB0 hξ hB)
    (hasDerivAt_deriv_chiAnnealed_B_comp_zero hξ0 hB0 hξ hB) hcrit

/-- Non-equilibrium quenched tracer variance along a differentiable saddle curve near $\lambda = 0$
(`letter.tex`, Eqs. (E.14)--(E.17); `supplement.tex`, Eqs. (63)--(64)). -/
theorem hasDerivAt_tracer_variance_quenched {rMinus rPlus ξ₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hL : varianceSlopeL rMinus rPlus ξ₀ ≠ 0) (hξ0 : ξ 0 = ξ₀) (hB0 : B 0 = 0)
    (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0)
    (hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ),
      IsCriticalPoint2 (tracerTrial (chiQuenched rMinus rPlus) lam) (ξ lam) (B lam)) :
    B' = 1 / varianceSlopeL rMinus rPlus ξ₀ ∧
      ξ' = tracerVariance varianceKernelQuenched rMinus rPlus ξ₀ := by
  simpa only [tracerVariance_def] using hasDerivAt_tracer_variance_of hL
    (fun lam ↦ (hasDerivAt_chiQuenched_xi _ _ _ _).differentiableAt)
    (fun lam ↦ (hasDerivAt_chiQuenched_B _ _ _ _).differentiableAt)
    (hasDerivAt_deriv_chiQuenched_xi_zero hξ0 hB0 hξ hB)
    (hasDerivAt_deriv_chiQuenched_B_comp_zero hξ0 hB0 hξ hB) hcrit

/-- Non-equilibrium annealed current variance along a differentiable saddle curve near $\lambda = 0$
(`letter.tex`, Eqs. (E.14)--(E.17); `supplement.tex`, Eqs. (63)--(64)). -/
theorem hasDerivAt_current_variance_annealed {a rMinus rPlus j₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hden : 1 + a * varianceSlopeL rMinus rPlus (a * j₀) ≠ 0) (hξ0 : ξ 0 = a * j₀)
    (hB0 : B 0 = 0) (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0)
    (hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ),
      IsCriticalPoint2 (currentTrial (chiAnnealed rMinus rPlus) a lam) (ξ lam) (B lam)) :
    B' = varianceSlopeL rMinus rPlus (a * j₀) /
        (1 + a * varianceSlopeL rMinus rPlus (a * j₀)) ∧
      ξ' = a * currentVariance varianceKernelAnnealed a rMinus rPlus j₀ ∧
      HasDerivAt (fun lam ↦ deriv (fun b ↦ chiAnnealed rMinus rPlus (ξ lam) b) (lam - a * B lam))
        (currentVariance varianceKernelAnnealed a rMinus rPlus j₀) 0 := by
  have hβ0 : (0 : ℝ) - a * B 0 = 0 := by rw [hB0]; ring
  have hβ : HasDerivAt (fun lam ↦ lam - a * B lam) (1 - a * B') 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub (hB.const_mul a)).congr_deriv (by ring)
  rw [currentTrial_eq_localHeight_zero] at hcrit
  simpa only [currentVariance_def, mul_div_assoc] using hasDerivAt_localHeight_variance_of hden
    hξ hB (fun lam ↦ (hasDerivAt_chiAnnealed_xi _ _ _ _).differentiableAt)
    (fun lam ↦ (hasDerivAt_chiAnnealed_B _ _ _ _).differentiableAt)
    (hasDerivAt_deriv_chiAnnealed_xi_zero hξ0 hβ0 hξ hβ)
    (hasDerivAt_deriv_chiAnnealed_B_comp_zero hξ0 hβ0 hξ hβ) hcrit

/-- Non-equilibrium quenched current variance along a differentiable saddle curve near $\lambda = 0$
(`letter.tex`, Eqs. (E.14)--(E.17); `supplement.tex`, Eqs. (63)--(64)). -/
theorem hasDerivAt_current_variance_quenched {a rMinus rPlus j₀ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hden : 1 + a * varianceSlopeL rMinus rPlus (a * j₀) ≠ 0) (hξ0 : ξ 0 = a * j₀)
    (hB0 : B 0 = 0) (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0)
    (hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ),
      IsCriticalPoint2 (currentTrial (chiQuenched rMinus rPlus) a lam) (ξ lam) (B lam)) :
    B' = varianceSlopeL rMinus rPlus (a * j₀) /
        (1 + a * varianceSlopeL rMinus rPlus (a * j₀)) ∧
      ξ' = a * currentVariance varianceKernelQuenched a rMinus rPlus j₀ ∧
      HasDerivAt (fun lam ↦ deriv (fun b ↦ chiQuenched rMinus rPlus (ξ lam) b) (lam - a * B lam))
        (currentVariance varianceKernelQuenched a rMinus rPlus j₀) 0 := by
  have hβ0 : (0 : ℝ) - a * B 0 = 0 := by rw [hB0]; ring
  have hβ : HasDerivAt (fun lam ↦ lam - a * B lam) (1 - a * B') 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub (hB.const_mul a)).congr_deriv (by ring)
  rw [currentTrial_eq_localHeight_zero] at hcrit
  simpa only [currentVariance_def, mul_div_assoc] using hasDerivAt_localHeight_variance_of hden
    hξ hB (fun lam ↦ (hasDerivAt_chiQuenched_xi _ _ _ _).differentiableAt)
    (fun lam ↦ (hasDerivAt_chiQuenched_B _ _ _ _).differentiableAt)
    (hasDerivAt_deriv_chiQuenched_xi_zero hξ0 hβ0 hξ hβ)
    (hasDerivAt_deriv_chiQuenched_B_comp_zero hξ0 hβ0 hξ hβ) hcrit

/-! ## Homogeneous Cumulants & Annealed–Quenched $\sqrt{2}$ Relation -/

/-- Exact integral identity $\int_0^\infty H(u)H(-u)\,\mathrm{d}u = \frac{1}{\sqrt{2\pi}}$
(`letter.tex`, Eq. (E.6)). -/
theorem integral_erfcHalf_mul_neg_Ioi_zero :
    ∫ u in Ioi (0 : ℝ), erfcHalf u * erfcHalf (-u) = 1 / √(2 * π) := by
  let F : ℝ → ℝ := fun u ↦
    u * erfcHalf u * (1 - erfcHalf u) - (1 / √π) * Real.exp (-u ^ 2 / 4) * (1 - 2 * erfcHalf u)
  let f : ℝ → ℝ := fun u ↦ erfcHalf u * erfcHalf (-u) - (1 / π) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (f u) u := fun u ↦ by
    have hdH := hasDerivAt_erfcHalf u
    have hinner : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 4) (-2 * u / 4) u := by
      convert ((hasDerivAt_pow 2 u).neg.div_const 4) using 1; ring
    have hd1 := ((hasDerivAt_id u).mul hdH).mul ((hasDerivAt_const u (1 : ℝ)).sub hdH)
    have hd2 := (((Real.hasDerivAt_exp _).comp u hinner).const_mul (1 / √π)).mul
      ((hasDerivAt_const u (1 : ℝ)).sub (hdH.const_mul 2))
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [f]; rw [erfcHalf_neg]
    have hπ : √π ≠ 0 := by positivity
    have hexp : Real.exp (-u ^ 2 / 4) * Real.exp (-u ^ 2 / 4) =
        Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hcoeff : (1 / √π) * (1 / √π) = 1 / π := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt Real.pi_pos.le]
    rw [← hexp, ← hcoeff]; field_simp [hπ]; ring
  have hf_cont : Continuous f :=
    (continuous_erfcHalf.mul (continuous_erfcHalf.comp continuous_neg)).sub
      (continuous_const.mul (Real.continuous_exp.comp (by fun_prop)))
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) :=
    (integrableOn_erfcHalf_mul_neg_Ioi 0).sub
      (((integrable_exp_neg_mul_sq (b := 1 / 2) (by positivity)).integrableOn).const_mul (1 / π))
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h_sq := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity : (0 : ℝ) < 1 / 4))
    have hterm1 : Tendsto (fun b : ℝ ↦ b * erfcHalf b * (1 - erfcHalf b)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
        (by simpa using h_sq.const_mul 2)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
            exact mul_nonneg (mul_nonneg hb (erfcHalf_nonneg b))
              (sub_nonneg.mpr (erfcHalf_le_one b))) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
      have h1 := mul_le_of_le_one_right (mul_nonneg (by linarith) (erfcHalf_nonneg b))
        (sub_le_self 1 (erfcHalf_nonneg b))
      have h2 := erfcHalf_le_half_exp_neg_sq (by linarith : 0 ≤ b)
      have hb2 : b ≤ b ^ 2 := by nlinarith
      have h3 : b * ((1 / 2 : ℝ) * Real.exp (-b ^ 2 / 4)) ≤
          b ^ 2 * ((1 / 2 : ℝ) * Real.exp (-b ^ 2 / 4)) := by gcongr
      have heq : b ^ 2 * ((1 / 2 : ℝ) * Real.exp (-b ^ 2 / 4)) =
          2 * (((1 / 4 : ℝ) * b ^ 2) ^ 1 * Real.exp (-((1 / 4 : ℝ) * b ^ 2))) := by
        rw [show -((1 / 4 : ℝ) * b ^ 2) = -b ^ 2 / 4 by ring]; ring
      linarith [h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))]
    have hexp_zero : Tendsto (fun b : ℝ ↦ Real.exp (-b ^ 2 / 4)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
          (by norm_num : (0 : ℝ) < 4))).congr fun b ↦ by simp; ring)
    have hmul : Tendsto (fun b : ℝ ↦ (1 / √π) * Real.exp (-b ^ 2 / 4)) atTop (𝓝 0) := by
      simpa using hexp_zero.const_mul (1 / √π)
    have hterm2 : Tendsto (fun b : ℝ ↦ (1 / √π) * Real.exp (-b ^ 2 / 4) * (1 - 2 * erfcHalf b))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun b : ℝ ↦ -((1 / √π) * Real.exp (-b ^ 2 / 4)))
        (by simpa using hmul.neg) hmul
        (by filter_upwards with b
            have : 0 ≤ (1 / √π) * Real.exp (-b ^ 2 / 4) := by positivity
            nlinarith [erfcHalf_le_one b])
        (by filter_upwards with b
            have : 0 ≤ (1 / √π) * Real.exp (-b ^ 2 / 4) := by positivity
            nlinarith [erfcHalf_nonneg b])
    simpa [F] using hterm1.sub hterm2
  have hlim_ftc : Tendsto (fun b : ℝ ↦ ∫ u in (0 : ℝ)..b, f u) atTop (𝓝 0) := by
    have heq : (fun b : ℝ ↦ ∫ u in (0 : ℝ)..b, f u) = fun b ↦ F b - F 0 := funext fun b ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF_deriv u)
        (hf_cont.intervalIntegrable 0 b)
    rw [heq]; simpa [show F 0 = 0 by simp [F] ] using hF_lim.sub_const (F 0)
  have hf_zero : ∫ u in Ioi (0 : ℝ), f u = 0 :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hf_int tendsto_id) hlim_ftc
  have hsplit : ∫ u in Ioi (0 : ℝ), f u =
      (∫ u in Ioi (0 : ℝ), erfcHalf u * erfcHalf (-u)) -
        (1 / π) * (∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
    dsimp [f]; rw [integral_sub (integrableOn_erfcHalf_mul_neg_Ioi 0)
      (((integrable_exp_neg_mul_sq (b := 1 / 2) (by positivity)).integrableOn).const_mul (1 / π)),
      integral_const_mul]
  have hgauss : ∫ u in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) = √(2 * π) / 2 := by
    have hg := integral_gaussian_Ioi (1 / 2 : ℝ)
    rwa [show π / (1 / 2 : ℝ) = 2 * π by ring] at hg
  have hval : (1 / π) * (√(2 * π) / 2) = 1 / √(2 * π) := by
    have hsq : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    have hne : √(2 * π) ≠ 0 := by positivity
    field_simp [hne, Real.pi_pos.ne']; rw [mul_comm π 2, hsq]
  rw [hsplit, hgauss, hval] at hf_zero; linarith

/-- Homogeneous annealed variance kernel $K_{\mathcal{A}}(r, r, 0) = 2r / \sqrt{\pi}$. -/
theorem varianceKernelAnnealed_zero (r : ℝ) :
    varianceKernelAnnealed r r 0 = 2 * r / √π := by
  rw [varianceKernelAnnealed_def, neg_zero, erfcHalfTail_zero]
  ring

/-- Homogeneous quenched variance kernel $K_{\mathcal{Q}}(r, r, 0) = \sqrt{2}\,r / \sqrt{\pi}$. -/
theorem varianceKernelQuenched_zero (r : ℝ) :
    varianceKernelQuenched r r 0 = √2 * r / √π := by
  rw [varianceKernelQuenched_def, neg_zero, integral_erfcHalf_mul_neg_Ioi_zero,
    Real.sqrt_mul zero_le_two]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hπ : √π ≠ 0 := by positivity
  have hs2 : √2 ≠ 0 := by positivity
  field_simp [hπ, hs2]
  rw [h2]
  ring

/-- Annealed-to-quenched $\sqrt{2}$ relation for the homogeneous variance kernels at $x = 0$. -/
theorem varianceKernelAnnealed_zero_eq_sqrt_two_mul_quenched (r : ℝ) :
    varianceKernelAnnealed r r 0 = √2 * varianceKernelQuenched r r 0 := by
  rw [varianceKernelAnnealed_zero, varianceKernelQuenched_zero]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hπ : √π ≠ 0 := by positivity
  field_simp [hπ]
  rw [h2]
  ring

/-- Homogeneous slope factor $L(r, r, 0) = r$. -/
theorem varianceSlopeL_zero (r : ℝ) : varianceSlopeL r r 0 = r := by
  rw [varianceSlopeL_def, neg_zero, erfcHalf_zero]
  ring

/-- Exact annealed integrated-current variance for a uniform profile of density $\bar{\rho}$:
$\langle Q_t^2\rangle_{\mathcal{A}} / \sqrt{t} = 2\bar{\rho}(1 - a\bar{\rho}) / \sqrt{\pi}$
(`letter.tex`, Eq. (E.5)). -/
theorem currentVariance_annealed_uniform {a ρ : ℝ} (h : 1 - a * ρ ≠ 0) :
    currentVariance varianceKernelAnnealed a (renormDensity a ρ) (renormDensity a ρ) 0 =
      2 * ρ * (1 - a * ρ) / √π := by
  rw [currentVariance_def, mul_zero, varianceKernelAnnealed_zero, varianceSlopeL_zero,
    one_add_mul_renormDensity h, renormDensity_def]
  have hπ : √π ≠ 0 := by positivity
  field_simp [h, hπ]

/-- Exact quenched integrated-current variance for a uniform profile of density $\bar{\rho}$:
$\langle Q_t^2\rangle_{\mathcal{Q}} / \sqrt{t} = \sqrt{2}\bar{\rho}(1 - a\bar{\rho}) / \sqrt{\pi}$
(`letter.tex`, Eq. (E.6)). -/
theorem currentVariance_quenched_uniform {a ρ : ℝ} (h : 1 - a * ρ ≠ 0) :
    currentVariance varianceKernelQuenched a (renormDensity a ρ) (renormDensity a ρ) 0 =
      √2 * ρ * (1 - a * ρ) / √π := by
  rw [currentVariance_def, mul_zero, varianceKernelQuenched_zero, varianceSlopeL_zero,
    one_add_mul_renormDensity h, renormDensity_def]
  have hπ : √π ≠ 0 := by positivity
  field_simp [h, hπ]

/-- Exact annealed tracer-position variance for a uniform profile of density $\bar{\rho}$:
$\langle z_t^2\rangle_{\mathcal{A}} / \sqrt{t} = 2(1 - a\bar{\rho}) / (\bar{\rho}\sqrt{\pi})$
(`letter.tex`, Eq. (E.4)). -/
theorem tracerVariance_annealed_uniform {a ρ : ℝ} (hρ : ρ ≠ 0) :
    tracerVariance varianceKernelAnnealed (renormDensity a ρ) (renormDensity a ρ) 0 =
      2 * (1 - a * ρ) / (ρ * √π) := by
  rw [tracerVariance_def, varianceKernelAnnealed_zero, varianceSlopeL_zero, renormDensity_def]
  have hπ : √π ≠ 0 := by positivity
  field_simp [hρ, hπ]

/-- Exact quenched tracer-position variance for a uniform profile of density $\bar{\rho}$:
$\langle z_t^2\rangle_{\mathcal{Q}} / \sqrt{t} =
\sqrt{2}(1 - a\bar{\rho}) / (\bar{\rho}\sqrt{\pi})$ (`letter.tex`, Eq. (E.4)). -/
theorem tracerVariance_quenched_uniform {a ρ : ℝ} (hρ : ρ ≠ 0) :
    tracerVariance varianceKernelQuenched (renormDensity a ρ) (renormDensity a ρ) 0 =
      √2 * (1 - a * ρ) / (ρ * √π) := by
  rw [tracerVariance_def, varianceKernelQuenched_zero, varianceSlopeL_zero, renormDensity_def]
  have hπ : √π ≠ 0 := by positivity
  field_simp [hρ, hπ]

/-- Annealed-to-quenched $\sqrt{2}$ variance ratio $\mathrm{Var}_{\mathcal{A}} =
\sqrt{2}\,\mathrm{Var}_{\mathcal{Q}}$ for both tracer position and integrated current
(`letter.tex`, line 116). -/
theorem annealed_quenched_variance_sqrt_two (a r : ℝ) :
    tracerVariance varianceKernelAnnealed r r 0 =
      √2 * tracerVariance varianceKernelQuenched r r 0 ∧
    currentVariance varianceKernelAnnealed a r r 0 =
      √2 * currentVariance varianceKernelQuenched a r r 0 := by
  refine ⟨?_, ?_⟩
  · rw [tracerVariance_def, tracerVariance_def,
      varianceKernelAnnealed_zero_eq_sqrt_two_mul_quenched]
    ring
  · rw [currentVariance_def, currentVariance_def, mul_zero,
      varianceKernelAnnealed_zero_eq_sqrt_two_mul_quenched]
    ring

/-! ## Homogeneous Local-Height Cumulants (Eqs. (E.4)--(E.6)) -/

/-- Homogeneous local-height mean $-\frac{r}{1 + ar}\zeta$ (`letter.tex`, Eq. (E.4)). -/
def localHeightMeanUniform (a r ζ : ℝ) : ℝ := -(r / (1 + a * r)) * ζ

theorem localHeightMeanUniform_def (a r ζ : ℝ) :
    localHeightMeanUniform a r ζ = -(r / (1 + a * r)) * ζ := by rw [localHeightMeanUniform]

/-- Homogeneous local-height mean in terms of physical density $\bar{\rho}$:
$\langle h_t^{(\mathfrak{z})}\rangle / \sqrt{t} = -\bar{\rho}\zeta$ (`letter.tex`, Eq. (E.4)). -/
theorem localHeightMeanUniform_renormDensity {a ρ : ℝ} (h : 1 - a * ρ ≠ 0) (ζ : ℝ) :
    localHeightMeanUniform a (renormDensity a ρ) ζ = -ρ * ζ := by
  rw [localHeightMeanUniform_def, one_add_mul_renormDensity h, renormDensity_def,
    div_inv_eq_mul, div_mul_cancel₀ _ h]

/-- Homogeneous local-height variance $K(r, r, \zeta / (1 + ar)) / (1 + ar)^2$ (`letter.tex`,
Eqs. (E.5)--(E.6)). -/
def localHeightVariance (K : ℝ → ℝ → ℝ → ℝ) (a r ζ : ℝ) : ℝ :=
  K r r (ζ / (1 + a * r)) / (1 + a * r) ^ 2

theorem localHeightVariance_def (K : ℝ → ℝ → ℝ → ℝ) (a r ζ : ℝ) :
    localHeightVariance K a r ζ = K r r (ζ / (1 + a * r)) / (1 + a * r) ^ 2 := by
  rw [localHeightVariance]

/-- At $\zeta = 0$, the homogeneous local-height variance reduces to `currentVariance`. -/
theorem localHeightVariance_zero (K : ℝ → ℝ → ℝ → ℝ) (a r : ℝ) :
    localHeightVariance K a r 0 = currentVariance K a r r 0 := by
  rw [localHeightVariance_def, currentVariance_def, zero_div, mul_zero, varianceSlopeL_zero]

private theorem isCriticalPoint2_localHeightTrial_uniform_zero {χ : ℝ → ℝ → ℝ} {a r ζ : ℝ}
    (hden : 1 + a * r ≠ 0) (h0 : ∀ x, χ x 0 = 0)
    (hB : HasDerivAt (fun b ↦ χ (ζ / (1 + a * r)) b) (-r * (ζ / (1 + a * r))) 0) :
    IsCriticalPoint2 (localHeightTrial χ a ζ 0) (ζ / (1 + a * r)) 0 := by
  rw [isCriticalPoint2_iff]
  refine ⟨?_, ?_⟩
  · refine (hasDerivAt_const (ζ / (1 + a * r)) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [localHeightTrial_def, mul_zero, zero_add, mul_zero, sub_zero, h0]
  · have hlin : HasDerivAt (fun b ↦ (ζ / (1 + a * r) - ζ) * b) (ζ / (1 + a * r) - ζ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ζ / (1 + a * r) - ζ)
    have harg : HasDerivAt (fun b : ℝ ↦ 0 - a * b) (-a) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub (0 : ℝ)).congr_deriv (by ring)
    have hcomp := hB.comp_of_eq (0 : ℝ) harg (by ring)
    refine ((hlin.add hcomp).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
      dsimp only [Pi.add_apply, Function.comp_apply]; rw [localHeightTrial_def])).congr_deriv ?_
    field_simp [hden]; ring

/-- At $\lambda = 0$, $(\zeta/(1+ar), 0)$ is a critical point of the homogeneous annealed
local-height trial functional (`letter.tex`, Eq. (E.2)). -/
theorem isCriticalPoint2_localHeightTrial_annealed_uniform_zero {a r : ℝ} (hden : 1 + a * r ≠ 0)
    (ζ : ℝ) :
    IsCriticalPoint2 (localHeightTrial (chiAnnealed r r) a ζ 0) (ζ / (1 + a * r)) 0 := by
  refine isCriticalPoint2_localHeightTrial_uniform_zero hden (chiAnnealed_zero_B r r) ?_
  refine (hasDerivAt_chiAnnealed_B_zero r r (ζ / (1 + a * r))).congr_deriv ?_
  linear_combination -r * erfcHalfTail_neg_sub (ζ / (1 + a * r))

/-- At $\lambda = 0$, $(\zeta/(1+ar), 0)$ is a critical point of the homogeneous quenched
local-height trial functional (`letter.tex`, Eq. (E.2)). -/
theorem isCriticalPoint2_localHeightTrial_quenched_uniform_zero {a r : ℝ} (hden : 1 + a * r ≠ 0)
    (ζ : ℝ) :
    IsCriticalPoint2 (localHeightTrial (chiQuenched r r) a ζ 0) (ζ / (1 + a * r)) 0 := by
  refine isCriticalPoint2_localHeightTrial_uniform_zero hden (chiQuenched_zero_B r r) ?_
  refine (hasDerivAt_chiQuenched_B_zero r r (ζ / (1 + a * r))).congr_deriv ?_
  linear_combination -r * erfcHalfTail_neg_sub (ζ / (1 + a * r))

/-- First $\lambda$-derivative of the homogeneous annealed local-height SCGF along a
differentiable saddle curve at $\lambda = 0$ equals `localHeightMeanUniform` (`letter.tex`,
Eq. (E.4)). -/
theorem hasDerivAt_localHeight_mean_annealed_uniform {a r ζ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hden : 1 + a * r ≠ 0) (hξ0 : ξ 0 = ζ / (1 + a * r)) (hB0 : B 0 = 0)
    (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun lam ↦ localHeightTrial (chiAnnealed r r) a ζ lam (ξ lam) (B lam))
      (localHeightMeanUniform a r ζ) 0 := by
  have hcrit : IsCriticalPoint2 (localHeightTrial (chiAnnealed r r) a ζ 0) (ξ 0) (B 0) := by
    rw [hξ0, hB0]; exact isCriticalPoint2_localHeightTrial_annealed_uniform_zero hden ζ
  have hβ : HasDerivAt (fun lam ↦ lam - a * B lam) (1 - a * B') 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub (hB.const_mul a)).congr_deriv (by ring)
  refine (hasDerivAt_localHeightTrial_envelope_of hξ hB (hasDerivAt_chiAnnealed_xi _ _ _ _)
    (hasDerivAt_chiAnnealed_B _ _ _ _) (hasDerivAt_chiAnnealed_comp hξ hβ) hcrit).congr_deriv ?_
  rw [hξ0, hB0, mul_zero, sub_zero, (hasDerivAt_chiAnnealed_B_zero r r _).deriv,
    localHeightMeanUniform_def]
  linear_combination -r * erfcHalfTail_neg_sub (ζ / (1 + a * r))

/-- First $\lambda$-derivative of the homogeneous quenched local-height SCGF along a
differentiable saddle curve at $\lambda = 0$ equals `localHeightMeanUniform` (`letter.tex`,
Eq. (E.4)). -/
theorem hasDerivAt_localHeight_mean_quenched_uniform {a r ζ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hden : 1 + a * r ≠ 0) (hξ0 : ξ 0 = ζ / (1 + a * r)) (hB0 : B 0 = 0)
    (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun lam ↦ localHeightTrial (chiQuenched r r) a ζ lam (ξ lam) (B lam))
      (localHeightMeanUniform a r ζ) 0 := by
  have hcrit : IsCriticalPoint2 (localHeightTrial (chiQuenched r r) a ζ 0) (ξ 0) (B 0) := by
    rw [hξ0, hB0]; exact isCriticalPoint2_localHeightTrial_quenched_uniform_zero hden ζ
  have hβ : HasDerivAt (fun lam ↦ lam - a * B lam) (1 - a * B') 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub (hB.const_mul a)).congr_deriv (by ring)
  refine (hasDerivAt_localHeightTrial_envelope_of hξ hB (hasDerivAt_chiQuenched_xi _ _ _ _)
    (hasDerivAt_chiQuenched_B _ _ _ _) (hasDerivAt_chiQuenched_comp hξ hβ) hcrit).congr_deriv ?_
  rw [hξ0, hB0, mul_zero, sub_zero, (hasDerivAt_chiQuenched_B_zero r r _).deriv,
    localHeightMeanUniform_def]
  linear_combination -r * erfcHalfTail_neg_sub (ζ / (1 + a * r))

/-- Uniform quenched variance kernel $K_{\mathcal{Q}}(r, r, x) = \sqrt{2}\,r / \sqrt{\pi}$ is
independent of $x \in \mathbb{R}$ (`letter.tex`, Eq. (E.6)). -/
theorem varianceKernelQuenched_uniform (r x : ℝ) :
    varianceKernelQuenched r r x = √2 * r / √π := by
  let f : ℝ → ℝ := fun u ↦ erfcHalf u * erfcHalf (-u)
  let g : ℝ → ℝ := fun t ↦ (∫ u in Ioi t, f u) + (∫ u in Ioi (-t), f u)
  have hf_cont : Continuous f :=
    continuous_erfcHalf.mul (continuous_erfcHalf.comp continuous_neg)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hd1 := (integrableOn_erfcHalf_mul_neg_Ioi (t - 1)).hasDerivAt_integral_Ioi
      hf_cont.continuousAt (by linarith : t - 1 < t)
    have hd2 := ((integrableOn_erfcHalf_mul_neg_Ioi (-t - 1)).hasDerivAt_integral_Ioi
      hf_cont.continuousAt (by linarith : -t - 1 < -t)).comp t (hasDerivAt_neg t)
    refine (hd1.add hd2).congr_deriv ?_
    change -f t + -f (-t) * -1 = 0
    dsimp [f]; rw [neg_neg]; ring
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
    (fun t ↦ (hg_deriv t).deriv) x 0
  have hmul : varianceKernelQuenched r r x = varianceKernelQuenched r r 0 := by
    rw [varianceKernelQuenched_def, varianceKernelQuenched_def]
    dsimp [g, f] at hconst; linear_combination r * hconst
  rw [hmul, varianceKernelQuenched_zero]

/-- Along any differentiable saddle curve $(\xi(\lambda), B(\lambda))$ near $\lambda = 0$ for the
homogeneous annealed local-height trial with $\xi(0) = \zeta/(1+ar)$ and $B(0) = 0$, the saddle
slopes satisfy $B'(0) = r/(1+ar)$ and $\xi'(0) = a K_{\mathcal{A}}(r, r, \xi(0)) / (1+ar)^2$, and
the derivative of $\partial_\beta \chi_{\mathcal{A}}(r, r, \xi(\lambda), \lambda - aB(\lambda))$
at $\lambda = 0$ equals `localHeightVariance varianceKernelAnnealed`. -/
theorem hasDerivAt_localHeight_variance_annealed_uniform {a r ζ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hden : 1 + a * r ≠ 0) (hξ0 : ξ 0 = ζ / (1 + a * r)) (hB0 : B 0 = 0)
    (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0)
    (hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ),
      IsCriticalPoint2 (localHeightTrial (chiAnnealed r r) a ζ lam) (ξ lam) (B lam)) :
    B' = r / (1 + a * r) ∧
      ξ' = a * varianceKernelAnnealed r r (ζ / (1 + a * r)) / (1 + a * r) ^ 2 ∧
      HasDerivAt (fun lam ↦ deriv (fun b ↦ chiAnnealed r r (ξ lam) b) (lam - a * B lam))
        (localHeightVariance varianceKernelAnnealed a r ζ) 0 := by
  have hβ0 : (0 : ℝ) - a * B 0 = 0 := by rw [hB0]; ring
  have hβ : HasDerivAt (fun lam ↦ lam - a * B lam) (1 - a * B') 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub (hB.const_mul a)).congr_deriv (by ring)
  have hd1 := hasDerivAt_deriv_chiAnnealed_xi_zero (rMinus := r) (rPlus := r) hξ0 hβ0 hξ hβ
  have hd2 := hasDerivAt_deriv_chiAnnealed_B_comp_zero (rMinus := r) (rPlus := r) hξ0 hβ0 hξ hβ
  rw [varianceSlopeL_uniform] at hd1 hd2
  simpa only [localHeightVariance_def] using hasDerivAt_localHeight_variance_of hden hξ hB
    (fun lam ↦ (hasDerivAt_chiAnnealed_xi _ _ _ _).differentiableAt)
    (fun lam ↦ (hasDerivAt_chiAnnealed_B _ _ _ _).differentiableAt) hd1 hd2 hcrit

/-- Along any differentiable saddle curve $(\xi(\lambda), B(\lambda))$ near $\lambda = 0$ for the
homogeneous quenched local-height trial, the saddle slopes satisfy $B'(0) = r/(1+ar)$ and
$\xi'(0) = a K_{\mathcal{Q}}(r, r, \zeta/(1+ar)) / (1+ar)^2$, and the derivative of
$\partial_\beta \chi_{\mathcal{Q}}(r, r, \xi(\lambda), \lambda - aB(\lambda))$ at $\lambda = 0$
equals `localHeightVariance varianceKernelQuenched`. -/
theorem hasDerivAt_localHeight_variance_quenched_uniform {a r ζ ξ' B' : ℝ} {ξ B : ℝ → ℝ}
    (hden : 1 + a * r ≠ 0) (hξ : HasDerivAt ξ ξ' 0) (hB : HasDerivAt B B' 0)
    (hcrit : ∀ᶠ lam in 𝓝 (0 : ℝ),
      IsCriticalPoint2 (localHeightTrial (chiQuenched r r) a ζ lam) (ξ lam) (B lam)) :
    B' = r / (1 + a * r) ∧
      ξ' = a * varianceKernelQuenched r r (ζ / (1 + a * r)) / (1 + a * r) ^ 2 ∧
      HasDerivAt (fun lam ↦ deriv (fun b ↦ chiQuenched r r (ξ lam) b) (lam - a * B lam))
        (localHeightVariance varianceKernelQuenched a r ζ) 0 := by
  have hB0 : B 0 = 0 := by
    have hx := ((isCriticalPoint2_iff _ _ _).mp hcrit.self_of_nhds).1
    have h1 : HasDerivAt (fun x ↦ ((1 + a * r) * B 0) * x - ζ * B 0 +
        chiQuenched r r 0 (0 - a * B 0)) ((1 + a * r) * B 0) (ξ 0) := by
      simpa using (((hasDerivAt_id (ξ 0)).const_mul ((1 + a * r) * B 0)).sub_const
        (ζ * B 0)).add_const (chiQuenched r r 0 (0 - a * B 0))
    have h0 : (1 + a * r) * B 0 = 0 := (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      rw [localHeightTrial_def, chiQuenched_uniform_eq]; ring)).unique hx
    exact (mul_eq_zero.mp h0).resolve_left hden
  have hβ0 : (0 : ℝ) - a * B 0 = 0 := by rw [hB0]; ring
  have hβ : HasDerivAt (fun lam ↦ lam - a * B lam) (1 - a * B') 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub (hB.const_mul a)).congr_deriv (by ring)
  have hd1 := hasDerivAt_deriv_chiQuenched_xi_zero (rMinus := r) (rPlus := r) rfl hβ0 hξ hβ
  have hd2 := hasDerivAt_deriv_chiQuenched_B_comp_zero (rMinus := r) (rPlus := r) rfl hβ0 hξ hβ
  rw [varianceSlopeL_uniform] at hd1 hd2
  rw [varianceKernelQuenched_uniform, ← varianceKernelQuenched_uniform r (ζ / (1 + a * r))] at hd2
  simpa only [localHeightVariance_def] using hasDerivAt_localHeight_variance_of hden hξ hB
    (fun lam ↦ (hasDerivAt_chiQuenched_xi _ _ _ _).differentiableAt)
    (fun lam ↦ (hasDerivAt_chiQuenched_B _ _ _ _).differentiableAt) hd1 hd2 hcrit

/-- Exact quenched local-height variance for a uniform profile of density $\bar{\rho}$:
$\langle [h_t^{(\mathfrak{z})}]^2\rangle_{\mathcal{Q}} / \sqrt{t} =
\sqrt{2}\bar{\rho}(1 - a\bar{\rho}) / \sqrt{\pi}$, independent of $\zeta \in \mathbb{R}$
(`letter.tex`, Eq. (E.6)). -/
theorem localHeightVariance_quenched_uniform {a ρ : ℝ} (h : 1 - a * ρ ≠ 0) (ζ : ℝ) :
    localHeightVariance varianceKernelQuenched a (renormDensity a ρ) ζ =
      √2 * ρ * (1 - a * ρ) / √π := by
  rw [localHeightVariance_def, varianceKernelQuenched_uniform, one_add_mul_renormDensity h,
    renormDensity_def]
  have hπ : √π ≠ 0 := by positivity
  field_simp [h, hπ]

/-- Exact annealed local-height variance for a uniform profile of density $\bar{\rho}$
(sharp repair of `letter.tex`, Eq. (E.5)):
$\langle [h_t^{(\mathfrak{z})}]^2\rangle_{\mathcal{A}} / \sqrt{t} =
\bar{\rho}(1 - a\bar{\rho})\big(T((1 - a\bar{\rho})\zeta) + T(-(1 - a\bar{\rho})\zeta)\big)$. -/
theorem localHeightVariance_annealed_uniform {a ρ : ℝ} (h : 1 - a * ρ ≠ 0) (ζ : ℝ) :
    localHeightVariance varianceKernelAnnealed a (renormDensity a ρ) ζ =
      ρ * (1 - a * ρ) *
        (erfcHalfTail ((1 - a * ρ) * ζ) + erfcHalfTail (-((1 - a * ρ) * ζ))) := by
  have harg : ζ / (1 + a * renormDensity a ρ) = (1 - a * ρ) * ζ := by
    rw [one_add_mul_renormDensity h]; field_simp [h]
  rw [localHeightVariance_def, varianceKernelAnnealed_def, harg, one_add_mul_renormDensity h,
    renormDensity_def]
  field_simp [h]

private lemma erfcHalfTail_add_neg_gt_zero {x : ℝ} (hx : x ≠ 0) :
    2 / √π < erfcHalfTail x + erfcHalfTail (-x) := by
  let S : ℝ → ℝ := fun t ↦ erfcHalfTail t + erfcHalfTail (-t)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (1 - 2 * erfcHalf t) t := fun t ↦ by
    have hd := (hasDerivAt_erfcHalfTail t).add
      ((hasDerivAt_erfcHalfTail (-t)).comp t (hasDerivAt_neg t))
    refine hd.congr_deriv ?_; rw [erfcHalf_neg]; ring
  have hpos : ∀ {y : ℝ}, 0 < y → 2 / √π < S y := fun {y} hy ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope S (fun t ↦ 1 - 2 * erfcHalf t) hy
      (fun t _ ↦ (hS_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hS_deriv t)
    have hc_pos : 0 < 1 - 2 * erfcHalf c := by
      have := strictAnti_erfcHalf hc.1; rw [erfcHalf_zero] at this; linarith
    have hS0 : S 0 = 2 / √π := by dsimp [S]; rw [neg_zero, erfcHalfTail_zero]; ring
    rw [hS0, sub_zero, eq_div_iff hy.ne'] at hslope; nlinarith
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have heven : S (-x) = S x := by dsimp [S]; rw [neg_neg, add_comm]
    change 2 / √π < S x; rw [← heven]; exact hpos (neg_pos.mpr hlt)
  · exact hpos hgt

/-- For $\bar{\rho} > 0$, $1 - a\bar{\rho} > 0$, and every $\zeta \ne 0$, the homogeneous annealed
local-height variance strictly exceeds $2\bar{\rho}(1 - a\bar{\rho})/\sqrt{\pi}$ (`letter.tex`,
Eq. (E.5)). -/
theorem localHeightVariance_annealed_uniform_gt_of_ne_zero {a ρ ζ : ℝ} (hρ : 0 < ρ)
    (h : 0 < 1 - a * ρ) (hζ : ζ ≠ 0) :
    2 * ρ * (1 - a * ρ) / √π <
      localHeightVariance varianceKernelAnnealed a (renormDensity a ρ) ζ := by
  rw [localHeightVariance_annealed_uniform h.ne']
  have hmul := mul_lt_mul_of_pos_left
    (erfcHalfTail_add_neg_gt_zero (mul_ne_zero h.ne' hζ)) (mul_pos hρ h)
  linarith [show ρ * (1 - a * ρ) * (2 / √π) = 2 * ρ * (1 - a * ρ) / √π by ring]

/-- The homogeneous annealed local-height variance equals $2\bar{\rho}(1 - a\bar{\rho})/\sqrt{\pi}$
if and only if $\zeta = 0$ (`letter.tex`, Eq. (E.5)). -/
theorem localHeightVariance_annealed_uniform_eq_iff {a ρ ζ : ℝ} (hρ : 0 < ρ)
    (h : 0 < 1 - a * ρ) :
    localHeightVariance varianceKernelAnnealed a (renormDensity a ρ) ζ =
      2 * ρ * (1 - a * ρ) / √π ↔ ζ = 0 := by
  refine ⟨fun heq ↦ by_contra fun hζ ↦
    by linarith [localHeightVariance_annealed_uniform_gt_of_ne_zero hρ h hζ], ?_⟩
  rintro rfl
  rw [localHeightVariance_annealed_uniform h.ne', mul_zero, neg_zero, erfcHalfTail_zero]; ring

/-- Concrete counterexamples refuting the $\zeta$-independence claim in `letter.tex`, Eq. (E.5)
(`arXiv:2607.14073v1`, line 254): at $(a, \bar{\rho}, \zeta) = (0, 1, 2)$ (where
`localHeightTrial` reduces identically to `chiAnnealed 1 1 2`) and at
$(a, \bar{\rho}, \zeta) = (1, 1/4, 2)$. -/
theorem erratum_eqE5_annealed_localHeight_variance_counterexample :
    (∀ lam : ℝ, localHeightTrial (chiAnnealed 1 1) 0 2 lam 2 0 = chiAnnealed 1 1 2 lam) ∧
      deriv (deriv (fun lam ↦ chiAnnealed 1 1 2 lam)) 0 = 2 + 2 * erfcHalfTail 2 ∧
      2 * (1 : ℝ) * (1 - 0 * 1) / √π < deriv (deriv (fun lam ↦ chiAnnealed 1 1 2 lam)) 0 ∧
      2 * (1 / 4 : ℝ) * (1 - 1 * (1 / 4)) / √π <
        localHeightVariance varianceKernelAnnealed 1 (renormDensity 1 (1 / 4)) 2 := by
  have hd2 : deriv (deriv (fun lam ↦ chiAnnealed 1 1 2 lam)) 0 = 2 + 2 * erfcHalfTail 2 := by
    rw [(hasDerivAt_deriv_chiAnnealed_B_zero 1 1 2).deriv, varianceKernelAnnealed_def]
    linarith [erfcHalfTail_neg_sub 2]
  refine ⟨fun lam ↦ by rw [localHeightTrial_def]; ring, hd2, ?_, ?_⟩
  · rw [hd2]
    have hsqrt_gt : 1 < √π := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])
    have hdiv : 2 / √π < 2 := by rw [div_lt_iff₀ (by positivity : 0 < √π)]; linarith
    linarith [erfcHalfTail_pos 2, show 2 * (1 : ℝ) * (1 - 0 * 1) / √π = 2 / √π by ring]
  · exact localHeightVariance_annealed_uniform_gt_of_ne_zero (by norm_num) (by norm_num)
      (by norm_num)

/-- Non-degenerate domain witness checking joint satisfiability on concrete physical parameters:
non-equilibrium step densities $a = 1, \bar{\rho}_- = 1/3, \bar{\rho}_+ = 1/5$ and homogeneous
density $a = 1, \bar{\rho} = 1/4$ (including quenched local-height $\zeta$-independence and the
strict annealed local-height excess at $\zeta = 2$). -/
theorem cumulants_domain_witness :
    (∃! ξ₀ : ℝ, IsMeanTracerPos (renormDensity 1 (1 / 3)) (renormDensity 1 (1 / 5)) ξ₀) ∧
      (∃! j₀ : ℝ, IsMeanCurrent 1 (renormDensity 1 (1 / 3)) (renormDensity 1 (1 / 5)) j₀) ∧
      currentVariance varianceKernelAnnealed 1 (renormDensity 1 (1 / 4))
        (renormDensity 1 (1 / 4)) 0 = (3 / 8) / √π ∧
      currentVariance varianceKernelQuenched 1 (renormDensity 1 (1 / 4))
        (renormDensity 1 (1 / 4)) 0 = √2 * (3 / 16) / √π ∧
      localHeightVariance varianceKernelQuenched 1 (renormDensity 1 (1 / 4)) 2 =
        √2 * (3 / 16) / √π ∧
      (3 / 8) / √π <
        localHeightVariance varianceKernelAnnealed 1 (renormDensity 1 (1 / 4)) 2 := by
  have hrm : renormDensity 1 (1 / 3) = 1 / 2 := by rw [renormDensity_def]; norm_num
  have hrp : renormDensity 1 (1 / 5) = 1 / 4 := by rw [renormDensity_def]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrm, hrp]; exact existsUnique_meanTracerPos (by norm_num) (by norm_num)
  · rw [hrm, hrp]; exact existsUnique_meanCurrent (by norm_num) (by norm_num) (by norm_num)
  · rw [currentVariance_annealed_uniform (by norm_num)]; ring
  · rw [currentVariance_quenched_uniform (by norm_num)]; ring
  · rw [localHeightVariance_quenched_uniform (by norm_num) 2]; ring
  · have h := localHeightVariance_annealed_uniform_gt_of_ne_zero (a := 1) (ρ := 1 / 4) (ζ := 2)
      (by norm_num) (by norm_num) (by norm_num)
    linarith [show 2 * (1 / 4 : ℝ) * (1 - 1 * (1 / 4)) / √π = (3 / 8) / √π by ring]

end Papers.arxiv_2607_14073
