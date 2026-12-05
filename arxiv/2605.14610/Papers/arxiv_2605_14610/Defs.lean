module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Zabolotnii, "Parametrically Adaptive
   Transition Polynomial: a Signed-Parity Continuous-alpha Extension of Kunchenko Stochastic
   Polynomials", arXiv:2605.14610 (v5), https://arxiv.org/abs/2605.14610v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fractional-Power Basis Functions, Fractional Moments, and PATP Exponents

Foundational definitions and algebraic/analytic lemmas for the Parametrically Adaptive Transition
Polynomial (PATP) construction of `arXiv:2605.14610v5`:

- Signed and unsigned fractional-power functions `fracPowerEven` ($g_p^+(x) = |x|^p$) and
  `fracPowerOdd` ($g_p^-(x) = \mathrm{sign}(x)\,|x|^p$), parity symmetries, and pointwise
  differentiation `hasDerivAt_fracPowerOdd` away from $0$.
- Fractional absolute moments `fracAbsMoment` ($\nu_q = \mathbb{E}[|\xi|^q]$) and signed
  fractional moments `fracSignedMoment` ($\sigma_q = \mathbb{E}[\mathrm{sign}(\xi)\,|\xi|^q]$),
  vanishing of $\sigma_q$ for symmetric laws, integer-order specializations, and local
  integrability of $|x|^{p-1}$ near $0$ under a bounded density.
- The canonical quadratic PATP exponent map `patpExponent` ($p_i(\alpha)$), equivalence with
  three-node Lagrange interpolation at $\{0, 1/2, 1\}$, uniqueness of the quadratic interpolant,
  and boundary/positivity properties.
- The Form-B PATP basis family `patpBasis` ($\varphi_i(\xi; \alpha)$), odd symmetry, and
  boundary specializations at $\alpha = 0$ (fractal), $\alpha = 1/2$ (degenerate linear), and
  $\alpha = 1$ (signed-parity integer power).

## Main declarations

- `Papers.arxiv_2605_14610.fracPowerEven`, `Papers.arxiv_2605_14610.fracPowerOdd`,
  `Papers.arxiv_2605_14610.hasDerivAt_fracPowerOdd`.
- `Papers.arxiv_2605_14610.fracAbsMoment`, `Papers.arxiv_2605_14610.fracSignedMoment`,
  `Papers.arxiv_2605_14610.fracSignedMoment_eq_zero_of_symm`,
  `Papers.arxiv_2605_14610.integrableOn_rpow_abs_sub_one_of_bounded_density`.
- `Papers.arxiv_2605_14610.patpExponent`, `Papers.arxiv_2605_14610.patpExponent_eq_lagrange`,
  `Papers.arxiv_2605_14610.patpExponent_zero`, `Papers.arxiv_2605_14610.patpExponent_half`,
  `Papers.arxiv_2605_14610.patpExponent_one`,
  `Papers.arxiv_2605_14610.mul_patpExponent_eq_sq_add`,
  `Papers.arxiv_2605_14610.patpExponent_pos_of_le_five`,
  `Papers.arxiv_2605_14610.patpExponent_neg_at_minimizer`,
  `Papers.arxiv_2605_14610.forall_mem_Icc_patpExponent_pos_iff`,
  `Papers.arxiv_2605_14610.not_forall_patpExponent_pos`,
  `Papers.arxiv_2605_14610.patpExponent_six_special_values`,
  `Papers.arxiv_2605_14610.patpExponent_gt_neg_half_of_le_nine`.
- `Papers.arxiv_2605_14610.patpBasis`, `Papers.arxiv_2605_14610.patpBasis_eq_fracPowerOdd`,
  `Papers.arxiv_2605_14610.patpBasis_neg`, `Papers.arxiv_2605_14610.patpBasis_zero`,
  `Papers.arxiv_2605_14610.patpBasis_half`, `Papers.arxiv_2605_14610.patpBasis_one`,
  `Papers.arxiv_2605_14610.continuousAt_patpBasis`.

## Source correspondence

- `sec2_background.tex`:
  - `\label{eq:fracmoment-def}`: `fracAbsMoment`.
  - `\label{eq:gp-def}`: `fracPowerEven`, `fracPowerOdd`, `fracSignedMoment`.
- `sec3_patp_definition.tex`:
  - `\label{eq:patp-basis-def}`: `patpBasis`, `patpBasis_eq_fracPowerOdd`.
  - `\label{eq:patp-constraints}`, `\label{eq:p-i-final}`:
    `patpExponent`, `patpExponent_eq_lagrange`, `patpExponent_zero`, `patpExponent_half`,
    `patpExponent_one`, `patpExponent_unique_quadratic`, `mul_patpExponent_eq_sq_add`,
    `patpExponent_pos_of_le_five`, `forall_mem_Icc_patpExponent_pos_iff`.
  - `\S\ref{sec:patp:limits}`: `patpBasis_zero`, `patpBasis_half`, `patpBasis_one`,
    `patpBasis_one_odd`, `patpBasis_neg`.
- `appx_technical_notes.tex`:
  - `\label{app:local-integrability}`: `integrableOn_rpow_abs_sub_one_of_bounded_density`.

## Formalization notes

- In `sec3_patp_definition.tex` (§3.1, line 22), the manuscript writes
  $p_i(\alpha) : [0, 1] \to \mathbb{R}_+$ for $i \ge 2$. Completing the square gives
  $i\,p_i(\alpha) = 2\bigl((i - 1)\alpha - \frac{i - 3}{4}\bigr)^2 + \frac{8 - (i - 3)^2}{8}$
  (`mul_patpExponent_eq_sq_add`), so $p_i(\alpha) > 0$ on $[0, 1]$ holds if and only if
  $i \le 5$ (`forall_mem_Icc_patpExponent_pos_iff`); for every $i \ge 6$, $p_i(\alpha)$ attains
  $\frac{8 - (i - 3)^2}{8i} < 0$ at $\alpha = \frac{i - 3}{4(i - 1)} \in (0, 1/4)$
  (`patpExponent_neg_at_minimizer`, `not_forall_patpExponent_pos`,
  `patpExponent_six_special_values`). See `Papers/arxiv_2605_14610/README.md`
  (## Formalization Notes).
-/

@[expose] public section

namespace Papers.arxiv_2605_14610

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### Fractional-power basis functions -/

/-- Even fractional-power basis function $g_p^+(x) = |x|^p$. -/
noncomputable def fracPowerEven (p x : ℝ) : ℝ :=
  |x| ^ p

/-- Definitional unfolding of `fracPowerEven`. -/
theorem fracPowerEven_def (p x : ℝ) : fracPowerEven p x = |x| ^ p := rfl

/-- Sign-preserving (odd) fractional-power basis function $g_p^-(x) = \mathrm{sign}(x)\,|x|^p$. -/
noncomputable def fracPowerOdd (p x : ℝ) : ℝ :=
  Real.sign x * |x| ^ p

/-- Definitional unfolding of `fracPowerOdd`. -/
theorem fracPowerOdd_def (p x : ℝ) : fracPowerOdd p x = Real.sign x * |x| ^ p := rfl

@[simp]
theorem fracPowerEven_neg (p x : ℝ) : fracPowerEven p (-x) = fracPowerEven p x := by
  simp [fracPowerEven]

@[simp]
theorem fracPowerOdd_neg (p x : ℝ) : fracPowerOdd p (-x) = -fracPowerOdd p x := by
  simp [fracPowerOdd, Real.sign_neg]

@[simp]
theorem fracPowerOdd_zero (p : ℝ) : fracPowerOdd p 0 = 0 := by
  simp [fracPowerOdd]

@[simp]
theorem fracPowerEven_nonneg (p x : ℝ) : 0 ≤ fracPowerEven p x :=
  Real.rpow_nonneg (abs_nonneg x) p

@[simp]
theorem fracPowerOdd_one (x : ℝ) : fracPowerOdd 1 x = x := by
  rw [fracPowerOdd, Real.rpow_one]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

@[simp]
theorem fracPowerOdd_natCast_odd {n : ℕ} (hn : Odd n) (x : ℝ) :
    fracPowerOdd (n : ℝ) x = x ^ n := by
  rw [fracPowerOdd, Real.rpow_natCast]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx, hn.neg_pow]; ring
  · rcases hn with ⟨k, rfl⟩; simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

/-- Multiplying $x$ by $g_p^-(x) = \mathrm{sign}(x)|x|^p$ collapses parity to $|x|^{p+1}$. -/
theorem mul_fracPowerOdd {p : ℝ} (hp : p ≠ -1) (x : ℝ) :
    x * fracPowerOdd p x = |x| ^ (p + 1) := by
  rw [fracPowerOdd]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]
    have habs : |x| = -x := abs_of_neg hx
    have hpos : 0 < |x| := abs_pos.mpr hx.ne
    calc
      x * (-1 * |x| ^ p) = |x| * |x| ^ p := by rw [habs]; ring
      _ = |x| ^ (1 : ℝ) * |x| ^ p := by rw [Real.rpow_one]
      _ = |x| ^ (p + 1) := by rw [← Real.rpow_add hpos, add_comm]
  · have hp1 : p + 1 ≠ 0 := by intro h; exact hp (by linarith)
    simp [Real.zero_rpow hp1]
  · rw [Real.sign_of_pos hx]
    have habs : |x| = x := abs_of_pos hx
    have hpos : 0 < |x| := abs_pos.mpr hx.ne'
    calc
      x * (1 * |x| ^ p) = |x| * |x| ^ p := by rw [habs]; ring
      _ = |x| ^ (1 : ℝ) * |x| ^ p := by rw [Real.rpow_one]
      _ = |x| ^ (p + 1) := by rw [← Real.rpow_add hpos, add_comm]

/-- Squaring $g_p^-(x) = \mathrm{sign}(x)|x|^p$ yields $|x|^{2p}$. -/
theorem sq_fracPowerOdd {p : ℝ} (hp : p ≠ 0) (x : ℝ) : (fracPowerOdd p x) ^ 2 = |x| ^ (2 * p) := by
  rw [fracPowerOdd]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]
    have hpos : 0 < |x| := abs_pos.mpr hx.ne
    calc
      (-1 * |x| ^ p) ^ 2 = (|x| ^ p) ^ 2 := by ring
      _ = |x| ^ (p * 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
      _ = |x| ^ (2 * p) := by ring_nf
  · simp [Real.zero_rpow hp, Real.zero_rpow (mul_ne_zero two_ne_zero hp)]
  · rw [Real.sign_of_pos hx]
    have hpos : 0 < |x| := abs_pos.mpr hx.ne'
    calc
      (1 * |x| ^ p) ^ 2 = (|x| ^ p) ^ 2 := by ring
      _ = |x| ^ (p * 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
      _ = |x| ^ (2 * p) := by ring_nf

/-- Pointwise derivative of the signed-parity fractional power $g_p^-(x) = \mathrm{sign}(x)|x|^p$
away from $x = 0$: $\frac{d}{dx} g_p^-(x) = p\,|x|^{p-1}$. -/
theorem hasDerivAt_fracPowerOdd (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fracPowerOdd p) (p * |x| ^ (p - 1)) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · have hev : fracPowerOdd p =ᶠ[𝓝 x] fun y ↦ -((-y) ^ p) := by
      filter_upwards [eventually_lt_nhds hneg] with y hy
      rw [fracPowerOdd, Real.sign_of_neg hy, abs_of_neg hy]
      ring
    have hneg_pos : 0 < -x := neg_pos.mpr hneg
    have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).neg
    have h2 : HasDerivAt (fun y : ℝ ↦ (-y) ^ p) (p * (-x) ^ (p - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hneg_pos.ne')).comp x h1
    have h3 : HasDerivAt (fun y : ℝ ↦ -((-y) ^ p)) (-(p * (-x) ^ (p - 1) * (-1))) x := h2.neg
    refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hneg]
    ring
  · have hev : fracPowerOdd p =ᶠ[𝓝 x] fun y ↦ y ^ p := by
      filter_upwards [eventually_gt_nhds hpos] with y hy
      rw [fracPowerOdd, Real.sign_of_pos hy, abs_of_pos hy, one_mul]
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hpos]

/-- Measurability of `fracPowerEven p`. -/
@[fun_prop]
theorem measurable_fracPowerEven (p : ℝ) : Measurable (fracPowerEven p) := by
  unfold fracPowerEven
  fun_prop

/-- Measurability of `fracPowerOdd p`. -/
@[fun_prop]
theorem measurable_fracPowerOdd (p : ℝ) : Measurable (fracPowerOdd p) := by
  unfold fracPowerOdd
  have hsign : Measurable Real.sign := by
    have hfun : Real.sign = fun x : ℝ ↦ if 0 < x then 1 else if x < 0 then -1 else 0 := by
      ext x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [Real.sign_of_neg hx, not_lt.mpr hx.le, hx]
      · simp
      · simp [Real.sign_of_pos hx, hx]
    rw [hfun]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)
  exact hsign.mul (by fun_prop)

/-! ### Fractional absolute and signed moments -/

section FractionalMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Fractional absolute moment $\nu_q(\xi) = \mathbb{E}[|\xi|^q]$. -/
noncomputable def fracAbsMoment (X : Ω → ℝ) (q : ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, |X ω| ^ q ∂μ

/-- Signed fractional moment $\sigma_q(\xi) = \mathbb{E}[\mathrm{sign}(\xi)\,|\xi|^q]$. -/
noncomputable def fracSignedMoment (X : Ω → ℝ) (q : ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, fracPowerOdd q (X ω) ∂μ

/-- Definitional unfolding of `fracAbsMoment`. -/
theorem fracAbsMoment_def (X : Ω → ℝ) (q : ℝ) (μ : Measure Ω) :
    fracAbsMoment X q μ = ∫ ω, |X ω| ^ q ∂μ := rfl

/-- Definitional unfolding of `fracSignedMoment`. -/
theorem fracSignedMoment_def (X : Ω → ℝ) (q : ℝ) (μ : Measure Ω) :
    fracSignedMoment X q μ = ∫ ω, Real.sign (X ω) * |X ω| ^ q ∂μ := rfl

@[simp]
theorem fracAbsMoment_nonneg (X : Ω → ℝ) (q : ℝ) (μ : Measure Ω) :
    0 ≤ fracAbsMoment X q μ :=
  integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω)) q

@[simp]
theorem fracAbsMoment_zero (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    fracAbsMoment X 0 μ = 1 := by
  simp [fracAbsMoment]

/-- For a centered random variable ($\mathbb{E}[\xi] = 0$), the first signed fractional moment
$\sigma_1(\xi)$ vanishes. -/
theorem fracSignedMoment_one_eq_zero {X : Ω → ℝ} {μ : Measure Ω} (h0 : ∫ ω, X ω ∂μ = 0) :
    fracSignedMoment X 1 μ = 0 := by
  simp only [fracSignedMoment, fracPowerOdd_one]
  exact h0

/-- The second fractional absolute moment $\nu_2(\xi)$ of a centered random variable equals its
variance $c_2 = \mathrm{Var}(\xi)$. -/
theorem fracAbsMoment_two_eq_variance {X : Ω → ℝ} {μ : Measure Ω}
    (hX : MemLp X 2 μ) (h0 : ∫ ω, X ω ∂μ = 0) :
    fracAbsMoment X 2 μ = variance X μ := by
  rw [variance_eq_integral hX.aemeasurable, h0]
  simp only [sub_zero, fracAbsMoment, Real.rpow_two, sq_abs]

/-- For a centered random variable, $\sigma_3(\xi) = \mathbb{E}[\xi^3] = c_3$. -/
theorem fracSignedMoment_three_eq_integral_cube (X : Ω → ℝ) (μ : Measure Ω) :
    fracSignedMoment X 3 μ = ∫ ω, X ω ^ 3 ∂μ := by
  simp only [fracSignedMoment]
  congr 1 with ω
  exact fracPowerOdd_natCast_odd (by decide : Odd 3) (X ω)

/-- Every signed fractional moment $\sigma_q(\xi)$ vanishes for a symmetric distribution
(`IdentDistrib X (-X) μ μ`). -/
theorem fracSignedMoment_eq_zero_of_symm {X : Ω → ℝ} {μ : Measure Ω}
    (hsymm : IdentDistrib X (-X) μ μ) (q : ℝ) :
    fracSignedMoment X q μ = 0 := by
  have hmap : μ.map X = μ.map (-X) := hsymm.map_eq
  have h1 : fracSignedMoment X q μ = ∫ x, fracPowerOdd q x ∂(μ.map X) :=
    (integral_map hsymm.aemeasurable_fst (measurable_fracPowerOdd q).aestronglyMeasurable).symm
  have h2 : ∫ x, fracPowerOdd q x ∂(μ.map (-X)) = ∫ ω, fracPowerOdd q (-X ω) ∂μ :=
    integral_map hsymm.aemeasurable_snd (measurable_fracPowerOdd q).aestronglyMeasurable
  rw [hmap, h2] at h1
  simp only [fracPowerOdd_neg, integral_neg] at h1
  rw [fracSignedMoment] at h1 ⊢
  linarith

/-- **Local integrability at the origin**: if a measure $\mu$ on
$\mathbb{R}$ has density bounded by $M \ge 0$ on $[-\varepsilon, \varepsilon]$, then for every
$p > 0$ the singular derivative integrand $|x|^{p-1}$ is integrable on $[-\varepsilon, \varepsilon]$
with $\int_{[-\varepsilon, \varepsilon]} |x|^{p-1}\,d\mu(x) \le \frac{2M}{p}\varepsilon^p$. -/
theorem integrableOn_rpow_abs_sub_one_of_bounded_density {μ : Measure ℝ}
    {ε M p : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hp : 0 < p)
    (hdom : μ.restrict (Icc (-ε) ε) ≤ ENNReal.ofReal M • volume.restrict (Icc (-ε) ε)) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (p - 1)) (Icc (-ε) ε) μ ∧
      ∫ x in Icc (-ε) ε, |x| ^ (p - 1) ∂μ ≤ 2 * M / p * ε ^ p := by
  have hp1 : p - 1 + 1 = p := sub_add_cancel p 1
  have hpos_ii : IntervalIntegrable (fun x : ℝ ↦ x ^ (p - 1)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpos_int : IntegrableOn (fun x : ℝ ↦ x ^ (p - 1)) (Ioc 0 ε) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).mp hpos_ii
  have hvol_int : IntegrableOn (fun x : ℝ ↦ |x| ^ (p - 1)) (Icc (-ε) ε) volume := by
    have hIoc : IntegrableOn (fun x : ℝ ↦ |x| ^ (p - 1)) (Ioc (-ε) ε) volume := by
      have hneg_int : IntegrableOn (fun x : ℝ ↦ (-x) ^ (p - 1)) (Ioc (-ε) 0) volume := by
        have hcomp := hpos_int.comp_neg
        have hpre : (-Ioc (0 : ℝ) ε) = Ico (-ε) 0 := by
          ext x; simp
        rw [hpre] at hcomp
        exact hcomp.congr_set_ae Ico_ae_eq_Ioc.symm
      have hunion : Ioc (-ε) ε = Ioc (-ε) 0 ∪ Ioc 0 ε :=
        (Ioc_union_Ioc_eq_Ioc (by linarith) hε.le).symm
      rw [hunion]
      refine IntegrableOn.union ?_ ?_
      · exact hneg_int.congr_fun (fun x hx ↦ by rw [abs_of_nonpos hx.2]) measurableSet_Ioc
      · exact hpos_int.congr_fun (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
    exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hsmul_int : IntegrableOn (fun x : ℝ ↦ |x| ^ (p - 1)) (Icc (-ε) ε)
      (ENNReal.ofReal M • volume) := by
    rw [IntegrableOn, Measure.restrict_smul]
    exact hvol_int.smul_measure ENNReal.ofReal_ne_top
  have hμ_int : IntegrableOn (fun x : ℝ ↦ |x| ^ (p - 1)) (Icc (-ε) ε) μ := by
    unfold IntegrableOn
    refine Integrable.mono_measure hsmul_int ?_
    rw [Measure.restrict_smul]
    exact hdom
  refine ⟨hμ_int, ?_⟩
  have hle1 : ∫ x in Icc (-ε) ε, |x| ^ (p - 1) ∂μ ≤
      ∫ x in Icc (-ε) ε, |x| ^ (p - 1) ∂(ENNReal.ofReal M • volume) := by
    refine integral_mono_measure ?_ (ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg x) _) ?_
    · rw [Measure.restrict_smul]; exact hdom
    · exact hsmul_int
  have hvol_val : ∫ x in Icc (-ε) ε, |x| ^ (p - 1) ∂volume = 2 / p * ε ^ p := by
    rw [integral_Icc_eq_integral_Ioc]
    have hunion : Ioc (-ε) ε = Ioc (-ε) 0 ∪ Ioc 0 ε :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) hε.le).symm
    have hdisj : Disjoint (Ioc (-ε) 0) (Ioc 0 ε) := Set.Ioc_disjoint_Ioc_of_le (le_refl 0)
    have hIoc_int : IntegrableOn (fun x : ℝ ↦ |x| ^ (p - 1)) (Ioc (-ε) ε) volume :=
      hvol_int.congr_set_ae Ioc_ae_eq_Icc
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hIoc_int.mono_set (Ioc_subset_Ioc_right hε.le))
      (hIoc_int.mono_set (Ioc_subset_Ioc_left (by linarith)))]
    have hright : ∫ x in Ioc 0 ε, |x| ^ (p - 1) ∂volume = ε ^ p / p := by
      have hcongr : ∫ x in Ioc 0 ε, |x| ^ (p - 1) ∂volume =
          ∫ x in Ioc 0 ε, x ^ (p - 1) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_pos hx.1]
      rw [hcongr, ← intervalIntegral.integral_of_le hε.le,
        integral_rpow (Or.inl (by linarith : -1 < p - 1)), hp1, Real.zero_rpow hp.ne', sub_zero]
    have hleft : ∫ x in Ioc (-ε) 0, |x| ^ (p - 1) ∂volume = ε ^ p / p := by
      have hcongr : ∫ x in Ioc (-ε) 0, |x| ^ (p - 1) ∂volume =
          ∫ x in Ioc (-ε) 0, (-x) ^ (p - 1) ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_nonpos hx.2]
      rw [hcongr, ← intervalIntegral.integral_of_le (by linarith : -ε ≤ 0),
        intervalIntegral.integral_comp_neg (fun x : ℝ ↦ x ^ (p - 1)), neg_zero, neg_neg,
        integral_rpow (Or.inl (by linarith : -1 < p - 1)), hp1, Real.zero_rpow hp.ne', sub_zero]
    rw [hleft, hright]
    ring
  calc
    ∫ x in Icc (-ε) ε, |x| ^ (p - 1) ∂μ ≤
        ∫ x in Icc (-ε) ε, |x| ^ (p - 1) ∂(ENNReal.ofReal M • volume) := hle1
    _ = M * ∫ x in Icc (-ε) ε, |x| ^ (p - 1) ∂volume := by
        rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hM, smul_eq_mul]
    _ = 2 * M / p * ε ^ p := by
        rw [hvol_val]
        ring

end FractionalMoments

/-! ### Canonical quadratic PATP exponent parameterization -/

/-- Canonical quadratic PATP exponent parameterization:
$$p_i(\alpha) = \frac{1}{i} + \left(4 - i - \frac{3}{i}\right)\alpha
  + \left(2i - 4 + \frac{2}{i}\right)\alpha^2.$$
For $i = 1$, $p_1(\alpha) = 1$ identically. -/
noncomputable def patpExponent (i : ℕ) (α : ℝ) : ℝ :=
  (1 : ℝ) / i + (4 - (i : ℝ) - 3 / i) * α + (2 * (i : ℝ) - 4 + 2 / i) * α ^ 2

/-- Definitional unfolding of `patpExponent`. -/
theorem patpExponent_def (i : ℕ) (α : ℝ) :
    patpExponent i α =
      (1 : ℝ) / i + (4 - (i : ℝ) - 3 / i) * α + (2 * (i : ℝ) - 4 + 2 / i) * α ^ 2 := rfl

/-- Equivalence of `patpExponent` with the three-node Lagrange interpolation polynomial at
$\{0, 1/2, 1\}$ with values $\{1/i, 1, i\}$. -/
theorem patpExponent_eq_lagrange (i : ℕ) (α : ℝ) :
    patpExponent i α =
      (2 / (i : ℝ)) * (α - 1 / 2) * (α - 1) - 4 * α * (α - 1) + 2 * (i : ℝ) * α * (α - 1 / 2) := by
  unfold patpExponent
  ring

@[simp]
theorem patpExponent_one_index (α : ℝ) : patpExponent 1 α = 1 := by
  unfold patpExponent
  norm_num

@[simp]
theorem patpExponent_zero {i : ℕ} (hi : i ≠ 0) : patpExponent i 0 = 1 / (i : ℝ) := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  unfold patpExponent
  field_simp
  ring

theorem patpExponent_half {i : ℕ} (hi : i ≠ 0) : patpExponent i (1 / 2) = 1 := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  unfold patpExponent
  field_simp
  ring

@[simp]
theorem patpExponent_one {i : ℕ} (hi : i ≠ 0) : patpExponent i 1 = (i : ℝ) := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  unfold patpExponent
  field_simp
  ring

/-- Uniqueness of the quadratic interpolant: any quadratic
$q(\alpha) = a_0 + a_1 \alpha + a_2 \alpha^2$ satisfying $q(0) = 1/i$, $q(1/2) = 1$, and
$q(1) = i$ coincides identically with `patpExponent i`. -/
theorem patpExponent_unique_quadratic {i : ℕ} {a₀ a₁ a₂ : ℝ}
    (h0 : a₀ + a₁ * 0 + a₂ * 0 ^ 2 = 1 / (i : ℝ))
    (hh : a₀ + a₁ * (1 / 2) + a₂ * (1 / 2) ^ 2 = 1)
    (h1 : a₀ + a₁ * 1 + a₂ * 1 ^ 2 = (i : ℝ)) (α : ℝ) :
    a₀ + a₁ * α + a₂ * α ^ 2 = patpExponent i α := by
  norm_num [one_div] at h0 hh h1
  have ha₀ : a₀ = 1 / (i : ℝ) := by rw [one_div]; exact h0
  have ha₂ : a₂ = 2 * (i : ℝ) - 4 + 2 / (i : ℝ) := by rw [div_eq_mul_inv]; linarith
  have ha₁ : a₁ = 4 - (i : ℝ) - 3 / (i : ℝ) := by rw [div_eq_mul_inv]; linarith
  rw [ha₀, ha₁, ha₂, patpExponent_def]

/-- Explicit closed form for $p_2(\alpha) = \frac{1}{2} + \frac{1}{2}\alpha + \alpha^2$. -/
theorem patpExponent_two (α : ℝ) :
    patpExponent 2 α = 1 / 2 + 1 / 2 * α + α ^ 2 := by
  unfold patpExponent
  norm_num

/-- Strict positivity of $p_2(\alpha)$ for all real $\alpha$: $p_2(\alpha) \ge 7/16 > 0$. -/
theorem patpExponent_two_pos (α : ℝ) : 0 < patpExponent 2 α := by
  rw [patpExponent_two]
  nlinarith [sq_nonneg (α + 1 / 4)]

/-- Completing the square for $i\,p_i(\alpha)$ ($i \neq 0$):
$$i\,p_i(\alpha) = 2\left((i - 1)\alpha - \frac{i - 3}{4}\right)^2 + \frac{8 - (i - 3)^2}{8}.$$ -/
theorem mul_patpExponent_eq_sq_add {i : ℕ} (hi : i ≠ 0) (α : ℝ) :
    (i : ℝ) * patpExponent i α =
      2 * (((i : ℝ) - 1) * α - ((i : ℝ) - 3) / 4) ^ 2 + (8 - ((i : ℝ) - 3) ^ 2) / 8 := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  unfold patpExponent
  field_simp [hi']
  ring

/-- Strict positivity of $p_i(\alpha)$ on all of $\mathbb{R}$ for $1 \le i \le 5$. -/
theorem patpExponent_pos_of_le_five {i : ℕ} (hi1 : 1 ≤ i) (hi5 : i ≤ 5) (α : ℝ) :
    0 < patpExponent i α := by
  interval_cases i
  · rw [patpExponent_one_index]; norm_num
  · exact patpExponent_two_pos α
  · unfold patpExponent; norm_num; nlinarith [sq_nonneg α]
  · unfold patpExponent; norm_num; nlinarith [sq_nonneg (α - 1 / 12)]
  · unfold patpExponent; norm_num; nlinarith [sq_nonneg (α - 1 / 8)]

/-- For every $i \ge 6$, the vertex $\alpha_*(i) = \frac{i - 3}{4(i - 1)}$ lies strictly inside
$(0, 1/4) \subseteq [0, 1]$ and satisfies
$p_i(\alpha_*(i)) = \frac{8 - (i - 3)^2}{8i} < 0$, refuting the claim in
`sec3_patp_definition.tex` (§3.1, line 22) that $p_i(\alpha) : [0, 1] \to \mathbb{R}_+$ for all
$i \ge 2$. -/
theorem patpExponent_neg_at_minimizer {i : ℕ} (hi : 6 ≤ i) :
    (((i : ℝ) - 3) / (4 * ((i : ℝ) - 1))) ∈ Ioo (0 : ℝ) (1 / 4) ∧
      patpExponent i (((i : ℝ) - 3) / (4 * ((i : ℝ) - 1))) =
        (8 - ((i : ℝ) - 3) ^ 2) / (8 * (i : ℝ)) ∧
      patpExponent i (((i : ℝ) - 3) / (4 * ((i : ℝ) - 1))) < 0 := by
  have hi6 : (6 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith
  set α₀ : ℝ := ((i : ℝ) - 3) / (4 * ((i : ℝ) - 1))
  have hmem : α₀ ∈ Ioo (0 : ℝ) (1 / 4) := by
    refine ⟨div_pos (by linarith) (by linarith), ?_⟩
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hval : patpExponent i α₀ = (8 - ((i : ℝ) - 3) ^ 2) / (8 * (i : ℝ)) := by
    have hmul := mul_patpExponent_eq_sq_add (i := i) (by omega) α₀
    have hvertex : ((i : ℝ) - 1) * α₀ - ((i : ℝ) - 3) / 4 = 0 := by
      dsimp only [α₀]
      field_simp [hm_pos.ne']
      ring
    rw [hvertex, zero_pow two_ne_zero, mul_zero, zero_add] at hmul
    rw [eq_div_iff (mul_ne_zero (by norm_num) hi_pos.ne')]
    linarith
  refine ⟨hmem, hval, ?_⟩
  rw [hval]
  exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)

/-- Sharp characterization of positivity of $p_i(\alpha)$ on $[0, 1]$ for $i \ge 1$:
$p_i(\alpha) > 0$ for all $\alpha \in [0, 1]$ if and only if $i \le 5$. -/
theorem forall_mem_Icc_patpExponent_pos_iff {i : ℕ} (hi : 1 ≤ i) :
    (∀ α ∈ Icc (0 : ℝ) 1, 0 < patpExponent i α) ↔ i ≤ 5 := by
  refine ⟨fun h ↦ ?_, fun hi5 α _ ↦ patpExponent_pos_of_le_five hi hi5 α⟩
  by_contra hgt
  have hi6 : 6 ≤ i := by omega
  obtain ⟨hmem, _, hneg⟩ := patpExponent_neg_at_minimizer hi6
  have hIcc : ((i : ℝ) - 3) / (4 * ((i : ℝ) - 1)) ∈ Icc (0 : ℝ) 1 :=
    ⟨hmem.1.le, by linarith [hmem.2]⟩
  linarith [h _ hIcc]

/-- Formal refutation of the unqualified positivity statement
$p_i(\alpha) : [0, 1] \to \mathbb{R}_+$ for all $i \ge 2$
(`sec3_patp_definition.tex`, §3.1, line 22). -/
theorem not_forall_patpExponent_pos :
    ¬ ∀ i : ℕ, 2 ≤ i → ∀ α ∈ Icc (0 : ℝ) 1, 0 < patpExponent i α := by
  intro hall
  have hle : 6 ≤ 5 :=
    (forall_mem_Icc_patpExponent_pos_iff (i := 6) (by omega)).mp (hall 6 (by omega))
  omega

/-- Concrete roots and negative minimum of $p_6(\alpha)$ inside $(0, 1)$:
$p_6(1/10) = 0$, $p_6(1/5) = 0$, and $p_6(3/20) = -1/48 < 0$. -/
theorem patpExponent_six_special_values :
    patpExponent 6 (1 / 10) = 0 ∧
      patpExponent 6 (1 / 5) = 0 ∧
      patpExponent 6 (3 / 20) = -1 / 48 := by
  unfold patpExponent
  norm_num

/-- For every $1 \le i \le 9$ and all real $\alpha$, $p_i(\alpha) > -1/2$ (so $|x|^{2 p_i(\alpha)}$
is locally integrable at the origin against bounded densities). -/
theorem patpExponent_gt_neg_half_of_le_nine {i : ℕ} (hi1 : 1 ≤ i) (hi9 : i ≤ 9) (α : ℝ) :
    -1 / 2 < patpExponent i α := by
  have hmul := mul_patpExponent_eq_sq_add (i := i) (by omega) α
  have hsq : 0 ≤ (((i : ℝ) - 1) * α - ((i : ℝ) - 3) / 4) ^ 2 := sq_nonneg _
  interval_cases i <;> norm_num at hmul ⊢ <;> linarith

/-! ### Form-B PATP basis family and limiting regimes -/

/-- Form-B PATP basis function $\varphi_i(\xi; \alpha)$ for 1-based index $i \ge 1$:
$\varphi_1(\xi; \alpha) = \xi$ and
$\varphi_i(\xi; \alpha) = \mathrm{sign}(\xi)\,|\xi|^{p_i(\alpha)}$ for $i \ge 2$. -/
noncomputable def patpBasis (i : ℕ) (α ξ : ℝ) : ℝ :=
  if i ≤ 1 then ξ else fracPowerOdd (patpExponent i α) ξ

/-- Definitional unfolding of `patpBasis`. -/
theorem patpBasis_def (i : ℕ) (α ξ : ℝ) :
    patpBasis i α ξ = if i ≤ 1 then ξ else Real.sign ξ * |ξ| ^ patpExponent i α := rfl

@[simp]
theorem patpBasis_one_index (α ξ : ℝ) : patpBasis 1 α ξ = ξ := by
  simp [patpBasis]

theorem patpBasis_of_two_le {i : ℕ} (hi : 2 ≤ i) (α ξ : ℝ) :
    patpBasis i α ξ = fracPowerOdd (patpExponent i α) ξ := by
  simp [patpBasis, not_le.mpr (Nat.lt_of_lt_of_le Nat.one_lt_two hi)]

/-- Uniform `fracPowerOdd` representation of `patpBasis` for all $i \ge 1$ (including $i = 1$,
where $p_1(\alpha) = 1$ and $g_1^-(\xi) = \xi$). -/
theorem patpBasis_eq_fracPowerOdd {i : ℕ} (hi : 1 ≤ i) (α ξ : ℝ) :
    patpBasis i α ξ = fracPowerOdd (patpExponent i α) ξ := by
  unfold patpBasis
  split_ifs with hle
  · have h1 : i = 1 := by omega
    subst h1
    rw [patpExponent_one_index, fracPowerOdd_one]
  · rfl

/-- Odd symmetry of every PATP basis function: $\varphi_i(-\xi; \alpha) = -\varphi_i(\xi; \alpha)$
(`\S\ref{sec:patp:family}`, `patpBasis_odd`). -/
@[simp]
theorem patpBasis_neg (i : ℕ) (α ξ : ℝ) : patpBasis i α (-ξ) = -patpBasis i α ξ := by
  unfold patpBasis
  split_ifs <;> simp

@[simp]
theorem patpBasis_eval_zero (i : ℕ) (α : ℝ) : patpBasis i α 0 = 0 := by
  unfold patpBasis
  split_ifs <;> simp

/-- Fractal regime ($\alpha = 0$): $\varphi_i(\xi; 0) = \mathrm{sign}(\xi)\,|\xi|^{1/i}$ for
$i \ge 2$ (`\S\ref{sec:patp:limits}`). -/
theorem patpBasis_zero {i : ℕ} (hi : 2 ≤ i) (ξ : ℝ) :
    patpBasis i 0 ξ = fracPowerOdd (1 / (i : ℝ)) ξ := by
  rw [patpBasis_of_two_le hi, patpExponent_zero (by omega)]

/-- Degenerate linear regime ($\alpha = 1/2$): every basis function collapses to the identity
$\varphi_i(\xi; 1/2) = \xi$ (`\S\ref{sec:patp:limits}`, `patpBasis_at_half`). -/
theorem patpBasis_half (i : ℕ) (ξ : ℝ) :
    patpBasis i (1 / 2) ξ = ξ := by
  unfold patpBasis
  split_ifs with h
  · rfl
  · rw [patpExponent_half (by omega), fracPowerOdd_one]

/-- Signed-parity integer-power regime ($\alpha = 1$):
$\varphi_i(\xi; 1) = \mathrm{sign}(\xi)|\xi|^i$ for $i \ge 2$ (`\S\ref{sec:patp:limits}`). -/
theorem patpBasis_one {i : ℕ} (hi : 2 ≤ i) (ξ : ℝ) :
    patpBasis i 1 ξ = fracPowerOdd (i : ℝ) ξ := by
  rw [patpBasis_of_two_le hi, patpExponent_one (by omega)]

/-- At $\alpha = 1$, odd-index PATP basis functions coincide identically with the classical integer
powers $\varphi_i(\xi; 1) = \xi^i$ (`\S\ref{sec:patp:limits}`). -/
theorem patpBasis_one_odd {i : ℕ} (hodd : Odd i) (ξ : ℝ) :
    patpBasis i 1 ξ = ξ ^ i := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hodd.pos) with rfl | hgt
  · simp
  · rw [patpBasis_one hgt, fracPowerOdd_natCast_odd hodd]

/-- Measurability of `patpBasis i α`. -/
@[fun_prop]
theorem measurable_patpBasis (i : ℕ) (α : ℝ) : Measurable (patpBasis i α) := by
  unfold patpBasis
  split_ifs
  · exact measurable_id
  · exact measurable_fracPowerOdd _

/-- Pointwise continuity of `patpBasis i α` at every nonzero $x \neq 0$, valid for all real
exponents $p_i(\alpha)$ without any positivity assumption. -/
theorem continuousAt_patpBasis (i : ℕ) (α : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (patpBasis i α) x := by
  unfold patpBasis
  split_ifs
  · exact continuous_id.continuousAt
  · exact (hasDerivAt_fracPowerOdd (patpExponent i α) hx).continuousAt

end Papers.arxiv_2605_14610
