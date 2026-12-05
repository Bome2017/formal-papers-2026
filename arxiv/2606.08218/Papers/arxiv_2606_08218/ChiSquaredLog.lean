module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "How Deep Are
   Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs",
   arXiv:2606.08218 (v1), https://arxiv.org/abs/2606.08218. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08218.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Logarithmic Moments and Characteristic Function of $\chi^2_d$

This module establishes the logarithmic integrability, first and second log-moments, tail-excess
decay, $d = 1$ standard-normal specialization (`rem:log_g_sq_integrable`), and non-vanishing of the
characteristic function of $\log X$ for $X \sim \chi^2_d$ ($d \ge 1$):

* `integrable_log_chiSquaredMeasure` and `integrable_sq_log_chiSquaredMeasure` — finiteness of
  $\mathbb{E}[|\log X|]$ and $\mathbb{E}[(\log X)^2]$ for $X \sim \chi^2_d$;
* `integral_log_chiSquaredMeasure` — the identity
  $\mathbb{E}[\log X] = \psi(d/2) + \log 2$;
* `tendsto_integral_posPart_log_sub_atTop` — $\mathbb{E}[(\log X - M)^+] \to 0$ as $M \to \infty$;
* `integrable_abs_log_sq_gaussianReal` and `integral_log_sq_gaussianReal` — Remark
  `rem:log_g_sq_integrable` for $g \sim \mathcal{N}(0, 1)$, showing
  $\mathbb{E}[|\log g^2|] < \infty$ and $\mathbb{E}[\log g^2] = -\gamma - \log 2$;
* `chiSquaredLogCharFun` and `chiSquaredLogCharFun_ne_zero` — the Mellin-transform identity
  $\varphi_{\log \chi^2_d}(t) = 2^{it}\Gamma(d/2 + it)/\Gamma(d/2) \ne 0$ for all $t$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2606_08218

/-! ### Elementary logarithmic envelope bounds on `(0, ∞)` -/

/-- For any `ε > 0` and `x > 0`, `|log x| ≤ (x ^ ε + x ^ (-ε)) / ε`. -/
theorem abs_log_le_rpow_add_inv {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    |Real.log x| ≤ (x ^ ε + x ^ (-ε)) / ε := by
  rcases le_total 1 x with hx1 | hx1
  · have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hpow : Real.log x ≤ x ^ ε / ε := by
      have h1 : Real.log (x ^ ε) ≤ x ^ ε :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)).trans (by linarith)
      rw [Real.log_rpow hx] at h1
      exact (le_div_iff₀' hε).mpr h1
    rw [abs_of_nonneg hlog0]
    have hinv_nn : 0 ≤ x ^ (-ε) := Real.rpow_nonneg hx.le _
    calc
      Real.log x ≤ x ^ ε / ε := hpow
      _ ≤ (x ^ ε + x ^ (-ε)) / ε := by gcongr; linarith
  · have hlog0 : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx
    have h1 : Real.log ((x⁻¹) ^ ε) ≤ (x⁻¹) ^ ε :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hinv_pos ε)).trans (by linarith)
    rw [Real.log_rpow hinv_pos, Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at h1
    rw [abs_of_nonpos hlog0]
    have hpow_nn : 0 ≤ x ^ ε := Real.rpow_nonneg hx.le _
    calc
      -Real.log x ≤ x ^ (-ε) / ε := (le_div_iff₀' hε).mpr h1
      _ ≤ (x ^ ε + x ^ (-ε)) / ε := by gcongr; linarith

/-- Squared logarithmic envelope bound on `(0, ∞)`. -/
theorem sq_log_le_rpow_add_inv {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    (Real.log x) ^ 2 ≤ (2 / ε ^ 2) * (x ^ (2 * ε) + x ^ (-(2 * ε))) := by
  have habs := abs_log_le_rpow_add_inv hε hx
  have hsq : (Real.log x) ^ 2 ≤ ((x ^ ε + x ^ (-ε)) / ε) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq.mpr (by
      rw [abs_abs, abs_of_nonneg (by positivity : 0 ≤ (x ^ ε + x ^ (-ε)) / ε)]
      exact habs)
  have h1 : (x ^ ε + x ^ (-ε)) ^ 2 ≤ 2 * ((x ^ ε) ^ 2 + (x ^ (-ε)) ^ 2) := by
    nlinarith [sq_nonneg (x ^ ε - x ^ (-ε))]
  have hp1 : (x ^ ε) ^ 2 = x ^ (2 * ε) := by
    rw [← Real.rpow_natCast (x ^ ε) 2, ← Real.rpow_mul hx.le]
    ring_nf
  have hp2 : (x ^ (-ε)) ^ 2 = x ^ (-(2 * ε)) := by
    rw [← Real.rpow_natCast (x ^ (-ε)) 2, ← Real.rpow_mul hx.le]
    ring_nf
  calc
    (Real.log x) ^ 2 ≤ (x ^ ε + x ^ (-ε)) ^ 2 / ε ^ 2 := by simpa [div_pow] using hsq
    _ ≤ (2 * (x ^ (2 * ε) + x ^ (-(2 * ε)))) / ε ^ 2 := by
      rw [hp1, hp2] at h1
      gcongr
    _ = (2 / ε ^ 2) * (x ^ (2 * ε) + x ^ (-(2 * ε))) := by ring

/-! ### Integrability against the Gamma weight on `(0, ∞)` -/

/-- `|log x| * exp (-x) * x ^ (a - 1)` is integrable on `(0, ∞)` for every `a > 0`. -/
theorem integrableOn_abs_log_mul_gammaKernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ |Real.log x| * (Real.exp (-x) * x ^ (a - 1))) (Ioi 0) := by
  have hε : 0 < a / 2 := by linarith
  have hdom : IntegrableOn
      (fun x : ℝ ↦ (1 / (a / 2)) *
        (Real.exp (-x) * x ^ (a + a / 2 - 1) + Real.exp (-x) * x ^ (a - a / 2 - 1))) (Ioi 0) := by
    refine ((Real.GammaIntegral_convergent (by linarith : 0 < a + a / 2)).add
      (Real.GammaIntegral_convergent (by linarith : 0 < a - a / 2))).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (Real.measurable_log.norm.mul
      ((Real.measurable_exp.comp measurable_neg).mul
        (measurable_id.pow_const _))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hnonneg : 0 ≤ |Real.log x| * (Real.exp (-x) * x ^ (a - 1)) := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have habs := abs_log_le_rpow_add_inv hε hx'
    have hp1 : x ^ (a - 1) * x ^ (a / 2) = x ^ (a + a / 2 - 1) := by
      rw [← Real.rpow_add hx']
      ring_nf
    have hp2 : x ^ (a - 1) * x ^ (-(a / 2)) = x ^ (a - a / 2 - 1) := by
      rw [← Real.rpow_add hx']
      ring_nf
    calc
      |Real.log x| * (Real.exp (-x) * x ^ (a - 1))
          ≤ ((x ^ (a / 2) + x ^ (-(a / 2))) / (a / 2)) * (Real.exp (-x) * x ^ (a - 1)) := by
        gcongr
      _ = (1 / (a / 2)) *
            (Real.exp (-x) * (x ^ (a - 1) * x ^ (a / 2)) +
              Real.exp (-x) * (x ^ (a - 1) * x ^ (-(a / 2)))) := by ring
      _ = (1 / (a / 2)) *
            (Real.exp (-x) * x ^ (a + a / 2 - 1) + Real.exp (-x) * x ^ (a - a / 2 - 1)) := by
        rw [hp1, hp2]

/-- `(log x)^2 * exp (-x) * x ^ (a - 1)` is integrable on `(0, ∞)` for every `a > 0`. -/
theorem integrableOn_sq_log_mul_gammaKernel {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ 2 * (Real.exp (-x) * x ^ (a - 1))) (Ioi 0) := by
  have hε : 0 < a / 4 := by linarith
  have h2ε : 2 * (a / 4) = a / 2 := by ring
  have hdom : IntegrableOn
      (fun x : ℝ ↦ (2 / (a / 4) ^ 2) *
        (Real.exp (-x) * x ^ (a + a / 2 - 1) + Real.exp (-x) * x ^ (a - a / 2 - 1))) (Ioi 0) := by
    refine ((Real.GammaIntegral_convergent (by linarith : 0 < a + a / 2)).add
      (Real.GammaIntegral_convergent (by linarith : 0 < a - a / 2))).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((Real.measurable_log.pow_const 2).mul
      ((Real.measurable_exp.comp measurable_neg).mul
        (measurable_id.pow_const _))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have hnonneg : 0 ≤ (Real.log x) ^ 2 * (Real.exp (-x) * x ^ (a - 1)) := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hsq := sq_log_le_rpow_add_inv hε hx'
    rw [h2ε] at hsq
    have hp1 : x ^ (a - 1) * x ^ (a / 2) = x ^ (a + a / 2 - 1) := by
      rw [← Real.rpow_add hx']
      ring_nf
    have hp2 : x ^ (a - 1) * x ^ (-(a / 2)) = x ^ (a - a / 2 - 1) := by
      rw [← Real.rpow_add hx']
      ring_nf
    calc
      (Real.log x) ^ 2 * (Real.exp (-x) * x ^ (a - 1))
          ≤ ((2 / (a / 4) ^ 2) * (x ^ (a / 2) + x ^ (-(a / 2)))) *
              (Real.exp (-x) * x ^ (a - 1)) := by
        gcongr
      _ = (2 / (a / 4) ^ 2) *
            (Real.exp (-x) * (x ^ (a - 1) * x ^ (a / 2)) +
              Real.exp (-x) * (x ^ (a - 1) * x ^ (-(a / 2)))) := by ring
      _ = (2 / (a / 4) ^ 2) *
            (Real.exp (-x) * x ^ (a + a / 2 - 1) + Real.exp (-x) * x ^ (a - a / 2 - 1)) := by
        rw [hp1, hp2]

private lemma integrableOn_Ioi_half {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ f (1 / 2 * x)) (Ioi 0) := by
  have h1 : Integrable ((Ioi (0 : ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have h2 := h1.comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have heq : (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator f (1 / 2 * x)) =
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ f (1 / 2 * x)) := by
    funext x
    simp only [indicator, mem_Ioi]
    split_ifs with h1' h2' h2'
    · rfl
    · exfalso; linarith
    · exfalso; linarith
    · rfl
  rw [heq] at h2
  exact (integrable_indicator_iff measurableSet_Ioi).mp h2

/-! ### Exact Digamma integral identity -/

/-- For every `a > 0`, `∫ x in Ioi 0, log x * (exp (-x) * x ^ (a - 1)) = Gamma a * digamma a`. -/
theorem integral_log_mul_gammaKernel {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.log x * (Real.exp (-x) * x ^ (a - 1)) =
      Real.Gamma a * Real.digamma a := by
  have hderiv : deriv Real.Gamma a =
      ∫ t : ℝ in Ioi (0 : ℝ), t ^ (a - 1) * (Real.log t * Real.exp (-t)) :=
    (Real.hasDerivAt_Gamma_of_pos ha).deriv
  have hGam_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hGam_ne, hderiv]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-! ### Logarithmic integrability and moments under `chiSquaredMeasure d` -/

/-- `|log x|` is integrable under `chiSquaredMeasure d` for every `1 ≤ d`. -/
theorem integrable_abs_log_chiSquaredMeasure {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun x : ℝ ↦ |Real.log x|) (TauCeti.Probability.chiSquaredMeasure d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity),
    TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hd_pos one_half_pos]
  simp only [smul_eq_mul]
  have hsub := integrableOn_Ioi_half (integrableOn_abs_log_mul_gammaKernel hd_pos)
  have h2 := integrableOn_Ioi_half (Real.GammaIntegral_convergent hd_pos)
  have hdom : IntegrableOn
      (fun x : ℝ ↦ ((1 / 2) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        (1 / 2) ^ (-((d : ℝ) / 2 - 1))) *
        (|Real.log (1 / 2 * x)| * (Real.exp (-(1 / 2 * x)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1)) +
          Real.log 2 * (Real.exp (-(1 / 2 * x)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1))))
      (Ioi 0) :=
    (hsub.add (h2.const_mul (Real.log 2))).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have hlog_tri : |Real.log x| ≤ |Real.log (1 / 2 * x)| + Real.log 2 := by
    have hdecomp : Real.log x = Real.log (1 / 2 * x) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      ring_nf
    rw [hdecomp]
    exact (abs_add_le _ _).trans
      (by rw [abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))])
  have hpow : x ^ ((d : ℝ) / 2 - 1) =
      (1 / 2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1) := by
    rw [Real.mul_rpow (by norm_num) hx'.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    ring_nf
    simp
  have hGam : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
  have hnonneg : 0 ≤ ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
      x ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * x))) * |Real.log x| := by positivity
  rw [Real.norm_of_nonneg hnonneg, hpow]
  calc
    ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        ((1 / 2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1)) *
        Real.exp (-(1 / 2 * x))) * |Real.log x|
        ≤ ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
            ((1 / 2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1)) *
            Real.exp (-(1 / 2 * x))) * (|Real.log (1 / 2 * x)| + Real.log 2) := by
      gcongr
    _ = ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          (1 / 2 : ℝ) ^ (-((d : ℝ) / 2 - 1))) *
          (|Real.log (1 / 2 * x)| *
            (Real.exp (-(1 / 2 * x)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1)) +
            Real.log 2 * (Real.exp (-(1 / 2 * x)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1))) := by
      ring

/-- `log x` is integrable under `chiSquaredMeasure d` for every `1 ≤ d`. -/
theorem integrable_log_chiSquaredMeasure {d : ℕ} (hd : 1 ≤ d) :
    Integrable Real.log (TauCeti.Probability.chiSquaredMeasure d) :=
  (integrable_abs_log_chiSquaredMeasure hd).mono'
    Real.measurable_log.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by simp)

/-- `(log x)^2` is integrable under `chiSquaredMeasure d` for every `1 ≤ d`. -/
theorem integrable_sq_log_chiSquaredMeasure {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun x : ℝ ↦ (Real.log x) ^ 2) (TauCeti.Probability.chiSquaredMeasure d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity),
    TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hd_pos one_half_pos]
  simp only [smul_eq_mul]
  have hsub := integrableOn_Ioi_half (integrableOn_sq_log_mul_gammaKernel hd_pos)
  have h2 := integrableOn_Ioi_half (Real.GammaIntegral_convergent hd_pos)
  have hdom : IntegrableOn
      (fun x : ℝ ↦ ((1 / 2) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        (1 / 2) ^ (-((d : ℝ) / 2 - 1))) *
        (2 * ((Real.log (1 / 2 * x)) ^ 2 *
          (Real.exp (-(1 / 2 * x)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1))) +
          2 * (Real.log 2) ^ 2 *
            (Real.exp (-(1 / 2 * x)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1)))) (Ioi 0) :=
    ((hsub.const_mul 2).add (h2.const_mul (2 * (Real.log 2) ^ 2))).const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have hsq : (Real.log x) ^ 2 ≤ 2 * (Real.log (1 / 2 * x)) ^ 2 + 2 * (Real.log 2) ^ 2 := by
    have hdecomp : Real.log x = Real.log (1 / 2 * x) + Real.log 2 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      ring_nf
    rw [hdecomp]
    nlinarith [sq_nonneg (Real.log (1 / 2 * x) - Real.log 2)]
  have hpow : x ^ ((d : ℝ) / 2 - 1) =
      (1 / 2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1) := by
    rw [Real.mul_rpow (by norm_num) hx'.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    ring_nf
    simp
  have hGam : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_pos
  have hnonneg : 0 ≤ ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
      x ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * x))) * (Real.log x) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnonneg, hpow]
  calc
    ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        ((1 / 2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1)) *
        Real.exp (-(1 / 2 * x))) * (Real.log x) ^ 2
        ≤ ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
            ((1 / 2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1)) *
            Real.exp (-(1 / 2 * x))) *
            (2 * (Real.log (1 / 2 * x)) ^ 2 + 2 * (Real.log 2) ^ 2) := by
      gcongr
    _ = ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          (1 / 2 : ℝ) ^ (-((d : ℝ) / 2 - 1))) *
          (2 * ((Real.log (1 / 2 * x)) ^ 2 *
            (Real.exp (-(1 / 2 * x)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1))) +
            2 * (Real.log 2) ^ 2 *
              (Real.exp (-(1 / 2 * x)) * (1 / 2 * x) ^ ((d : ℝ) / 2 - 1))) := by
      ring

/-- For `1 ≤ d` and `X ~ χ²_d`, `𝔼[log X] = ψ(d / 2) + log 2`. -/
theorem integral_log_chiSquaredMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∫ x : ℝ, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure d) =
      Real.digamma ((d : ℝ) / 2) + Real.log 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity),
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hd_pos one_half_pos]
  simp only [smul_eq_mul]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
      x ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * x))) * Real.log x)
    (0 : ℝ) (two_pos : (0 : ℝ) < 2)
  rw [mul_zero, smul_eq_mul] at hscale
  have hmul : ∫ x : ℝ in Ioi 0, ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
      x ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * x))) * Real.log x =
      2 * ∫ t : ℝ in Ioi 0, ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        (2 * t) ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * (2 * t)))) * Real.log (2 * t) := by
    rw [hscale]
    ring
  rw [hmul]
  have hrew : ∫ t : ℝ in Ioi 0, ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
      (2 * t) ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * (2 * t)))) * Real.log (2 * t) =
      ∫ t : ℝ in Ioi 0, (1 / (2 * Real.Gamma ((d : ℝ) / 2))) *
        (Real.log 2 * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1)) +
          Real.log t * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 < t := ht
    have hlog2t : Real.log (2 * t) = Real.log 2 + Real.log t :=
      Real.log_mul two_ne_zero ht'.ne'
    have hpow2t : (2 * t) ^ ((d : ℝ) / 2 - 1) =
        (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * t ^ ((d : ℝ) / 2 - 1) :=
      Real.mul_rpow two_pos.le ht'.le
    have hhalf : (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) = 1 / 2 := by
      have : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      ring_nf
      norm_num
    have hexp : -(1 / 2 * (2 * t)) = -t := by ring
    rw [hlog2t, hpow2t, hexp]
    calc
      ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * t ^ ((d : ℝ) / 2 - 1)) * Real.exp (-t)) *
          (Real.log 2 + Real.log t)
          = (((1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1)) /
              Real.Gamma ((d : ℝ) / 2)) *
              (Real.log 2 * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1)) +
                Real.log t * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1))) := by ring
      _ = (1 / (2 * Real.Gamma ((d : ℝ) / 2))) *
            (Real.log 2 * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1)) +
              Real.log t * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1))) := by
        rw [hhalf]
        ring
  rw [hrew, integral_const_mul]
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.log 2 * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1)))
      (Ioi 0) :=
    (Real.GammaIntegral_convergent hd_pos).const_mul _
  have hint2 : IntegrableOn (fun t : ℝ ↦ Real.log t * (Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1)))
      (Ioi 0) := by
    refine (integrableOn_abs_log_mul_gammaKernel hd_pos).mono' ?_ ?_
    · exact (Real.measurable_log.mul ((Real.measurable_exp.comp measurable_neg).mul
        (measurable_id.pow_const _))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hnn : 0 ≤ Real.exp (-t) * t ^ ((d : ℝ) / 2 - 1) :=
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg ht.le _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  rw [integral_add hint1 hint2, integral_const_mul, ← Real.Gamma_eq_integral hd_pos,
    integral_log_mul_gammaKernel hd_pos]
  have hGam_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  field_simp [hGam_ne]
  ring

/-! ### Transfer to `chiSquaredPosMeasure d` on `PosReal = (0, ∞)` -/

/-- `|log x.1|` is integrable under `chiSquaredPosMeasure d` for `1 ≤ d`. -/
theorem integrable_abs_log_chiSquaredPosMeasure {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun x : PosReal ↦ |Real.log x.1|) (chiSquaredPosMeasure d) := by
  have h := integrable_abs_log_chiSquaredMeasure hd
  rw [← map_coe_chiSquaredPosMeasure hd] at h
  exact (integrable_map_measure (Real.measurable_log.norm.aestronglyMeasurable)
    measurable_subtype_coe.aemeasurable).mp h

/-- `log x.1` is integrable under `chiSquaredPosMeasure d` for `1 ≤ d`. -/
theorem integrable_log_chiSquaredPosMeasure {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun x : PosReal ↦ Real.log x.1) (chiSquaredPosMeasure d) := by
  have h := integrable_log_chiSquaredMeasure hd
  rw [← map_coe_chiSquaredPosMeasure hd] at h
  exact (integrable_map_measure Real.measurable_log.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).mp h

/-- `(log x.1)^2` is integrable under `chiSquaredPosMeasure d` for `1 ≤ d`. -/
theorem integrable_sq_log_chiSquaredPosMeasure {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun x : PosReal ↦ (Real.log x.1) ^ 2) (chiSquaredPosMeasure d) := by
  have h := integrable_sq_log_chiSquaredMeasure hd
  rw [← map_coe_chiSquaredPosMeasure hd] at h
  exact (integrable_map_measure (Real.measurable_log.pow_const 2).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).mp h

/-- Under `chiSquaredPosMeasure d` (`1 ≤ d`), `∫ x, log x.1 = ψ(d / 2) + log 2`. -/
theorem integral_log_chiSquaredPosMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∫ x : PosReal, Real.log x.1 ∂(chiSquaredPosMeasure d) =
      Real.digamma ((d : ℝ) / 2) + Real.log 2 := by
  have h := integral_log_chiSquaredMeasure hd
  rw [← map_coe_chiSquaredPosMeasure hd,
    integral_map measurable_subtype_coe.aemeasurable Real.measurable_log.aestronglyMeasurable] at h
  exact h

/-- `𝔼[(log X - M)^+] → 0` as `M → +∞` for `X ~ χ²_d` (`1 ≤ d`). -/
theorem tendsto_integral_posPart_log_sub_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun M : ℝ ↦ ∫ x : PosReal, max 0 (Real.log x.1 - M) ∂(chiSquaredPosMeasure d))
      atTop (nhds 0) := by
  have hdom : Integrable (fun x : PosReal ↦ |Real.log x.1|) (chiSquaredPosMeasure d) :=
    integrable_abs_log_chiSquaredPosMeasure hd
  have h0 : ∫ _ : PosReal, (0 : ℝ) ∂(chiSquaredPosMeasure d) = 0 := by simp
  have ht : Tendsto (fun M : ℝ ↦ ∫ x : PosReal, max 0 (Real.log x.1 - M) ∂(chiSquaredPosMeasure d))
      atTop (nhds (∫ _ : PosReal, (0 : ℝ) ∂(chiSquaredPosMeasure d))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |Real.log x.1|)
      (Eventually.of_forall fun M ↦
        (measurable_const.max ((Real.measurable_log.comp measurable_subtype_coe).sub
          measurable_const)).aestronglyMeasurable)
      ?_ hdom ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      rcases le_total (Real.log x.1 - M) 0 with hle | hge
      · rw [max_eq_left hle]
        exact abs_nonneg _
      · rw [max_eq_right hge]
        calc
          Real.log x.1 - M ≤ Real.log x.1 := by linarith
          _ ≤ |Real.log x.1| := le_abs_self _
    · refine Eventually.of_forall fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Real.log x.1)] with M hM
      exact (max_eq_left (sub_nonpos.mpr hM)).symm
  rwa [h0] at ht

/-! ### Remark `rem:log_g_sq_integrable`: `d = 1` standard normal specialization -/

/-- Exact digamma constant at `d = 1`: `ψ(1 / 2) + log 2 = -γ - log 2`. -/
theorem digamma_one_half_add_log_two :
    Real.digamma (1 / 2) + Real.log 2 = -Real.eulerMascheroniConstant - Real.log 2 := by
  have h1 : ((Real.digamma (1 / 2) : ℝ) : ℂ) = Complex.digamma ((1 / 2 : ℝ) : ℂ) :=
    Complex.digamma_ofReal.symm
  have h2 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  have hlog : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log two_pos.le]
  rw [h2, Complex.digamma_one_half, hlog] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.re_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith

/-- Remark `rem:log_g_sq_integrable` (integrability): for `g ~ 𝒩(0, 1)`, `𝔼[|log(g^2)|] < ∞`. -/
theorem integrable_abs_log_sq_gaussianReal :
    Integrable (fun g : ℝ ↦ |Real.log (g ^ 2)|) (ProbabilityTheory.gaussianReal 0 1) := by
  have hsq : (ProbabilityTheory.gaussianReal 0 1).map (fun g : ℝ ↦ g ^ 2) =
      TauCeti.Probability.chiSquaredMeasure 1 := by
    simp [TauCeti.Probability.gaussianReal_map_sq]
  have h1 : Integrable (fun x : ℝ ↦ |Real.log x|)
      (TauCeti.Probability.chiSquaredMeasure ((1 : ℕ) : ℝ)) :=
    integrable_abs_log_chiSquaredMeasure le_rfl
  rw [Nat.cast_one] at h1
  rw [← hsq] at h1
  exact (integrable_map_measure Real.measurable_log.norm.aestronglyMeasurable
    (by fun_prop)).mp h1

/-- Remark `rem:log_g_sq_integrable` (exact expectation): for `g ~ 𝒩(0, 1)`,
`𝔼[log(g^2)] = ψ(1/2) + log 2 = -γ - log 2`. -/
theorem integral_log_sq_gaussianReal :
    ∫ g : ℝ, Real.log (g ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      -Real.eulerMascheroniConstant - Real.log 2 := by
  have hsq : (ProbabilityTheory.gaussianReal 0 1).map (fun g : ℝ ↦ g ^ 2) =
      TauCeti.Probability.chiSquaredMeasure 1 := by
    simp [TauCeti.Probability.gaussianReal_map_sq]
  have h1 : ∫ x : ℝ, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ((1 : ℕ) : ℝ)) =
      Real.digamma (((1 : ℕ) : ℝ) / 2) + Real.log 2 :=
    integral_log_chiSquaredMeasure le_rfl
  rw [Nat.cast_one] at h1
  rw [← hsq, integral_map (by fun_prop) Real.measurable_log.aestronglyMeasurable] at h1
  exact h1.trans digamma_one_half_add_log_two

/-! ### Characteristic function of `log χ²_d` and non-vanishing on `ℝ` -/

/-- The characteristic function `φ_{log χ²_d}(t) = 𝔼[exp(i t log X)]` for `X ~ χ²_d`. -/
def chiSquaredLogCharFun (d : ℕ) (t : ℝ) : ℂ :=
  ∫ x : PosReal, Complex.exp (Complex.I * (t : ℂ) * (Real.log x.1 : ℂ))
    ∂(chiSquaredPosMeasure d)

/-- `chiSquaredLogCharFun d t` equals the Mathlib characteristic function of the law of `log X`
for `X ~ χ²_d`. -/
theorem chiSquaredLogCharFun_eq_charFun (d : ℕ) (t : ℝ) :
    chiSquaredLogCharFun d t =
      MeasureTheory.charFun ((chiSquaredPosMeasure d).map (fun x : PosReal ↦ Real.log x.1)) t := by
  have h1 := integral_map (Real.measurable_log.comp measurable_subtype_coe).aemeasurable
    (by fun_prop : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
      ((chiSquaredPosMeasure d).map (fun x : PosReal ↦ Real.log x.1)))
  rw [MeasureTheory.charFun_apply_real]
  exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
    congr 1
    dsimp only [Function.comp_apply]
    ring)).trans h1.symm

/-- Mellin-transform formula for the characteristic function of `log χ²_d`:
`φ_{log χ²_d}(t) = 2^{i t} Γ(d/2 + i t) / Γ(d/2)`. -/
theorem chiSquaredLogCharFun_eq_Gamma {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    chiSquaredLogCharFun d t =
      (2 : ℂ) ^ (Complex.I * (t : ℂ)) * Complex.Gamma ((d : ℂ) / 2 + Complex.I * (t : ℂ)) /
        Complex.Gamma ((d : ℂ) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hs_re : (0 : ℝ) < ((d : ℂ) / 2 + Complex.I * (t : ℂ)).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hmeas_c : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)))
      ((chiSquaredPosMeasure d).map Subtype.val) := by
    exact ((Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        Real.measurable_log))).aestronglyMeasurable)
  have hmap : chiSquaredLogCharFun d t =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))
        ∂(TauCeti.Probability.chiSquaredMeasure d) := by
    rw [chiSquaredLogCharFun, ← map_coe_chiSquaredPosMeasure hd]
    exact (integral_map measurable_subtype_coe.aemeasurable hmeas_c).symm
  rw [hmap, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity),
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hd_pos one_half_pos]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun x : ℝ ↦ ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
      x ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * x))) •
      Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)))
    (0 : ℝ) (two_pos : (0 : ℝ) < 2)
  rw [mul_zero] at hscale
  have hsmul : (2 : ℝ) •
      ∫ x : ℝ in Ioi 0, ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        (2 * x) ^ ((d : ℝ) / 2 - 1) * Real.exp (-(1 / 2 * (2 * x)))) •
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (2 * x) : ℂ)) =
      ((2 : ℂ) ^ (Complex.I * (t : ℂ)) / ((Real.Gamma ((d : ℝ) / 2) : ℝ) : ℂ)) *
        Complex.GammaIntegral ((d : ℂ) / 2 + Complex.I * (t : ℂ)) := by
    rw [← integral_smul, Complex.GammaIntegral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx' : 0 < x := hx
    have hlog2x : ((Real.log (2 * x) : ℝ) : ℂ) =
        ((Real.log 2 : ℝ) : ℂ) + ((Real.log x : ℝ) : ℂ) := by
      rw [Real.log_mul two_ne_zero hx'.ne', Complex.ofReal_add]
    have hpow2x : (2 * x) ^ ((d : ℝ) / 2 - 1) =
        (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * x ^ ((d : ℝ) / 2 - 1) :=
      Real.mul_rpow two_pos.le hx'.le
    have hhalf : (1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) = 1 / 2 := by
      have : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      ring_nf
      norm_num
    have hexp : -(1 / 2 * (2 * x)) = -x := by ring
    have hcpow2 : (2 : ℂ) ^ (Complex.I * (t : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (Real.log 2 : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_log two_pos.le]
      congr 1
      ring
    have hcpowx : (x : ℂ) ^ (((d : ℂ) / 2 + Complex.I * (t : ℂ)) - 1) =
        ((x ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
      have hexp_eq : ((d : ℂ) / 2 + Complex.I * (t : ℂ)) - 1 =
          (((d : ℝ) / 2 - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ) := by
        push_cast; ring
      have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx'.ne'
      rw [hexp_eq, Complex.cpow_add _ _ hx_c, Complex.ofReal_cpow hx'.le]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hx_c, ← Complex.ofReal_log hx'.le]
      congr 1
      ring
    rw [hlog2x, hpow2x, hexp, hcpow2, hcpowx, Complex.real_smul, Complex.real_smul]
    have hmul_exp : Complex.exp (Complex.I * (t : ℂ) * ((Real.log 2 : ℂ) + (Real.log x : ℂ))) =
        Complex.exp (Complex.I * (t : ℂ) * (Real.log 2 : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
      rw [mul_add, Complex.exp_add]
    rw [hmul_exp]
    have hcoeff : (2 : ℝ) *
        ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * x ^ ((d : ℝ) / 2 - 1)) * Real.exp (-x)) =
        (1 / Real.Gamma ((d : ℝ) / 2)) * (Real.exp (-x) * x ^ ((d : ℝ) / 2 - 1)) := by
      calc
        (2 : ℝ) *
            ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
              ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * x ^ ((d : ℝ) / 2 - 1)) * Real.exp (-x))
            = (2 * ((1 / 2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1)) /
                Real.Gamma ((d : ℝ) / 2)) * (Real.exp (-x) * x ^ ((d : ℝ) / 2 - 1)) := by ring
        _ = (1 / Real.Gamma ((d : ℝ) / 2)) * (Real.exp (-x) * x ^ ((d : ℝ) / 2 - 1)) := by
          rw [hhalf]
          ring
    have hcoeff_c : (((2 : ℝ) : ℂ) *
        ((((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
            ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * x ^ ((d : ℝ) / 2 - 1)) *
            Real.exp (-x)) : ℝ) : ℂ)) =
        ((1 / Real.Gamma ((d : ℝ) / 2) : ℝ) : ℂ) *
          ((-(x : ℂ)).exp * ((x ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ)) := by
      have h1 := congrArg Complex.ofReal hcoeff
      push_cast [Complex.ofReal_exp] at h1 ⊢
      exact h1
    calc
      ((2 : ℝ) : ℂ) *
          ((((((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
              ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * x ^ ((d : ℝ) / 2 - 1)) *
              Real.exp (-x)) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (t : ℂ) * (Real.log 2 : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))))
          = (((2 : ℝ) : ℂ) *
              ((((1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
                ((2 : ℝ) ^ ((d : ℝ) / 2 - 1) * x ^ ((d : ℝ) / 2 - 1)) *
                Real.exp (-x)) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (t : ℂ) * (Real.log 2 : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))) := by ring
      _ = (((1 / Real.Gamma ((d : ℝ) / 2) : ℝ) : ℂ) *
              ((-(x : ℂ)).exp * ((x ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ))) *
            (Complex.exp (Complex.I * (t : ℂ) * (Real.log 2 : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))) := by
        rw [hcoeff_c]
      _ = Complex.exp (Complex.I * (t : ℂ) * (Real.log 2 : ℂ)) /
            (Real.Gamma ((d : ℝ) / 2) : ℂ) *
            (((Real.exp (-x) : ℝ) : ℂ) *
              (((x ^ ((d : ℝ) / 2 - 1) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)))) := by
        rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg]
        ring
  rw [← hscale, hsmul, ← Complex.Gamma_eq_integral hs_re, ← Complex.Gamma_ofReal]
  push_cast
  ring

/-- The characteristic function of `log χ²_d` (`1 ≤ d`) never vanishes on `ℝ`. -/
theorem chiSquaredLogCharFun_ne_zero {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    chiSquaredLogCharFun d t ≠ 0 := by
  rw [chiSquaredLogCharFun_eq_Gamma hd t]
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hs_re : (0 : ℝ) < ((d : ℂ) / 2 + Complex.I * (t : ℂ)).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  have hd_re : (0 : ℝ) < ((d : ℂ) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.natCast_re]
    exact hd_pos
  refine div_ne_zero (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos hs_re))
    (Complex.Gamma_ne_zero_of_re_pos hd_re)
  rw [Complex.cpow_def_of_ne_zero two_ne_zero]
  exact Complex.exp_ne_zero _

end Papers.arxiv_2606_08218
