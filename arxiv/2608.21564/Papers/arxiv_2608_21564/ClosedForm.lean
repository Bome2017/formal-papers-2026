module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aamir Mahmood, "Average Finite-Blocklength
Packet Error Rate over Nakagami-$m$ Fading via a Logistic--Lerch Approximation", arXiv:2608.21564
(v1), https://arxiv.org/abs/2608.21564v1. Original paper copyright (c) 2026 Aamir Mahmood, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2608_21564/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LerchTranscendent
public import Papers.arxiv_2608_21564.Defs
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Closed-Form Average PER via the Lerch Transcendent and Asymptotic Limits

This module formalizes Proposition 1, the divergence of the defining Lerch power series in the
positive-threshold regime, the generalized Gauss--Laguerre quadrature representation, and the
asymptotic consistency limits of Aamir Mahmood, *"Average Finite-Blocklength Packet Error Rate
over Nakagami-$m$ Fading via a Logistic--Lerch Approximation"*, `arXiv:2608.21564v1`, under
standard Lean axioms:

## Main declarations

* `Papers.arxiv_2608_21564.avgPerLogisticClosed`,
  `Papers.arxiv_2608_21564.avgPerLogisticClosed_def`: single-term closed-form average PER
  $(s b)^m e^{a/b} \Phi(-e^{a/b}, m, s b + 1)$ where $s = m / \bar\gamma$.
* `Papers.arxiv_2608_21564.avgPerLogisticClosed_pos`,
  `Papers.arxiv_2608_21564.avgPerLogisticClosed_lt_one`,
  `Papers.arxiv_2608_21564.avgPerLogisticClosed_le_one`: strict $(0, 1)$ probability bounds for
  the closed-form expression across all real $m > 0$, $\bar\gamma > 0$, $b > 0$, and
  $a \in \mathbb{R}$.
* `Papers.arxiv_2608_21564.avgPerLogistic_eq_scaled_integral`,
  `Papers.arxiv_2608_21564.avgPerLogistic_eq_closed`: exact reduction of the Nakagami-$m$
  average of `condPerLogistic a b` to `avgPerLogisticClosed m γBar a b` for arbitrary real $m > 0$
  (including sub-Rayleigh $1/2 \le m < 1$).
* `Papers.arxiv_2608_21564.not_summable_lerchPhi_series_of_pos`: divergence of the defining
  Dirichlet-type power series $\sum_{n=0}^\infty (-e^{a/b})^n / (n + s b + 1)^m$ whenever $a > 0$
  and $b > 0$ (so $|-e^{a/b}| > 1$), necessitating the Laplace integral continuation.
* `Papers.arxiv_2608_21564.avgPerLogisticClosed_eq_gaussLaguerre`: normalized generalized
  Gauss--Laguerre integral representation on $(0, \infty)$ with weight $u^{m-1} e^{-u}$.
* `Papers.arxiv_2608_21564.tendsto_avgPerLogisticClosed_nhdsGT_zero`: convergence of the
  closed-form average PER to the classical Nakagami-$m$ outage probability
  $P(m, m\gamma^\star / \bar\gamma)$ as $b \to 0^+$.
* `Papers.arxiv_2608_21564.tendsto_avgPerLogisticClosed_atTop_snr`,
  `Papers.arxiv_2608_21564.tendsto_avgPerLogisticClosed_nhdsGT_zero_snr`: high-SNR limit
  $\bar P_e(\bar\gamma) \to 0$ as $\bar\gamma \to +\infty$ and low-SNR limit
  $\bar P_e(\bar\gamma) \to \acute P_e(0)$ as $\bar\gamma \to 0^+$.

## Source correspondence

* Section III (`sec:closed`, Proposition 1 and Eqs. (5)--(8)): `avgPerLogisticClosed`,
  `avgPerLogistic_eq_scaled_integral`, `avgPerLogistic_eq_closed`,
  `not_summable_lerchPhi_series_of_pos`, `tendsto_avgPerLogisticClosed_nhdsGT_zero`.
* Section V (`sec:opt`, Eq. (10) boundary SNR limits):
  `tendsto_avgPerLogisticClosed_atTop_snr`, `tendsto_avgPerLogisticClosed_nhdsGT_zero_snr`.
* Section VI (`sec:results`, Gauss--Laguerre quadrature rescaling):
  `avgPerLogisticClosed_eq_gaussLaguerre`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2608_21564

/-! ### Helper lemmas: scaling, positivity, and algebraic integrand identity -/

private lemma integral_Ioi_comp_mul_left {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hfb : IntegrableOn (fun x : ℝ ↦ f (b * x)) (Ioi (0 : ℝ))) :
    ∫ γ in Ioi (0 : ℝ), f γ = b * ∫ x in Ioi (0 : ℝ), f (b * x) := by
  have h1 : Tendsto (fun T : ℝ ↦ ∫ x in (0 : ℝ)..T, f (b * x)) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f (b * x))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hfb tendsto_id
  have h2 : Tendsto (fun T : ℝ ↦ ∫ γ in (0 : ℝ)..(b * T), f γ) atTop
      (𝓝 (∫ γ in Ioi (0 : ℝ), f γ)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hf (tendsto_id.const_mul_atTop hb)
  have h_eq : (fun T : ℝ ↦ ∫ γ in (0 : ℝ)..(b * T), f γ) =
      fun T : ℝ ↦ b * ∫ x in (0 : ℝ)..T, f (b * x) := by
    ext T
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T) (c := b)
      f hb.ne'
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  rw [h_eq] at h2
  exact tendsto_nhds_unique h2 (h1.const_mul b)

private lemma nakagamiSnrPDF_pos_of_pos {m γBar γ : ℝ} (hm : 0 < m) (hγBar : 0 < γBar)
    (hγ : 0 < γ) :
    0 < nakagamiSnrPDF m γBar γ := by
  rw [nakagamiSnrPDF_of_pos hm hγBar hγ]
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  positivity

private lemma integrableOn_condPerLogistic_mul_nakagamiSnrPDF {m γBar : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (a b : ℝ) :
    IntegrableOn (fun γ : ℝ ↦ condPerLogistic a b γ * nakagamiSnrPDF m γBar γ)
      (Ioi (0 : ℝ)) := by
  refine integrableOn_mul_nakagamiSnrPDF_of_bdd (M := 1) hm hγBar
    (continuous_condPerLogistic a b).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ _
  rw [Real.norm_of_nonneg (condPerLogistic_pos a b γ).le]
  exact (condPerLogistic_lt_one a b γ).le

private lemma scaled_logistic_integrand_eq {m γBar b x : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hb : 0 < b) (hx : 0 < x) (a : ℝ) :
    condPerLogistic a b (b * x) * nakagamiSnrPDF m γBar (b * x) =
      ((m / γBar) ^ m * b ^ (m - 1) * Real.exp (a / b) / Real.Gamma m) *
        (x ^ (m - 1) * Real.exp (-((m / γBar * b + 1) * x)) /
          (1 - -Real.exp (a / b) * Real.exp (-x))) := by
  have hbx : 0 < b * x := mul_pos hb hx
  rw [condPerLogistic_def, nakagamiSnrPDF_of_pos hm hγBar hbx,
    Real.mul_rpow hb.le hx.le, Real.div_rpow hm.le hγBar.le]
  have hexp_num : Real.exp (-((m / γBar * b + 1) * x)) =
      Real.exp (-(m * (b * x) / γBar)) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_den : Real.exp ((b * x - a) / b) = Real.exp x * Real.exp (-(a / b)) := by
    rw [← Real.exp_add]
    congr 1
    have hb_ne : b ≠ 0 := hb.ne'
    field_simp
    ring
  have hden_pos : 0 < 1 + Real.exp x * Real.exp (-(a / b)) := by positivity
  have hden2_pos : 0 < 1 + Real.exp (a / b) * Real.exp (-x) := by positivity
  rw [neg_mul, sub_neg_eq_add, hexp_num, hexp_den]
  field_simp
  have hexp1 : Real.exp x * Real.exp (-(a / b)) * Real.exp (a / b) * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [add_mul, add_mul, one_mul, hexp1, add_comm]

/-! ### Closed-form average PER in terms of the Lerch transcendent -/

/-- Closed-form Nakagami-`m` average PER for the logistic surrogate:
`(s * b) ^ m * exp (a / b) * Φ (-exp (a / b), m, s * b + 1)` with `s = m / γBar`. -/
def avgPerLogisticClosed (m γBar a b : ℝ) : ℝ :=
  (m / γBar * b) ^ m * Real.exp (a / b) *
    Real.lerchPhi (-Real.exp (a / b)) m (m / γBar * b + 1)

/-- Unfolding lemma for `avgPerLogisticClosed`. -/
theorem avgPerLogisticClosed_def (m γBar a b : ℝ) :
    avgPerLogisticClosed m γBar a b =
      (m / γBar * b) ^ m * Real.exp (a / b) *
        Real.lerchPhi (-Real.exp (a / b)) m (m / γBar * b + 1) := by
  rfl

/-- `avgPerLogisticClosed` is strictly positive for all `m > 0`, `γBar > 0`, `a : ℝ`, and
`b > 0`. -/
theorem avgPerLogisticClosed_pos {m γBar b : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) (hb : 0 < b)
    (a : ℝ) :
    0 < avgPerLogisticClosed m γBar a b := by
  rw [avgPerLogisticClosed_def]
  have hs : 0 < m / γBar := div_pos hm hγBar
  have hsb : 0 < m / γBar * b := mul_pos hs hb
  have hzeta : -Real.exp (a / b) < 1 := by linarith [Real.exp_pos (a / b)]
  have halpha : 0 < m / γBar * b + 1 := by linarith
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hsb m) (Real.exp_pos _))
    (Real.lerchPhi_pos hm halpha hzeta)

/-- `avgPerLogisticClosed` is bounded above by `1` for all `m > 0`, `γBar > 0`, `a : ℝ`, and
`b > 0`. -/
theorem avgPerLogisticClosed_le_one {m γBar b : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) (hb : 0 < b)
    (a : ℝ) :
    avgPerLogisticClosed m γBar a b ≤ 1 := by
  rw [avgPerLogisticClosed_def]
  have hs : 0 < m / γBar := div_pos hm hγBar
  have hsb : 0 < m / γBar * b := mul_pos hs hb
  have hzeta : -Real.exp (a / b) < 1 := by linarith [Real.exp_pos (a / b)]
  have halpha : 0 < m / γBar * b + 1 := by linarith
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  rw [Real.lerchPhi_eq_integral hm halpha hzeta]
  have hint_ker : IntegrableOn
      (fun x : ℝ ↦ x ^ (m - 1) * Real.exp (-((m / γBar * b + 1) * x)) /
        (1 - -Real.exp (a / b) * Real.exp (-x))) (Ioi (0 : ℝ)) :=
    Real.integrableOn_lerchPhiKernel hm halpha hzeta
  have hint_dom : IntegrableOn
      (fun x : ℝ ↦ x ^ (m - 1) * Real.exp (-(m / γBar * b * x))) (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hm hsb le_rfl
  have hle : ∫ x in Ioi (0 : ℝ),
        x ^ (m - 1) * Real.exp (-((m / γBar * b + 1) * x)) /
          (1 - -Real.exp (a / b) * Real.exp (-x)) ≤
      Real.exp (-(a / b)) *
        ∫ x in Ioi (0 : ℝ), x ^ (m - 1) * Real.exp (-(m / γBar * b * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_ker (hint_dom.const_mul _) measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hexp_pos : 0 < Real.exp (a / b) := Real.exp_pos _
    have hden_pos : 0 < 1 + Real.exp (a / b) * Real.exp (-x) := by positivity
    have hden_ge : Real.exp (a / b) * Real.exp (-x) ≤ 1 + Real.exp (a / b) * Real.exp (-x) :=
      le_add_of_nonneg_left zero_le_one
    have hexp_split : Real.exp (-((m / γBar * b + 1) * x)) =
        Real.exp (-(m / γBar * b * x)) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    rw [neg_mul, sub_neg_eq_add, hexp_split]
    calc
      x ^ (m - 1) * (Real.exp (-(m / γBar * b * x)) * Real.exp (-x)) /
          (1 + Real.exp (a / b) * Real.exp (-x))
        ≤ x ^ (m - 1) * (Real.exp (-(m / γBar * b * x)) * Real.exp (-x)) /
            (Real.exp (a / b) * Real.exp (-x)) := by
          gcongr
      _ = Real.exp (-(a / b)) * (x ^ (m - 1) * Real.exp (-(m / γBar * b * x))) := by
          have ha_inv : Real.exp (a / b) * Real.exp (-(a / b)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hxneg : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
          field_simp
          exact ha_inv.symm
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hm hsb, one_div, Real.inv_rpow hsb.le,
    ← Real.rpow_neg hsb.le] at hle
  calc
    (m / γBar * b) ^ m * Real.exp (a / b) *
        ((Real.Gamma m)⁻¹ * ∫ x in Ioi (0 : ℝ),
          x ^ (m - 1) * Real.exp (-((m / γBar * b + 1) * x)) /
            (1 - -Real.exp (a / b) * Real.exp (-x)))
      ≤ (m / γBar * b) ^ m * Real.exp (a / b) *
          ((Real.Gamma m)⁻¹ * (Real.exp (-(a / b)) *
            ((m / γBar * b) ^ (-m) * Real.Gamma m))) := by
        gcongr
    _ = ((m / γBar * b) ^ m * (m / γBar * b) ^ (-m)) *
          (Real.exp (a / b) * Real.exp (-(a / b))) * ((Real.Gamma m)⁻¹ * Real.Gamma m) := by
        ring
    _ = 1 * 1 * 1 := by
        rw [← Real.rpow_add hsb, add_neg_cancel, Real.rpow_zero,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, inv_mul_cancel₀ hGm.ne']
    _ = 1 := by ring

/-- Substituted integral form of the logistic Nakagami-`m` average PER via `x = γ / b`:
`avgPer (condPerLogistic a b) m γBar = ((s * b)^m * exp(a / b) / Γ(m)) * ∫ x > 0, ...`. -/
theorem avgPerLogistic_eq_scaled_integral {m γBar b : ℝ} (hm : 0 < m) (hγBar : 0 < γBar)
    (hb : 0 < b) (a : ℝ) :
    avgPer (condPerLogistic a b) m γBar =
      (m / γBar * b) ^ m * Real.exp (a / b) / Real.Gamma m *
        ∫ x in Ioi (0 : ℝ),
          x ^ (m - 1) * Real.exp (-((m / γBar * b + 1) * x)) /
            (1 - -Real.exp (a / b) * Real.exp (-x)) := by
  have hs : 0 < m / γBar := div_pos hm hγBar
  have hzeta : -Real.exp (a / b) < 1 := by linarith [Real.exp_pos (a / b)]
  have halpha : 0 < m / γBar * b + 1 := by positivity
  have hint_gamma : IntegrableOn
      (fun γ : ℝ ↦ condPerLogistic a b γ * nakagamiSnrPDF m γBar γ) (Ioi (0 : ℝ)) :=
    integrableOn_condPerLogistic_mul_nakagamiSnrPDF hm hγBar a b
  have hint_ker : IntegrableOn
      (fun x : ℝ ↦ x ^ (m - 1) * Real.exp (-((m / γBar * b + 1) * x)) /
        (1 - -Real.exp (a / b) * Real.exp (-x))) (Ioi (0 : ℝ)) :=
    Real.integrableOn_lerchPhiKernel hm halpha hzeta
  have hint_x : IntegrableOn
      (fun x : ℝ ↦ condPerLogistic a b (b * x) * nakagamiSnrPDF m γBar (b * x)) (Ioi (0 : ℝ)) := by
    have hconst := hint_ker.const_mul
      ((m / γBar) ^ m * b ^ (m - 1) * Real.exp (a / b) / Real.Gamma m)
    exact IntegrableOn.congr_fun hconst
      (fun x hx ↦ (scaled_logistic_integrand_eq hm hγBar hb (mem_Ioi.mp hx) a).symm)
      measurableSet_Ioi
  rw [avgPer_def, integral_Ioi_comp_mul_left hb hint_gamma hint_x]
  have hcongr : ∫ x in Ioi (0 : ℝ), condPerLogistic a b (b * x) * nakagamiSnrPDF m γBar (b * x) =
      ∫ x in Ioi (0 : ℝ),
        ((m / γBar) ^ m * b ^ (m - 1) * Real.exp (a / b) / Real.Gamma m) *
          (x ^ (m - 1) * Real.exp (-((m / γBar * b + 1) * x)) /
            (1 - -Real.exp (a / b) * Real.exp (-x))) :=
    setIntegral_congr_fun measurableSet_Ioi
      fun x hx ↦ scaled_logistic_integrand_eq hm hγBar hb (mem_Ioi.mp hx) a
  rw [hcongr, integral_const_mul, ← mul_assoc]
  congr 1
  have hbpow : b * b ^ (m - 1) = b ^ m := by
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb, add_sub_cancel]
  rw [Real.mul_rpow hs.le hb.le]
  calc
    b * ((m / γBar) ^ m * b ^ (m - 1) * Real.exp (a / b) / Real.Gamma m)
      = (m / γBar) ^ m * (b * b ^ (m - 1)) * Real.exp (a / b) / Real.Gamma m := by ring
    _ = (m / γBar) ^ m * b ^ m * Real.exp (a / b) / Real.Gamma m := by rw [hbpow]

/-- Closed-form Nakagami-`m` average PER identity: for `condPerLogistic a b` with arbitrary real
shape `m > 0` (including sub-Rayleigh `1/2 ≤ m < 1`), average SNR `γBar > 0`, waterfall center
`a : ℝ`, and scale `b > 0`, the fading average equals `avgPerLogisticClosed m γBar a b`. -/
theorem avgPerLogistic_eq_closed {m γBar b : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) (hb : 0 < b)
    (a : ℝ) :
    avgPer (condPerLogistic a b) m γBar = avgPerLogisticClosed m γBar a b := by
  have hs : 0 < m / γBar := div_pos hm hγBar
  have hzeta : -Real.exp (a / b) < 1 := by linarith [Real.exp_pos (a / b)]
  have halpha : 0 < m / γBar * b + 1 := by positivity
  rw [avgPerLogistic_eq_scaled_integral hm hγBar hb a, avgPerLogisticClosed_def,
    Real.lerchPhi_eq_integral hm halpha hzeta]
  ring

/-- `avgPerLogisticClosed` is strictly less than `1` for all `m > 0`, `γBar > 0`, `a : ℝ`, and
`b > 0`. -/
theorem avgPerLogisticClosed_lt_one {m γBar b : ℝ} (hm : 0 < m) (hγBar : 0 < γBar) (hb : 0 < b)
    (a : ℝ) :
    avgPerLogisticClosed m γBar a b < 1 := by
  rw [← avgPerLogistic_eq_closed hm hγBar hb a, avgPer_def,
    ← integral_Ioi_nakagamiSnrPDF hm hγBar, ← sub_pos]
  have hint_pdf : IntegrableOn (nakagamiSnrPDF m γBar) (Ioi (0 : ℝ)) :=
    (integrable_nakagamiSnrPDF hm hγBar).integrableOn
  have hint_log : IntegrableOn
      (fun γ : ℝ ↦ condPerLogistic a b γ * nakagamiSnrPDF m γBar γ) (Ioi (0 : ℝ)) :=
    integrableOn_condPerLogistic_mul_nakagamiSnrPDF hm hγBar a b
  rw [← integral_sub hint_pdf hint_log, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsup :
        Function.support
            (fun γ : ℝ ↦
              nakagamiSnrPDF m γBar γ - condPerLogistic a b γ * nakagamiSnrPDF m γBar γ) ∩
          Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext γ
      simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioi, and_iff_right_iff_imp]
      intro hγ
      have hpdf_pos : 0 < nakagamiSnrPDF m γBar γ := nakagamiSnrPDF_pos_of_pos hm hγBar hγ
      have h1 : 0 < (1 - condPerLogistic a b γ) * nakagamiSnrPDF m γBar γ :=
        mul_pos (sub_pos.mpr (condPerLogistic_lt_one a b γ)) hpdf_pos
      have heq : nakagamiSnrPDF m γBar γ - condPerLogistic a b γ * nakagamiSnrPDF m γBar γ =
          (1 - condPerLogistic a b γ) * nakagamiSnrPDF m γBar γ := by ring
      rw [heq]
      exact h1.ne'
    rw [hsup, Real.volume_Ioi, ← ENNReal.ofReal_zero]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ _
    have hpdf : 0 ≤ nakagamiSnrPDF m γBar γ := nakagamiSnrPDF_nonneg hm hγBar γ
    exact sub_nonneg.mpr (mul_le_of_le_one_left hpdf (condPerLogistic_lt_one a b γ).le)
  · exact hint_pdf.sub hint_log

/-- For positive threshold `a > 0` and scale `b > 0` (so `|-exp(a / b)| = exp(a / b) > 1`), the
defining Dirichlet-type power series of the Lerch transcendent at `ζ = -exp(a / b)`, `ν = m`, and
`α = (m / γBar) * b + 1` is not summable, necessitating analytic continuation via the Laplace
integral representation. -/
theorem not_summable_lerchPhi_series_of_pos {m γBar b a : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (hb : 0 < b) (ha : 0 < a) :
    ¬ Summable (fun n : ℕ ↦ (-Real.exp (a / b)) ^ n / ((n : ℝ) + (m / γBar * b + 1)) ^ m) := by
  intro hsum
  set α : ℝ := m / γBar * b + 1
  set c : ℝ := a / b
  have hc : 0 < c := div_pos ha hb
  have hα : 0 < α := by
    have hs : 0 < m / γBar := div_pos hm hγBar
    positivity
  have h1 : Tendsto (fun n : ℕ ↦ ‖(-Real.exp c) ^ n / ((n : ℝ) + α) ^ m‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsum.tendsto_atTop_zero
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + α) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + α) ^ m * Real.exp (-c * ((n : ℝ) + α)))
      atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m c hc).comp hshift
  have hprod : Tendsto
      (fun n : ℕ ↦
        ‖(-Real.exp c) ^ n / ((n : ℝ) + α) ^ m‖ *
          (((n : ℝ) + α) ^ m * Real.exp (-c * ((n : ℝ) + α))))
      atTop (𝓝 (0 * 0)) :=
    h1.mul h2
  have hconst_eq :
      (fun n : ℕ ↦
        ‖(-Real.exp c) ^ n / ((n : ℝ) + α) ^ m‖ *
          (((n : ℝ) + α) ^ m * Real.exp (-c * ((n : ℝ) + α)))) =
      fun _ : ℕ ↦ Real.exp (-(c * α)) := by
    ext n
    have hnα : 0 < (n : ℝ) + α := by positivity
    have hrpow_pos : 0 < ((n : ℝ) + α) ^ m := Real.rpow_pos_of_pos hnα m
    rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg (Real.exp_pos c).le,
      Real.norm_of_nonneg hrpow_pos.le, ← Real.exp_nat_mul]
    calc
      Real.exp ((n : ℝ) * c) / ((n : ℝ) + α) ^ m *
          (((n : ℝ) + α) ^ m * Real.exp (-c * ((n : ℝ) + α)))
        = Real.exp ((n : ℝ) * c) * Real.exp (-c * ((n : ℝ) + α)) := by
            field_simp [hrpow_pos.ne']
      _ = Real.exp ((n : ℝ) * c + -c * ((n : ℝ) + α)) := (Real.exp_add _ _).symm
      _ = Real.exp (-(c * α)) := by
            congr 1
            ring
  rw [hconst_eq, zero_mul] at hprod
  exact (Real.exp_pos (-(c * α))).ne' (tendsto_nhds_unique hprod tendsto_const_nhds).symm

/-- Generalized Gauss--Laguerre quadrature form: substituting `u = (s * b + 1) * x` expresses
`avgPerLogisticClosed m γBar a b` as a weighted generalized Gauss--Laguerre integral with weight
`u ^ (m - 1) * exp (-u)` on `(0, ∞)`. -/
theorem avgPerLogisticClosed_eq_gaussLaguerre {m γBar b : ℝ} (hm : 0 < m) (hγBar : 0 < γBar)
    (hb : 0 < b) (a : ℝ) :
    avgPerLogisticClosed m γBar a b =
      ((m / γBar * b) / (m / γBar * b + 1)) ^ m * Real.exp (a / b) / Real.Gamma m *
        ∫ u in Ioi (0 : ℝ),
          u ^ (m - 1) * Real.exp (-u) /
            (1 + Real.exp (a / b) * Real.exp (-(u / (m / γBar * b + 1)))) := by
  have hs : 0 < m / γBar := div_pos hm hγBar
  have hsb : 0 < m / γBar * b := mul_pos hs hb
  have halpha : 0 < m / γBar * b + 1 := by positivity
  have hzeta : -Real.exp (a / b) < 1 := by linarith [Real.exp_pos (a / b)]
  set α : ℝ := m / γBar * b + 1
  have hint_ker : IntegrableOn
      (fun x : ℝ ↦ x ^ (m - 1) * Real.exp (-(α * x)) /
        (1 - -Real.exp (a / b) * Real.exp (-x))) (Ioi (0 : ℝ)) :=
    Real.integrableOn_lerchPhiKernel hm halpha hzeta
  have hint_gl : IntegrableOn
      (fun u : ℝ ↦ u ^ (m - 1) * Real.exp (-u) /
        (1 + Real.exp (a / b) * Real.exp (-(u / α)))) (Ioi (0 : ℝ)) := by
    have hdom := integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hm one_pos le_rfl
    have hmeas_gl : Measurable fun u : ℝ ↦
        u ^ (m - 1) * Real.exp (-u) / (1 + Real.exp (a / b) * Real.exp (-(u / α))) := by
      fun_prop
    refine hdom.mono' hmeas_gl.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hden_ge : 1 ≤ 1 + Real.exp (a / b) * Real.exp (-(u / α)) :=
      le_add_of_nonneg_right (by positivity)
    have hnum_nonneg : 0 ≤ u ^ (m - 1) * Real.exp (-u) := by positivity
    rw [Real.norm_of_nonneg (div_nonneg hnum_nonneg (by linarith)), one_mul]
    exact div_le_self hnum_nonneg hden_ge
  have hint_gl_scaled : IntegrableOn
      (fun x : ℝ ↦ (α * x) ^ (m - 1) * Real.exp (-(α * x)) /
        (1 + Real.exp (a / b) * Real.exp (-((α * x) / α)))) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun (hint_ker.const_mul (α ^ (m - 1)))
      (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [Real.mul_rpow halpha.le hx0.le, neg_mul, sub_neg_eq_add,
      mul_div_cancel_left₀ x halpha.ne']
    ring
  rw [avgPerLogisticClosed_def, Real.lerchPhi_eq_integral hm halpha hzeta,
    integral_Ioi_comp_mul_left halpha hint_gl hint_gl_scaled]
  have hcongr : ∫ x in Ioi (0 : ℝ),
        (α * x) ^ (m - 1) * Real.exp (-(α * x)) /
          (1 + Real.exp (a / b) * Real.exp (-((α * x) / α))) =
      α ^ (m - 1) * ∫ x in Ioi (0 : ℝ),
        x ^ (m - 1) * Real.exp (-(α * x)) /
          (1 - -Real.exp (a / b) * Real.exp (-x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [Real.mul_rpow halpha.le hx0.le, neg_mul, sub_neg_eq_add,
      mul_div_cancel_left₀ x halpha.ne']
    ring
  rw [hcongr]
  have hapow : α * α ^ (m - 1) = α ^ m := by
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one α]
    rw [← Real.rpow_add halpha, add_sub_cancel]
  rw [Real.div_rpow hsb.le halpha.le]
  calc
    (m / γBar * b) ^ m * Real.exp (a / b) *
        ((Real.Gamma m)⁻¹ * ∫ x in Ioi (0 : ℝ),
          x ^ (m - 1) * Real.exp (-(α * x)) / (1 - -Real.exp (a / b) * Real.exp (-x)))
      = (m / γBar * b) ^ m / (α * α ^ (m - 1)) * Real.exp (a / b) / Real.Gamma m *
          (α * (α ^ (m - 1) * ∫ x in Ioi (0 : ℝ),
            x ^ (m - 1) * Real.exp (-(α * x)) / (1 - -Real.exp (a / b) * Real.exp (-x)))) := by
        have ha_ne : α ≠ 0 := halpha.ne'
        have ham1_ne : α ^ (m - 1) ≠ 0 := (Real.rpow_pos_of_pos halpha _).ne'
        field_simp
    _ = (m / γBar * b) ^ m / α ^ m * Real.exp (a / b) / Real.Gamma m *
          (α * (α ^ (m - 1) * ∫ x in Ioi (0 : ℝ),
            x ^ (m - 1) * Real.exp (-(α * x)) / (1 - -Real.exp (a / b) * Real.exp (-x)))) := by
        rw [hapow]

/-! ### Outage limit as `b → 0⁺` and high- and low-SNR asymptotic limits -/

private lemma measurable_nakagamiSnrPDF (m γBar : ℝ) :
    Measurable (nakagamiSnrPDF m γBar) := by
  rw [show nakagamiSnrPDF m γBar = ProbabilityTheory.gammaPDFReal m (m / γBar) from
    funext (nakagamiSnrPDF_def m γBar)]
  exact ProbabilityTheory.measurable_gammaPDFReal m (m / γBar)

/-- For positive shape `m > 0`, average SNR `γBar > 0`, and rate threshold `γStar : ℝ`, as the
logistic scale parameter `b → 0⁺`, `avgPerLogisticClosed m γBar γStar b` converges to the classical
Nakagami-`m` outage probability `TauCeti.regularizedGamma m (m * γStar / γBar)`. -/
theorem tendsto_avgPerLogisticClosed_nhdsGT_zero {m γBar : ℝ}
    (hm : 0 < m) (hγBar : 0 < γBar) (γStar : ℝ) :
    Tendsto (fun b : ℝ ↦ avgPerLogisticClosed m γBar γStar b) (𝓝[>] (0 : ℝ))
      (𝓝 (TauCeti.regularizedGamma m (m * γStar / γBar))) := by
  have hs : 0 < m / γBar := div_pos hm hγBar
  let F : ℝ → ℝ → ℝ := fun b γ ↦ condPerLogistic γStar b γ * nakagamiSnrPDF m γBar γ
  let f : ℝ → ℝ := fun γ ↦ if γ < γStar then nakagamiSnrPDF m γBar γ else 0
  have hF_meas : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F b) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Filter.Eventually.of_forall fun b ↦ ?_
    rw [show F b = condPerLogistic γStar b * nakagamiSnrPDF m γBar from rfl]
    exact ((continuous_condPerLogistic γStar b).measurable.mul
      (measurable_nakagamiSnrPDF m γBar)).aestronglyMeasurable
  have h_bound : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      ∀ᵐ γ ∂volume.restrict (Ioi (0 : ℝ)), ‖F b γ‖ ≤ nakagamiSnrPDF m γBar γ := by
    refine Filter.Eventually.of_forall fun b ↦ ae_of_all _ fun γ ↦ ?_
    have hpdf := nakagamiSnrPDF_nonneg hm hγBar γ
    rw [Real.norm_of_nonneg (mul_nonneg (condPerLogistic_pos γStar b γ).le hpdf)]
    exact mul_le_of_le_one_left hpdf (condPerLogistic_lt_one γStar b γ).le
  have hbound_int : Integrable (nakagamiSnrPDF m γBar) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_nakagamiSnrPDF hm hγBar).integrableOn
  have h_lim : ∀ᵐ γ ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun b : ℝ ↦ F b γ) (𝓝[>] (0 : ℝ)) (𝓝 (f γ)) := by
    have hne : ∀ᵐ γ ∂volume.restrict (Ioi (0 : ℝ)), γ ≠ γStar := by
      rw [ae_iff]
      exact measure_mono_null (fun x hx ↦ not_not.mp hx) (measure_singleton γStar)
    filter_upwards [hne] with γ hne_γ
    rcases lt_or_gt_of_ne hne_γ with hlt | hgt
    · have hif : f γ = nakagamiSnrPDF m γBar γ := ite_eq_left hlt
      rw [hif]
      have harg : Tendsto (fun b : ℝ ↦ (γ - γStar) / b) (𝓝[>] (0 : ℝ)) atBot := by
        have h1 : Tendsto (fun b : ℝ ↦ b⁻¹ * (γ - γStar)) (𝓝[>] (0 : ℝ)) atBot :=
          Tendsto.atTop_mul_const_of_neg (by linarith : γ - γStar < 0) tendsto_inv_nhdsGT_zero
        simpa [div_eq_mul_inv, mul_comm] using h1
      have hlog : Tendsto (fun b : ℝ ↦ condPerLogistic γStar b γ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hsum : Tendsto (fun b : ℝ ↦ 1 + Real.exp ((γ - γStar) / b)) (𝓝[>] (0 : ℝ))
            (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp harg)
        simpa [condPerLogistic_def] using hsum.inv₀ (by norm_num)
      simpa [F] using hlog.mul_const (nakagamiSnrPDF m γBar γ)
    · have hif : f γ = 0 := ite_eq_right (not_lt.mpr hgt.le)
      rw [hif]
      have harg : Tendsto (fun b : ℝ ↦ (γ - γStar) / b) (𝓝[>] (0 : ℝ)) atTop := by
        have h1 : Tendsto (fun b : ℝ ↦ b⁻¹ * (γ - γStar)) (𝓝[>] (0 : ℝ)) atTop :=
          Tendsto.atTop_mul_const (by linarith : 0 < γ - γStar) tendsto_inv_nhdsGT_zero
        simpa [div_eq_mul_inv, mul_comm] using h1
      have hlog : Tendsto (fun b : ℝ ↦ condPerLogistic γStar b γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hsum : Tendsto (fun b : ℝ ↦ 1 + Real.exp ((γ - γStar) / b)) (𝓝[>] (0 : ℝ)) atTop :=
          tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp harg)
        simpa [condPerLogistic_def, Function.comp_def] using tendsto_inv_atTop_zero.comp hsum
      simpa [F] using hlog.mul_const (nakagamiSnrPDF m γBar γ)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (nakagamiSnrPDF m γBar) hF_meas h_bound hbound_int h_lim
  have hlim_eq : ∫ γ in Ioi (0 : ℝ), f γ =
      TauCeti.regularizedGamma m (m * γStar / γBar) := by
    have hp : IsProbabilityMeasure (gammaMeasure m (m / γBar)) :=
      isProbabilityMeasure_gammaMeasure hm hs
    have hf_split : ∫ γ in Ioi (0 : ℝ), f γ =
        avgPer (fun γ : ℝ ↦ if γ < γStar then 1 else 0) m γBar := by
      rw [avgPer_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
      dsimp only [f]
      split_ifs <;> ring
    rw [hf_split, avgPer_eq_integral_gammaMeasure hm hγBar]
    have hae : (fun γ : ℝ ↦ if γ < γStar then (1 : ℝ) else 0) =ᵐ[gammaMeasure m (m / γBar)]
        (Iic γStar).indicator (fun _ ↦ (1 : ℝ)) := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun γ hγ ↦ ?_) (measure_singleton γStar)
      simp only [Set.mem_ofPred_eq, mem_singleton_iff] at hγ ⊢
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hγ (by rw [ite_eq_left hlt, indicator_of_mem hlt.le])
      · exact hγ (by rw [ite_eq_right (not_lt.mpr hgt.le), indicator_of_notMem (not_le.mpr hgt)])
    rw [integral_congr_ae hae, integral_indicator measurableSet_Iic, integral_const,
      smul_eq_mul, mul_one, Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
      TauCeti.Probability.measureReal_Iic_gammaMeasure hm hs γStar, div_mul_eq_mul_div]
  have hcongr : (fun b : ℝ ↦ ∫ γ in Ioi (0 : ℝ), F b γ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun b : ℝ ↦ avgPerLogisticClosed m γBar γStar b := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    dsimp only [F]
    rw [← avgPer_def]
    exact avgPerLogistic_eq_closed hm hγBar (mem_Ioi.mp hb) γStar
  exact (hdom.congr' hcongr).trans (by rw [hlim_eq])

/-- High-SNR asymptotic limit: for fixed shape `m > 0`, center `a : ℝ`, and scale `b > 0`,
`avgPerLogisticClosed m γBar a b → 0` as the average SNR `γBar → +∞`. -/
theorem tendsto_avgPerLogisticClosed_atTop_snr {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (a : ℝ) :
    Tendsto (fun γBar : ℝ ↦ avgPerLogisticClosed m γBar a b) atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun γBar u ↦ condPerLogistic a b (γBar * u) * nakagamiSnrPDF m 1 u
  have hF_meas : ∀ᶠ γBar in atTop,
      AEStronglyMeasurable (F γBar) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Filter.Eventually.of_forall fun γBar ↦ ?_
    have hcont : Continuous fun u : ℝ ↦ condPerLogistic a b (γBar * u) :=
      (continuous_condPerLogistic a b).comp (continuous_const.mul continuous_id)
    rw [show F γBar = (fun u ↦ condPerLogistic a b (γBar * u)) * nakagamiSnrPDF m 1 from rfl]
    exact (hcont.measurable.mul (measurable_nakagamiSnrPDF m 1)).aestronglyMeasurable
  have h_bound : ∀ᶠ γBar in atTop,
      ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F γBar u‖ ≤ nakagamiSnrPDF m 1 u := by
    refine Filter.Eventually.of_forall fun γBar ↦ ae_of_all _ fun u ↦ ?_
    have hpdf := nakagamiSnrPDF_nonneg hm one_pos u
    rw [Real.norm_of_nonneg (mul_nonneg (condPerLogistic_pos a b (γBar * u)).le hpdf)]
    exact mul_le_of_le_one_left hpdf (condPerLogistic_lt_one a b (γBar * u)).le
  have hbound_int : Integrable (nakagamiSnrPDF m 1) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_nakagamiSnrPDF hm one_pos).integrableOn
  have h_lim : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun γBar : ℝ ↦ F γBar u) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hlog : Tendsto (fun γBar : ℝ ↦ condPerLogistic a b (γBar * u)) atTop (𝓝 0) :=
      (tendsto_condPerLogistic_atTop hb a).comp (tendsto_id.atTop_mul_const hu0)
    simpa [F] using hlog.mul_const (nakagamiSnrPDF m 1 u)
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (nakagamiSnrPDF m 1) hF_meas h_bound hbound_int h_lim
  have hcongr : (fun γBar : ℝ ↦ ∫ u in Ioi (0 : ℝ), F γBar u) =ᶠ[atTop]
      fun γBar : ℝ ↦ avgPerLogisticClosed m γBar a b := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγBar
    dsimp only [F]
    rw [← avgPer_def,
      ← avgPer_eq_avgPer_unit_snr hm hγBar (continuous_condPerLogistic a b).measurable,
      avgPerLogistic_eq_closed hm hγBar hb a]
  exact (hdom.congr' hcongr).trans (by simp)

/-- Low-SNR asymptotic limit: for fixed shape `m > 0`, center `a : ℝ`, and scale `b > 0`,
`avgPerLogisticClosed m γBar a b → condPerLogistic a b 0` as the average SNR `γBar → 0⁺`. -/
theorem tendsto_avgPerLogisticClosed_nhdsGT_zero_snr {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (a : ℝ) :
    Tendsto (fun γBar : ℝ ↦ avgPerLogisticClosed m γBar a b) (𝓝[>] (0 : ℝ))
      (𝓝 (condPerLogistic a b 0)) := by
  let F : ℝ → ℝ → ℝ := fun γBar u ↦ condPerLogistic a b (γBar * u) * nakagamiSnrPDF m 1 u
  have hF_meas : ∀ᶠ γBar in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F γBar) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Filter.Eventually.of_forall fun γBar ↦ ?_
    have hcont : Continuous fun u : ℝ ↦ condPerLogistic a b (γBar * u) :=
      (continuous_condPerLogistic a b).comp (continuous_const.mul continuous_id)
    rw [show F γBar = (fun u ↦ condPerLogistic a b (γBar * u)) * nakagamiSnrPDF m 1 from rfl]
    exact (hcont.measurable.mul (measurable_nakagamiSnrPDF m 1)).aestronglyMeasurable
  have h_bound : ∀ᶠ γBar in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F γBar u‖ ≤ nakagamiSnrPDF m 1 u := by
    refine Filter.Eventually.of_forall fun γBar ↦ ae_of_all _ fun u ↦ ?_
    have hpdf := nakagamiSnrPDF_nonneg hm one_pos u
    rw [Real.norm_of_nonneg (mul_nonneg (condPerLogistic_pos a b (γBar * u)).le hpdf)]
    exact mul_le_of_le_one_left hpdf (condPerLogistic_lt_one a b (γBar * u)).le
  have hbound_int : Integrable (nakagamiSnrPDF m 1) (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_nakagamiSnrPDF hm one_pos).integrableOn
  have h_lim : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun γBar : ℝ ↦ F γBar u) (𝓝[>] (0 : ℝ))
        (𝓝 (condPerLogistic a b 0 * nakagamiSnrPDF m 1 u)) := by
    refine ae_of_all _ fun u ↦ ?_
    have hcont : Continuous fun γBar : ℝ ↦
        condPerLogistic a b (γBar * u) * nakagamiSnrPDF m 1 u :=
      ((continuous_condPerLogistic a b).comp (continuous_id.mul continuous_const)).mul
        continuous_const
    have ht := (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    simpa [F] using ht
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (nakagamiSnrPDF m 1) hF_meas h_bound hbound_int h_lim
  have hlim_eq : ∫ u in Ioi (0 : ℝ), condPerLogistic a b 0 * nakagamiSnrPDF m 1 u =
      condPerLogistic a b 0 := by
    rw [integral_const_mul, integral_Ioi_nakagamiSnrPDF hm one_pos, mul_one]
  have hcongr : (fun γBar : ℝ ↦ ∫ u in Ioi (0 : ℝ), F γBar u) =ᶠ[𝓝[>] (0 : ℝ)]
      fun γBar : ℝ ↦ avgPerLogisticClosed m γBar a b := by
    filter_upwards [self_mem_nhdsWithin] with γBar hγBar
    have hγBar0 : 0 < γBar := mem_Ioi.mp hγBar
    dsimp only [F]
    rw [← avgPer_def,
      ← avgPer_eq_avgPer_unit_snr hm hγBar0 (continuous_condPerLogistic a b).measurable,
      avgPerLogistic_eq_closed hm hγBar0 hb a]
  exact (hdom.congr' hcongr).trans (by rw [hlim_eq])

end Papers.arxiv_2608_21564
