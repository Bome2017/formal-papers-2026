module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06290.LinearReduction

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logarithmic Asymptotics (`lem:scalar`, `lem:vanishing`, `prop:linear`)

Section 4 of `arXiv:2609.06290v1`: logarithmic shift $c_R = \log(q\sqrt{R})$ and
$\Lambda_R = c_R - 1/2$, scalar Gaussian estimates against $\psi_R$ (`lem:scalar`,
`eq:cold-average`, `eq:scalar-bound`), vanishing of all higher-temperature and iterated-gain
integrals (`lem:vanishing`, `eq:vanishing`), and the linear-term asymptotics (`prop:linear`,
`eq:linear-main`).

## Main declarations

- `mixShift`, `mixLambda`: logarithmic parameter $c_R = \log(q\sqrt{R})$ and
  $\Lambda_R = c_R - 1/2$.
- `tendsto_integral_gaussianOne_mul_psiMix_sub`, `integral_gaussian_mul_psiMix_nonneg`,
  `integral_gaussian_mul_psiMix_bound`: Lemma 4.1 (`lem:scalar`).
- `tendsto_integral_gaussianR_mul_psiMix`, `tendsto_integral_avgGaussian_mul_psiMix`,
  `tendsto_integral_secondGain1_mul_psiMix`, `tendsto_integral_secondGainR_mul_psiMix`:
  Lemma 4.2 (`lem:vanishing`).
- `tendsto_integral_collisionProfile_mul_psiMix_sub`,
  `tendsto_integral_piMix_mul_psiMix_sub`,
  `tendsto_integral_collisionProfile_mul_kacLOp_sub`: Proposition 4.3 (`prop:linear`).

## Source correspondence

- `main0905.tex` (`arXiv:2609.06290v1`): Section 4
  (`lem:scalar`, `lem:vanishing`, `prop:linear`, lines 432–548).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06290

open Asymptotics Filter InformationTheory MeasureTheory Real Set
open scoped ContDiff NNReal Topology

private abbrev μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))

private theorem finite_μθ : IsFiniteMeasure μθ := ⟨by
  rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top⟩

private theorem gaussianPDF_le_mul_of_le {a b T : ℝ} (ha : 0 < a) (haT : a ≤ T) (hTb : T ≤ b)
    (v : ℝ) : isotropicGaussianPDF T v ≤ Real.sqrt (b / a) * isotropicGaussianPDF b v := by
  have hT : 0 < T := ha.trans_le haT
  have hb : 0 < b := hT.trans_le hTb
  rw [isotropicGaussianPDF_real_apply hT, isotropicGaussianPDF_real_apply hb]
  have hEq : Real.sqrt (b / a) * (Real.sqrt (2 * π * b))⁻¹ = (Real.sqrt (2 * π * a))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ b / a),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * π * b), Real.sq_sqrt (by positivity : 0 ≤ 2 * π * a)]
    field_simp [Real.pi_ne_zero, ha.ne', hb.ne']
  have hpre : (Real.sqrt (2 * π * T))⁻¹ ≤ Real.sqrt (b / a) * (Real.sqrt (2 * π * b))⁻¹ := by
    rw [hEq]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  have hexp : Real.exp (-v ^ 2 / (2 * T)) ≤ Real.exp (-v ^ 2 / (2 * b)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
  exact (mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

/-! ### 1. Logarithmic shift `mixShift` and `mixLambda` -/

/-- Logarithmic shift parameter $c_R = \log(q\sqrt{R})$ (Section 4, line 436). -/
def mixShift (p R : ℝ) : ℝ := Real.log (mixRatio p * Real.sqrt R)

theorem mixShift_def : mixShift = fun p R : ℝ ↦ Real.log (mixRatio p * Real.sqrt R) := by
  ext p R; rw [mixShift]

theorem mixShift_apply (p R : ℝ) : mixShift p R = Real.log (mixRatio p * Real.sqrt R) := by
  rw [mixShift]

/-- Shifted logarithmic parameter $\Lambda_R = c_R - 1/2$ (Section 4, line 437). -/
def mixLambda (p R : ℝ) : ℝ := mixShift p R - 1 / 2

theorem mixLambda_def : mixLambda = fun p R : ℝ ↦ mixShift p R - 1 / 2 := by
  ext p R; rw [mixLambda]

theorem mixLambda_apply (p R : ℝ) : mixLambda p R = mixShift p R - 1 / 2 := by
  rw [mixLambda]

/-- Decomposition $\Lambda_R = \frac{1}{2}\log R + \log q - \frac{1}{2}$ for $0 < p < 1$,
$R > 0$. -/
theorem mixLambda_eq_half_log_add {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) :
    mixLambda p R = (1 / 2 : ℝ) * Real.log R + (Real.log (mixRatio p) - 1 / 2) := by
  rw [mixLambda_apply, mixShift_apply,
    Real.log_mul (mixRatio_pos hp0 hp1).ne' (Real.sqrt_pos.mpr hR).ne',
    Real.log_sqrt hR.le]
  ring

/-- Uniform bound $|\Lambda_R - \frac{1}{2}\log R| \le |\log q| + 1/2$. -/
theorem abs_mixLambda_sub_half_log_le {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) :
    |mixLambda p R - (1 / 2 : ℝ) * Real.log R| ≤ |Real.log (mixRatio p)| + 1 / 2 := by
  rw [mixLambda_eq_half_log_add hp0 hp1 hR, add_sub_cancel_left]
  exact (abs_sub _ _).trans (by norm_num)

/-- Tendsto $c_R \to +\infty$ as $R \to +\infty$ for fixed $0 < p < 1$. -/
theorem tendsto_mixShift_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (mixShift p) atTop atTop := by
  have hq : 0 < mixRatio p := mixRatio_pos hp0 hp1
  have hmul : Tendsto (fun R : ℝ ↦ mixRatio p * Real.sqrt R) atTop atTop :=
    Tendsto.const_mul_atTop hq Real.tendsto_sqrt_atTop
  rw [mixShift_def]
  exact Real.tendsto_log_atTop.comp hmul

/-- Eventually $1 \le c_R$ as $R \to +\infty$ for fixed $0 < p < 1$. -/
theorem eventually_one_le_mixShift {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ mixShift p R :=
  (tendsto_mixShift_atTop hp0 hp1).eventually_ge_atTop 1

/-- Upper bound $c_R \le C_p \log R$ for all $R \ge 2$. -/
theorem mixShift_le_mul_log {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → mixShift p R ≤ C * Real.log R := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / 2 + |Real.log (mixRatio p)| / Real.log 2, by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log two_pos hR
  rw [mixShift_apply, Real.log_mul (mixRatio_pos hp0 hp1).ne' (Real.sqrt_pos.mpr hR0).ne',
    Real.log_sqrt hR0.le]
  have hq : Real.log (mixRatio p) ≤ |Real.log (mixRatio p)| := le_abs_self _
  have hdiv : |Real.log (mixRatio p)| ≤ (|Real.log (mixRatio p)| / Real.log 2) * Real.log R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogR (abs_nonneg _)
  linarith

/-! ### 2. Lemma 4.1 (`lem:scalar`): Gaussian averages against `psiMix` -/

private theorem log_one_add_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)

private theorem log_one_add_exp_le (x : ℝ) : Real.log (1 + Real.exp x) ≤ Real.log 2 + max x 0 := by
  have h1 : 1 ≤ Real.exp (max x 0) := Real.one_le_exp (le_max_right x 0)
  have h2 : Real.exp x ≤ Real.exp (max x 0) := Real.exp_le_exp.mpr (le_max_left x 0)
  have hpos : 0 < 1 + Real.exp x := by positivity
  calc Real.log (1 + Real.exp x)
      ≤ Real.log (2 * Real.exp (max x 0)) := Real.log_le_log hpos (by linarith)
    _ = Real.log 2 + max x 0 := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]

private theorem exp_neg_sq_div_eight_integrable :
    Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2 / 8)) volume := by
  simpa only [show (fun v : ℝ ↦ Real.exp (-v ^ 2 / 8)) =
      fun v : ℝ ↦ Real.exp (-(1 / 8 : ℝ) * v ^ 2) from funext fun v ↦ by congr 1; ring] using
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)

private theorem psiMix_eq_shift_add {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) (v : ℝ) :
    psiMix p R v = mixShift p R - mixAlpha R * v ^ 2 +
      Real.log (1 + Real.exp (mixAlpha R * v ^ 2 - mixShift p R)) := by
  have hq : 0 < mixRatio p * Real.sqrt R :=
    mul_pos (mixRatio_pos hp0 hp1) (Real.sqrt_pos.mpr hR)
  have hpos : 0 < Real.exp (mixShift p R - mixAlpha R * v ^ 2) := Real.exp_pos _
  have hrew : mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) =
      Real.exp (mixShift p R - mixAlpha R * v ^ 2) := by
    rw [mixShift_apply, sub_eq_add_neg, Real.exp_add, Real.exp_log hq, neg_mul]
  have hexp_prod : Real.exp (mixShift p R - mixAlpha R * v ^ 2) *
      (1 + Real.exp (mixAlpha R * v ^ 2 - mixShift p R)) =
      1 + Real.exp (mixShift p R - mixAlpha R * v ^ 2) := by
    rw [mul_add, mul_one, ← Real.exp_add,
      show mixShift p R - mixAlpha R * v ^ 2 + (mixAlpha R * v ^ 2 - mixShift p R) = 0 by ring,
      Real.exp_zero, add_comm]
  rw [psiMix_apply, hrew, ← hexp_prod, Real.log_mul hpos.ne' (by positivity), Real.log_exp]

private theorem integrable_gaussianOne_mul_sq_const (c : ℝ) :
    Integrable (fun v : ℝ ↦ isotropicGaussianPDF 1 v * (c * v ^ 2)) volume := by
  refine ((integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) 1).const_mul c).congr
    (ae_of_all _ fun v ↦ ?_)
  change c * (‖v‖ ^ 2 * isotropicGaussianPDF 1 v) = isotropicGaussianPDF 1 v * (c * v ^ 2)
  rw [Real.norm_eq_abs, sq_abs]
  ring

private theorem integral_gaussianOne_mul_shift_sub_alpha (p R : ℝ) :
    ∫ v : ℝ, isotropicGaussianPDF 1 v * (mixShift p R - mixAlpha R * v ^ 2) =
      mixShift p R - mixAlpha R := by
  have hM1 : Integrable (fun v : ℝ ↦ isotropicGaussianPDF 1 v * mixShift p R) volume :=
    (integrable_isotropicGaussianPDF 1).mul_const _
  have hM2 : Integrable (fun v : ℝ ↦ isotropicGaussianPDF 1 v * (mixAlpha R * v ^ 2)) volume :=
    integrable_gaussianOne_mul_sq_const (mixAlpha R)
  have h1 : ∫ v : ℝ, isotropicGaussianPDF 1 v * mixShift p R = mixShift p R := by
    rw [integral_mul_const, integral_isotropicGaussianPDF (E := ℝ) one_pos, one_mul]
  have h2 : ∫ v : ℝ, isotropicGaussianPDF 1 v * (mixAlpha R * v ^ 2) = mixAlpha R := by
    have hm : ∫ v : ℝ, ‖v‖ ^ 2 * isotropicGaussianPDF 1 v = 1 := by
      simpa [densitySecondMoment_def] using
        densitySecondMoment_isotropicGaussianPDF (E := ℝ) one_pos
    calc ∫ v : ℝ, isotropicGaussianPDF 1 v * (mixAlpha R * v ^ 2)
        = mixAlpha R * ∫ v : ℝ, ‖v‖ ^ 2 * isotropicGaussianPDF 1 v := by
          rw [← integral_const_mul]
          congr 1; ext v; rw [Real.norm_eq_abs, sq_abs]; ring
      _ = mixAlpha R := by rw [hm, mul_one]
  simp_rw [mul_sub]
  rw [integral_sub hM1 hM2, h1, h2]

/-- **Lemma 4.1 (`lem:scalar`, `\eqref{eq:cold-average}`)**:
for fixed $0 < p < 1$,
$\int_{\mathbb{R}} M_1(v) \psi_R(v)\,dv - \Lambda_R \to 0$ as $R \to \infty$. -/
theorem tendsto_integral_gaussianOne_mul_psiMix_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ (∫ v : ℝ, isotropicGaussianPDF 1 v * psiMix p R v) - mixLambda p R)
      atTop (𝓝 0) := by
  let χ : ℝ → ℝ → ℝ := fun R v ↦ Real.log (1 + Real.exp (mixAlpha R * v ^ 2 - mixShift p R))
  have hχ_lim : ∀ v : ℝ, Tendsto (fun R : ℝ ↦ isotropicGaussianPDF 1 v * χ R v) atTop (𝓝 0) := by
    intro v
    have hexp_lim : Tendsto (fun R : ℝ ↦ Real.exp (mixAlpha R * v ^ 2 - mixShift p R))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun R : ℝ ↦ mixAlpha R * v ^ 2 - mixShift p R) atTop atBot := by
        have hle : ∀ᶠ R : ℝ in atTop, mixAlpha R * v ^ 2 - mixShift p R ≤ v ^ 2 - mixShift p R :=
          (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦
            sub_le_sub_right (mul_le_of_le_one_left (sq_nonneg v)
              ((mixAlpha_le_half hR).trans (by norm_num))) _
        have hbot : Tendsto (fun R : ℝ ↦ -mixShift p R + v ^ 2) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_mixShift_atTop hp0 hp1)).atBot_add
            tendsto_const_nhds
        exact tendsto_atBot_mono' atTop hle
          (hbot.congr fun R ↦ by ring)
      exact Real.tendsto_exp_atBot.comp hsub
    have hlog_lim : Tendsto (fun R : ℝ ↦ χ R v) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) 0 :=
        (continuousAt_const.add continuousAt_id).log (by norm_num)
      have hcomp : Tendsto (fun R : ℝ ↦ Real.log (1 + Real.exp (mixAlpha R * v ^ 2 - mixShift p R)))
          atTop (𝓝 (Real.log (1 + 0))) := hc.tendsto.comp hexp_lim
      simpa only [χ, add_zero, Real.log_one] using hcomp
    simpa only [mul_zero] using tendsto_const_nhds.mul hlog_lim
  let bound : ℝ → ℝ := fun v ↦ isotropicGaussianPDF 1 v * (Real.log 2 + v ^ 2 / 2)
  have hbound_int : Integrable bound volume := by
    have h1 := (integrable_isotropicGaussianPDF (E := ℝ) 1).mul_const (Real.log 2)
    have h2 : Integrable (fun v : ℝ ↦ isotropicGaussianPDF 1 v * (v ^ 2 / 2)) volume :=
      (integrable_gaussianOne_mul_sq_const (1 / 2 : ℝ)).congr
        (ae_of_all _ fun v ↦ by ring)
    exact (h1.add h2).congr (ae_of_all _ fun v ↦ by
      dsimp only [Pi.add_apply, bound]; ring)
  have hχ_cont (R : ℝ) : Continuous (χ R) :=
    (continuous_const.add (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_pow 2)).sub continuous_const))).log fun v ↦
        (by positivity : 0 < 1 + Real.exp (mixAlpha R * v ^ 2 - mixShift p R)).ne'
  have hmeas : ∀ᶠ R : ℝ in atTop,
      AEStronglyMeasurable (fun v : ℝ ↦ isotropicGaussianPDF 1 v * χ R v) volume :=
    Filter.Eventually.of_forall fun R ↦
      ((contDiff_isotropicGaussianPDF 1 (k := 0)).continuous.mul (hχ_cont R)).aestronglyMeasurable
  have hχ_le (R : ℝ) (hR : 0 < R) (hcR : 1 ≤ mixShift p R) (v : ℝ) :
      ‖isotropicGaussianPDF 1 v * χ R v‖ ≤ bound v := by
    have hχ0 : 0 ≤ χ R v :=
      Real.log_nonneg (by linarith [Real.exp_pos (mixAlpha R * v ^ 2 - mixShift p R)])
    have hM0 : 0 ≤ isotropicGaussianPDF 1 v := isotropicGaussianPDF_nonneg 1 v
    rw [Real.norm_of_nonneg (mul_nonneg hM0 hχ0)]
    have hmax : max (mixAlpha R * v ^ 2 - mixShift p R) 0 ≤ v ^ 2 / 2 := by
      refine max_le ?_ (by positivity)
      have ha : mixAlpha R * v ^ 2 ≤ v ^ 2 / 2 := by
        have h1 := mul_le_mul_of_nonneg_right (mixAlpha_le_half hR) (sq_nonneg v)
        linarith
      linarith
    refine mul_le_mul_of_nonneg_left ((log_one_add_exp_le _).trans (add_le_add_right hmax _)) hM0
  have hbd : ∀ᶠ R : ℝ in atTop,
      ∀ᵐ v : ℝ ∂volume, ‖isotropicGaussianPDF 1 v * χ R v‖ ≤ bound v :=
    ((eventually_gt_atTop (0 : ℝ)).and (eventually_one_le_mixShift hp0 hp1)).mono
      fun R ⟨hR0, hcR⟩ ↦ ae_of_all _ fun v ↦ hχ_le R hR0 hcR v
  have hχ_int : Tendsto (fun R : ℝ ↦ ∫ v : ℝ, isotropicGaussianPDF 1 v * χ R v) atTop (𝓝 0) := by
    simpa only [mul_zero, integral_zero] using
      tendsto_integral_filter_of_dominated_convergence bound hmeas hbd hbound_int
        (ae_of_all _ hχ_lim)
  have hα_lim : Tendsto (fun R : ℝ ↦ (1 : ℝ) / 2 - mixAlpha R) atTop (𝓝 0) := by
    have hinv : Tendsto (fun R : ℝ ↦ (2 * R)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop two_pos tendsto_id)
    refine hinv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [mixAlpha_apply]
    field_simp [hR.ne']
    ring
  have hdiff : ∀ᶠ R : ℝ in atTop,
      (∫ v : ℝ, isotropicGaussianPDF 1 v * psiMix p R v) - mixLambda p R =
        (∫ v : ℝ, isotropicGaussianPDF 1 v * χ R v) + ((1 : ℝ) / 2 - mixAlpha R) := by
    refine ((eventually_gt_atTop (0 : ℝ)).and (eventually_one_le_mixShift hp0 hp1)).mono
      fun R ⟨hR, hcR⟩ ↦ ?_
    have h1 : Integrable
        (fun v : ℝ ↦ isotropicGaussianPDF 1 v * (mixShift p R - mixAlpha R * v ^ 2)) volume := by
      have h1a := (integrable_isotropicGaussianPDF (E := ℝ) 1).mul_const (mixShift p R)
      have h1b := integrable_gaussianOne_mul_sq_const (mixAlpha R)
      exact (h1a.sub h1b).congr (ae_of_all _ fun v ↦ by
        dsimp only [Pi.sub_apply]; ring)
    have h2 : Integrable (fun v : ℝ ↦ isotropicGaussianPDF 1 v * χ R v) volume :=
      hbound_int.mono' ((contDiff_isotropicGaussianPDF 1 (k := 0)).continuous.mul
        (hχ_cont R)).aestronglyMeasurable (ae_of_all _ fun v ↦ hχ_le R hR hcR v)
    have hpsi : (fun v : ℝ ↦ isotropicGaussianPDF 1 v * psiMix p R v) =
        fun v ↦ isotropicGaussianPDF 1 v * (mixShift p R - mixAlpha R * v ^ 2) +
          isotropicGaussianPDF 1 v * χ R v := funext fun v ↦ by
      rw [psiMix_eq_shift_add hp0 hp1 hR v, mul_add]
    rw [hpsi, integral_add h1 h2, integral_gaussianOne_mul_shift_sub_alpha p R,
      mixLambda_apply]
    ring
  refine Tendsto.congr' (hdiff.mono fun _ h ↦ h.symm) ?_
  simpa only [add_zero] using hχ_int.add hα_lim

/-- Nonnegativity of $\int_{\mathbb{R}} M_T(v) \psi_R(v)\,dv$ for $0 < p \le 1$, $T > 0$,
$R \ge 1$. -/
theorem integral_gaussian_mul_psiMix_nonneg {p T R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ ∫ v : ℝ, isotropicGaussianPDF T v * psiMix p R v :=
  integral_nonneg fun v ↦ mul_nonneg (isotropicGaussianPDF_nonneg T v) (psiMix_nonneg hp0 hp1 R v)

private theorem integral_psiMix_le_of_one_le_shift {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR2 : 2 ≤ R) (hc1 : 1 ≤ mixShift p R) :
    Integrable (psiMix p R) volume ∧
      ∫ v : ℝ, psiMix p R v ≤
        2 * Real.sqrt (2 * mixShift p R / mixAlpha R) * (mixShift p R + 1) +
          Real.sqrt (8 * π) := by
  have hR0 : 0 < R := by linarith
  have hα4 : (1 / 4 : ℝ) ≤ mixAlpha R := one_fourth_le_mixAlpha hR2
  have hα0 : 0 < mixAlpha R := by linarith
  have hc0 : 0 < mixShift p R := by linarith
  set L : ℝ := Real.sqrt (2 * mixShift p R / mixAlpha R)
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hLsq : L ^ 2 = 2 * mixShift p R / mixAlpha R := Real.sq_sqrt (by positivity)
  have hq : mixRatio p * Real.sqrt R = Real.exp (mixShift p R) := by
    rw [mixShift_apply, Real.exp_log (mul_pos (mixRatio_pos hp0 hp1) (Real.sqrt_pos.mpr hR0))]
  have htail (v : ℝ) (hv : L < |v|) : psiMix p R v ≤ Real.exp (-v ^ 2 / 8) := by
    have hvsq : 2 * mixShift p R / mixAlpha R < v ^ 2 := by
      have h1 := sq_lt_sq' (by linarith) hv
      rwa [sq_abs, hLsq] at h1
    have h2 : 2 * mixShift p R < mixAlpha R * v ^ 2 := (div_lt_iff₀' hα0).mp hvsq
    have h3 : mixShift p R - mixAlpha R * v ^ 2 ≤ -(mixAlpha R * v ^ 2) / 2 := by linarith
    have h4 : -(mixAlpha R * v ^ 2) / 2 ≤ -v ^ 2 / 8 := by
      have := mul_le_mul_of_nonneg_right hα4 (sq_nonneg v)
      nlinarith
    have hpos_arg : 0 < mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) :=
      mul_pos (mul_pos (mixRatio_pos hp0 hp1) (Real.sqrt_pos.mpr hR0)) (Real.exp_pos _)
    rw [psiMix_apply]
    calc Real.log (1 + mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2))
        ≤ mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) :=
          log_one_add_le_of_nonneg hpos_arg.le
      _ = Real.exp (mixShift p R - mixAlpha R * v ^ 2) := by
          rw [hq, sub_eq_add_neg, Real.exp_add, neg_mul]
      _ ≤ Real.exp (-v ^ 2 / 8) := Real.exp_le_exp.mpr (h3.trans h4)
  have hbulk (v : ℝ) : psiMix p R v ≤ mixShift p R + 1 := by
    rw [psiMix_apply, hq]
    have hexp : Real.exp (-mixAlpha R * v ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0.le) (sq_nonneg v))
    have h1 : 1 + Real.exp (mixShift p R) * Real.exp (-mixAlpha R * v ^ 2) ≤
        2 * Real.exp (mixShift p R) := by
      have h2 := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (mixShift p R)).le
      have h3 : 1 ≤ Real.exp (mixShift p R) := Real.one_le_exp hc0.le
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc Real.log (1 + Real.exp (mixShift p R) * Real.exp (-mixAlpha R * v ^ 2))
        ≤ Real.log (2 * Real.exp (mixShift p R)) := Real.log_le_log (by positivity) h1
      _ = Real.log 2 + mixShift p R := by
          rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ mixShift p R + 1 := by linarith
  let S : Set ℝ := Set.Icc (-L) L
  have hSm : MeasurableSet S := measurableSet_Icc
  have hS_vol : volume.real S = 2 * L := by
    rw [Measure.real_def, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hdom : ∀ v : ℝ, |psiMix p R v| ≤ S.indicator (fun _ ↦ mixShift p R + 1) v +
      Real.exp (-v ^ 2 / 8) := by
    intro v
    rw [abs_of_nonneg (psiMix_nonneg hp0 hp1.le R v)]
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv]
      linarith [hbulk v, Real.exp_pos (-v ^ 2 / 8)]
    · rw [Set.indicator_of_notMem hv]
      have habs : L < |v| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv
        rcases hv with hv | hv
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl hv)
      linarith [htail v habs]
  have hind_int : Integrable (S.indicator (fun _ ↦ mixShift p R + 1)) volume :=
    (integrableOn_const
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator hSm
  have hsum_int : Integrable (fun v : ℝ ↦ S.indicator (fun _ ↦ mixShift p R + 1) v +
      Real.exp (-v ^ 2 / 8)) volume :=
    hind_int.add exp_neg_sq_div_eight_integrable
  have hpsi_int : Integrable (psiMix p R) volume :=
    hsum_int.mono' (continuous_psiMix hp0 hp1.le R).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by simpa only [Real.norm_eq_abs] using hdom v)
  refine ⟨hpsi_int, ?_⟩
  have hind_eq : ∫ v : ℝ, S.indicator (fun _ ↦ mixShift p R + 1) v =
      2 * L * (mixShift p R + 1) := by
    rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, hS_vol]
  have hexp_eq : ∫ v : ℝ, Real.exp (-v ^ 2 / 8) = Real.sqrt (8 * π) := by
    simp_rw [show ∀ v : ℝ, -v ^ 2 / 8 = -(1 / 8 : ℝ) * v ^ 2 from fun v ↦ by ring]
    rw [integral_gaussian]
    congr 1; ring
  have hmono := integral_mono hpsi_int hsum_int fun v ↦
    (le_abs_self (psiMix p R v)).trans (hdom v)
  rw [integral_add hind_int exp_neg_sq_div_eight_integrable, hind_eq, hexp_eq] at hmono
  exact hmono

/-- **Lemma 4.1 (`lem:scalar`, `\eqref{eq:scalar-bound}`)**:
for fixed $0 < p < 1$, there exists $C_p \ge 0$ such that for all $R \ge 2$ and all $T \ge 1$,
$$0 \le \int_{\mathbb{R}} M_T(v) \psi_R(v)\,dv \le \frac{C_p (\log R)^{3/2}}{\sqrt{T}}.$$ -/
theorem integral_gaussian_mul_psiMix_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ T : ℝ, 1 ≤ T →
      0 ≤ ∫ v : ℝ, isotropicGaussianPDF T v * psiMix p R v ∧
        ∫ v : ℝ, isotropicGaussianPDF T v * psiMix p R v ≤
          C * (Real.log R) ^ (3 / 2 : ℝ) / Real.sqrt T := by
  obtain ⟨C₀, hC₀, hc_le⟩ := mixShift_le_mul_log hp0 hp1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K₁ : ℝ := 4 * Real.sqrt (2 * C₀) * (C₀ + 1 / Real.log 2) +
    Real.sqrt (8 * π) / (Real.log 2) ^ (3 / 2 : ℝ)
  let K₂ : ℝ := Real.exp 1 * Real.sqrt (8 * π) / (Real.log 2) ^ (3 / 2 : ℝ)
  let C : ℝ := (Real.sqrt (2 * π))⁻¹ * max K₁ K₂
  refine ⟨C, by positivity, fun R hR T hT ↦ ?_⟩
  refine ⟨integral_gaussian_mul_psiMix_nonneg hp0 hp1.le, ?_⟩
  have hR0 : 0 < R := by linarith
  have hT0 : 0 < T := by linarith
  have hlogR : Real.log 2 ≤ Real.log R := Real.log_le_log two_pos hR
  have hlogR_pos : 0 < Real.log R := hlog2.trans_le hlogR
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpsi_int_le : ∫ v : ℝ, psiMix p R v ≤ max K₁ K₂ * (Real.log R) ^ (3 / 2 : ℝ) := by
    by_cases hc1 : 1 ≤ mixShift p R
    · obtain ⟨_, hle⟩ := integral_psiMix_le_of_one_le_shift hp0 hp1 hR hc1
      have hcR : mixShift p R ≤ C₀ * Real.log R := hc_le R hR
      have hα4 : (1 / 4 : ℝ) ≤ mixAlpha R := one_fourth_le_mixAlpha hR
      have hsqrt_le : Real.sqrt (2 * mixShift p R / mixAlpha R) ≤
          2 * Real.sqrt (2 * C₀) * (Real.log R) ^ (1 / 2 : ℝ) := by
        have h1 : 2 * mixShift p R / mixAlpha R ≤ 4 * (2 * C₀ * Real.log R) := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        calc Real.sqrt (2 * mixShift p R / mixAlpha R)
            ≤ Real.sqrt (4 * (2 * C₀ * Real.log R)) := Real.sqrt_le_sqrt h1
          _ = Real.sqrt 4 * Real.sqrt (2 * C₀) * Real.sqrt (Real.log R) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity), mul_assoc]
          _ = 2 * Real.sqrt (2 * C₀) * (Real.log R) ^ (1 / 2 : ℝ) := by
              rw [hsqrt4, Real.sqrt_eq_rpow (Real.log R)]
      have hadd_le : mixShift p R + 1 ≤ (C₀ + 1 / Real.log 2) * Real.log R := by
        have h1 : 1 ≤ (1 / Real.log 2) * Real.log R := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hlog2]
          linarith
        linarith
      have hpow_eq : (Real.log R) ^ (1 / 2 : ℝ) * Real.log R = (Real.log R) ^ (3 / 2 : ℝ) := by
        conv_rhs => rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.rpow_add hlogR_pos, Real.rpow_one]
      have hterm1 : 2 * Real.sqrt (2 * mixShift p R / mixAlpha R) * (mixShift p R + 1) ≤
          4 * Real.sqrt (2 * C₀) * (C₀ + 1 / Real.log 2) * (Real.log R) ^ (3 / 2 : ℝ) := by
        calc 2 * Real.sqrt (2 * mixShift p R / mixAlpha R) * (mixShift p R + 1)
            ≤ 2 * (2 * Real.sqrt (2 * C₀) * (Real.log R) ^ (1 / 2 : ℝ)) *
                ((C₀ + 1 / Real.log 2) * Real.log R) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le two_pos.le) hadd_le
                (by positivity [hc1]) (by positivity)
          _ = 4 * Real.sqrt (2 * C₀) * (C₀ + 1 / Real.log 2) *
                ((Real.log R) ^ (1 / 2 : ℝ) * Real.log R) := by ring
          _ = 4 * Real.sqrt (2 * C₀) * (C₀ + 1 / Real.log 2) *
                (Real.log R) ^ (3 / 2 : ℝ) := by rw [hpow_eq]
      have hterm2 : Real.sqrt (8 * π) ≤
          (Real.sqrt (8 * π) / (Real.log 2) ^ (3 / 2 : ℝ)) * (Real.log R) ^ (3 / 2 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hlog2 _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hlog2.le hlogR (by norm_num)) (Real.sqrt_nonneg _)
      have hK1 : ∫ v : ℝ, psiMix p R v ≤ K₁ * (Real.log R) ^ (3 / 2 : ℝ) := by
        dsimp only [K₁]; linarith
      exact hle.trans (by
        have := hK1
        nlinarith [le_max_left K₁ K₂, Real.rpow_nonneg hlogR_pos.le (3 / 2 : ℝ)])
    · push Not at hc1
      have hα4 : (1 / 4 : ℝ) ≤ mixAlpha R := one_fourth_le_mixAlpha hR
      have hq : mixRatio p * Real.sqrt R = Real.exp (mixShift p R) := by
        rw [mixShift_apply, Real.exp_log (mul_pos (mixRatio_pos hp0 hp1) (Real.sqrt_pos.mpr hR0))]
      have hpt (v : ℝ) : psiMix p R v ≤ Real.exp 1 * Real.exp (-v ^ 2 / 8) := by
        have hpos_arg : 0 < mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) :=
          mul_pos (mul_pos (mixRatio_pos hp0 hp1) (Real.sqrt_pos.mpr hR0)) (Real.exp_pos _)
        have hexp1 : mixRatio p * Real.sqrt R ≤ Real.exp 1 := by
          rw [hq]; exact Real.exp_le_exp.mpr hc1.le
        have hαv : -mixAlpha R * v ^ 2 ≤ -v ^ 2 / 8 := by
          have := mul_le_mul_of_nonneg_right hα4 (sq_nonneg v)
          nlinarith
        have hexp2 : Real.exp (-mixAlpha R * v ^ 2) ≤ Real.exp (-v ^ 2 / 8) :=
          Real.exp_le_exp.mpr hαv
        rw [psiMix_apply]
        exact (log_one_add_le_of_nonneg hpos_arg.le).trans (mul_le_mul hexp1 hexp2
          (Real.exp_pos _).le (Real.exp_pos 1).le)
      have hint_dom : Integrable (fun v : ℝ ↦ Real.exp 1 * Real.exp (-v ^ 2 / 8)) volume :=
        exp_neg_sq_div_eight_integrable.const_mul _
      have hint_psi : Integrable (psiMix p R) volume :=
        hint_dom.mono' (continuous_psiMix hp0 hp1.le R).aestronglyMeasurable
          (ae_of_all _ fun v ↦ by
            rw [Real.norm_of_nonneg (psiMix_nonneg hp0 hp1.le R v)]
            exact hpt v)
      have hmono := integral_mono hint_psi hint_dom hpt
      have hexp_eq : ∫ v : ℝ, Real.exp 1 * Real.exp (-v ^ 2 / 8) =
          Real.exp 1 * Real.sqrt (8 * π) := by
        rw [integral_const_mul]
        simp_rw [show ∀ v : ℝ, -v ^ 2 / 8 = -(1 / 8 : ℝ) * v ^ 2 from fun v ↦ by ring]
        rw [integral_gaussian]
        congr 2; ring
      rw [hexp_eq] at hmono
      have hK2 : Real.exp 1 * Real.sqrt (8 * π) ≤ K₂ * (Real.log R) ^ (3 / 2 : ℝ) := by
        dsimp only [K₂]
        rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hlog2 _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hlog2.le hlogR (by norm_num)) (by positivity)
      exact (hmono.trans hK2).trans (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂)
        (Real.rpow_nonneg hlogR_pos.le _))
  have hpsi_int : Integrable (psiMix p R) volume := by
    by_cases hc1 : 1 ≤ mixShift p R
    · exact (integral_psiMix_le_of_one_le_shift hp0 hp1 hR hc1).1
    · push Not at hc1
      have hα4 : (1 / 4 : ℝ) ≤ mixAlpha R := one_fourth_le_mixAlpha hR
      have hq : mixRatio p * Real.sqrt R = Real.exp (mixShift p R) := by
        rw [mixShift_apply, Real.exp_log (mul_pos (mixRatio_pos hp0 hp1) (Real.sqrt_pos.mpr hR0))]
      exact (exp_neg_sq_div_eight_integrable.const_mul (Real.exp 1)).mono'
        (continuous_psiMix hp0 hp1.le R).aestronglyMeasurable (ae_of_all _ fun v ↦ by
          have hexp1 : mixRatio p * Real.sqrt R ≤ Real.exp 1 := by
            rw [hq]; exact Real.exp_le_exp.mpr hc1.le
          have hαv : -mixAlpha R * v ^ 2 ≤ -v ^ 2 / 8 := by
            have := mul_le_mul_of_nonneg_right hα4 (sq_nonneg v)
            nlinarith
          have hpos_arg : 0 ≤ mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) :=
            mul_nonneg (mul_nonneg (mixRatio_nonneg hp0 hp1.le) (Real.sqrt_nonneg R))
              (Real.exp_pos _).le
          rw [Real.norm_of_nonneg (psiMix_nonneg hp0 hp1.le R v), psiMix_apply]
          exact (log_one_add_le_of_nonneg hpos_arg).trans (mul_le_mul
            hexp1 (Real.exp_le_exp.mpr hαv) (Real.exp_pos _).le (Real.exp_pos 1).le))
  have hM_le (v : ℝ) :
      isotropicGaussianPDF T v * psiMix p R v ≤
        ((Real.sqrt (2 * π))⁻¹ / Real.sqrt T) * psiMix p R v := by
    have hMbd : isotropicGaussianPDF T v ≤ (Real.sqrt (2 * π))⁻¹ / Real.sqrt T := by
      rw [isotropicGaussianPDF_real_apply hT0,
        show (Real.sqrt (2 * π * T))⁻¹ = (Real.sqrt (2 * π))⁻¹ / Real.sqrt T by
          rw [Real.sqrt_mul (by positivity), mul_inv, div_eq_mul_inv]]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg v))
          (by positivity)))
    exact mul_le_mul_of_nonneg_right hMbd (psiMix_nonneg hp0 hp1.le R v)
  have hint_prod : Integrable (fun v : ℝ ↦ isotropicGaussianPDF T v * psiMix p R v) volume :=
    integrable_mul_psiMix (integrable_isotropicGaussianPDF T) hp0 hp1.le (by linarith)
  have hmain := (integral_mono hint_prod (hpsi_int.const_mul _) hM_le).trans_eq
    (integral_const_mul _ _)
  calc ∫ v : ℝ, isotropicGaussianPDF T v * psiMix p R v
      ≤ ((Real.sqrt (2 * π))⁻¹ / Real.sqrt T) * ∫ v : ℝ, psiMix p R v := hmain
    _ ≤ ((Real.sqrt (2 * π))⁻¹ / Real.sqrt T) * (max K₁ K₂ * (Real.log R) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpsi_int_le (by positivity)
    _ = C * (Real.log R) ^ (3 / 2 : ℝ) / Real.sqrt T := by dsimp only [C]; ring

/-! ### 3. Lemma 4.2 (`lem:vanishing`): vanishing of higher-temperature and second-gain integrals -/

private theorem tendsto_log_rpow_mul_rpow_neg_atTop (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun R : ℝ ↦ (Real.log R) ^ a * R ^ (-b)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun R : ℝ ↦ Real.log R / R ^ (b / max a 1)) atTop (𝓝 0) := by
    have hpos : 0 < b / max a 1 := div_pos hb (lt_max_of_lt_right zero_lt_one)
    have hlog := Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_rpow_atTop hpos)
    have hdiv : Tendsto (fun R : ℝ ↦ Real.log (R ^ (b / max a 1)) / R ^ (b / max a 1))
        atTop (𝓝 0) := hlog.tendsto_div_nhds_zero
    have hmul : Tendsto (fun R : ℝ ↦ (b / max a 1)⁻¹ *
        (Real.log (R ^ (b / max a 1)) / R ^ (b / max a 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdiv.const_mul (b / max a 1)⁻¹
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ ?_)
    dsimp only
    rw [Real.log_rpow hR]
    field_simp [hpos.ne']
  rcases le_or_gt a 0 with ha | ha
  · rcases ha.lt_or_eq with ha_lt | rfl
    · have h1 : Tendsto (fun R : ℝ ↦ (Real.log R) ^ a) atTop (𝓝 0) := by
        simpa only [← Real.rpow_neg] using
          ((tendsto_rpow_neg_atTop (neg_pos.mpr ha_lt)).comp Real.tendsto_log_atTop).congr
            fun R ↦ by dsimp only [Function.comp_apply]; rw [neg_neg]
      simpa only [mul_zero] using h1.mul (tendsto_rpow_neg_atTop hb)
    · simpa only [Real.rpow_zero, one_mul] using tendsto_rpow_neg_atTop hb
  · have hmax : a ≤ max a 1 := le_max_left a 1
    have hpos : 0 < max a 1 := lt_max_of_lt_right zero_lt_one
    have hpow : Tendsto (fun R : ℝ ↦ (Real.log R / R ^ (b / max a 1)) ^ a) atTop (𝓝 0) := by
      have hc := (continuousAt_id.rpow_const (Or.inr ha.le)).tendsto.comp h0
      simpa only [Function.comp_def, id_eq, Real.zero_rpow ha.ne'] using hc
    have hle : ∀ᶠ R : ℝ in atTop,
        0 ≤ (Real.log R) ^ a * R ^ (-b) ∧
          (Real.log R) ^ a * R ^ (-b) ≤ (Real.log R / R ^ (b / max a 1)) ^ a := by
      refine (eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦ ?_
      have hR0 : 0 < R := by linarith
      have hR1 : 1 ≤ R := by linarith
      have hl0 : 0 ≤ Real.log R := (Real.log_pos one_lt_two).le.trans (Real.log_le_log two_pos hR)
      refine ⟨mul_nonneg (Real.rpow_nonneg hl0 _) (Real.rpow_nonneg hR0.le _), ?_⟩
      rw [Real.div_rpow hl0 (Real.rpow_nonneg hR0.le _), div_eq_mul_inv,
        ← Real.rpow_neg (Real.rpow_nonneg hR0.le _), ← Real.rpow_mul hR0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 ?_)
        (Real.rpow_nonneg hl0 _)
      have h1 : b / max a 1 * a ≤ b / max a 1 * max a 1 :=
        mul_le_mul_of_nonneg_left hmax (div_nonneg hb.le hpos.le)
      rw [div_mul_cancel₀ _ hpos.ne'] at h1
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- First part of **Lemma 4.2 (`lem:vanishing`, `\eqref{eq:vanishing}`)**:
$\int_{\mathbb{R}} M_R(v) \psi_R(v)\,dv \to 0$ as $R \to \infty$. -/
theorem tendsto_integral_gaussianR_mul_psiMix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ ∫ v : ℝ, isotropicGaussianPDF R v * psiMix p R v) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hbd⟩ := integral_gaussian_mul_psiMix_bound hp0 hp1
  have hlim : Tendsto (fun R : ℝ ↦ C * ((Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_log_rpow_mul_rpow_neg_atTop (3 / 2) (1 / 2) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    ((eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦ (hbd R hR R (by linarith)).1)
    ((eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦ ?_)
  refine (hbd R hR R (by linarith)).2.trans_eq ?_
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ R), mul_assoc]

private theorem ae_sin_ne_zero : ∀ᵐ θ ∂μθ, Real.sin θ ≠ 0 := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]; simp_rw [not_not]
  rw [show {θ : ℝ | Real.sin θ = 0} = Set.range (fun k : ℤ ↦ (k : ℝ) * π) from
    Set.ext fun θ ↦ by simp [Real.sin_eq_zero_iff]]
  exact (Set.countable_range _).measure_zero volume

private theorem ae_cos_ne_zero : ∀ᵐ θ ∂μθ, Real.cos θ ≠ 0 := by
  refine ae_restrict_of_ae ?_
  rw [ae_iff]; simp_rw [not_not]
  rw [show {θ : ℝ | Real.cos θ = 0} = Set.range (fun k : ℤ ↦ (2 * (k : ℝ) + 1) * π / 2) from
    Set.ext fun θ ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_range, Real.cos_eq_zero_iff]
      exact exists_congr fun k ↦ eq_comm]
  exact (Set.countable_range _).measure_zero volume

private theorem angularAvg_mono_ae {a b : ℝ → ℝ}
    (ha : IntervalIntegrable a volume 0 (2 * π))
    (hb : IntervalIntegrable b volume 0 (2 * π))
    (hab : ∀ᵐ θ ∂μθ, a θ ≤ b θ) :
    angularAvg a ≤ angularAvg b := by
  rw [angularAvg_apply, angularAvg_apply,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae ?_ ?_ hab) (by positivity)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp ha
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hb

private theorem inv_sqrt_le_rpow_neg_quarter {T R x : ℝ} (hT1 : 1 ≤ T) (hRx : 0 < R * x ^ 2)
    (hTx : R * x ^ 2 ≤ T) :
    (Real.sqrt T)⁻¹ ≤ R ^ (-(1 / 4 : ℝ)) * |x| ^ (-(1 / 2 : ℝ)) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hR0 : 0 < R := pos_of_mul_pos_left hRx (sq_nonneg x)
  have hx0 : x ≠ 0 := by intro hx; simp [hx] at hRx
  calc (Real.sqrt T)⁻¹
      = T ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT0.le]
    _ ≤ T ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    _ ≤ (R * x ^ 2) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hRx hTx (by norm_num)
    _ = R ^ (-(1 / 4 : ℝ)) * (|x| ^ (2 : ℝ)) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.mul_rpow hR0.le (sq_nonneg x), show x ^ 2 = |x| ^ (2 : ℝ) by norm_num]
    _ = R ^ (-(1 / 4 : ℝ)) * |x| ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_mul (abs_nonneg x)]; norm_num

private theorem integrable_tempProfile_mul_psiMix {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ R) :
    Integrable (Function.uncurry fun θ v : ℝ ↦
      isotropicGaussianPDF (tempProfile R θ) v * psiMix p R v) (μθ.prod volume) := by
  have : IsFiniteMeasure μθ := finite_μθ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let B : ℝ → ℝ := fun v ↦
    (Real.log (1 + mixRatio p * Real.sqrt R) * Real.sqrt R) * isotropicGaussianPDF R v
  have hB_int : Integrable B volume := (integrable_isotropicGaussianPDF R).const_mul _
  refine (hB_int.comp_snd μθ).mono' ?_ (ae_of_all _ fun z ↦ ?_)
  · exact ((continuous_isotropicGaussianPDF_comp (continuous_tempProfile R)
      (tempProfile_pos hR0)).mul ((continuous_psiMix hp0 hp1.le R).comp
        continuous_snd)).aestronglyMeasurable
  · change ‖isotropicGaussianPDF (tempProfile R z.1) z.2 * psiMix p R z.2‖ ≤ B z.2
    rw [Real.norm_of_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg _ _)
      (psiMix_nonneg hp0 hp1.le R z.2))]
    have hG : isotropicGaussianPDF (tempProfile R z.1) z.2 ≤
        Real.sqrt R * isotropicGaussianPDF R z.2 := by
      simpa only [div_one] using gaussianPDF_le_mul_of_le one_pos (one_le_tempProfile hR z.1)
        (tempProfile_le hR z.1) z.2
    have hlog_nn : 0 ≤ Real.log (1 + mixRatio p * Real.sqrt R) :=
      Real.log_nonneg (by linarith [mul_nonneg (mixRatio_nonneg hp0 hp1.le) (Real.sqrt_nonneg R)])
    calc isotropicGaussianPDF (tempProfile R z.1) z.2 * psiMix p R z.2
        ≤ (Real.sqrt R * isotropicGaussianPDF R z.2) * Real.log (1 + mixRatio p * Real.sqrt R) :=
          mul_le_mul hG (psiMix_le_log_one_add hp0 hp1.le hR z.2)
            (psiMix_nonneg hp0 hp1.le R z.2)
            (mul_nonneg (Real.sqrt_nonneg R) (isotropicGaussianPDF_nonneg _ _))
      _ = B z.2 := by dsimp only [B]; ring

private theorem integral_avgGaussian_mul_psiMix_eq {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ R) :
    (∫ v : ℝ, avgGaussian R v * psiMix p R v) =
      angularAvg fun θ ↦ ∫ v : ℝ, isotropicGaussianPDF (tempProfile R θ) v * psiMix p R v := by
  let F : ℝ → ℝ → ℝ := fun θ v ↦ isotropicGaussianPDF (tempProfile R θ) v * psiMix p R v
  have hrew (v : ℝ) : avgGaussian R v * psiMix p R v = angularAvg fun θ ↦ F θ v := by
    rw [avgGaussian_apply, mul_comm, ← angularAvg_const_mul]
    exact angularAvg_congr fun θ _ ↦ by dsimp only [F]; ring
  simp_rw [hrew]
  exact (integral_angularAvg_swap (integrable_tempProfile_mul_psiMix hp0 hp1 hR)).2

/-- Second part of **Lemma 4.2 (`lem:vanishing`, `\eqref{eq:vanishing}`)**:
$\int_{\mathbb{R}} G_R(v) \psi_R(v)\,dv \to 0$ as $R \to \infty$. -/
theorem tendsto_integral_avgGaussian_mul_psiMix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ ∫ v : ℝ, avgGaussian R v * psiMix p R v) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hbd⟩ := integral_gaussian_mul_psiMix_bound hp0 hp1
  have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) volume 0 (2 * π) :=
    intervalIntegrable_abs_sin_rpow_neg_half
  have hbound : ∀ᶠ R : ℝ in atTop,
      0 ≤ (∫ v : ℝ, avgGaussian R v * psiMix p R v) ∧
        (∫ v : ℝ, avgGaussian R v * psiMix p R v) ≤
          (C * sinNegHalfAvg) * ((Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 4 : ℝ))) := by
    refine (eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦ ?_
    have hR1 : 1 ≤ R := by linarith
    have hR0 : 0 < R := by linarith
    refine ⟨integral_nonneg fun v ↦
        mul_nonneg (avgGaussian_nonneg R v) (psiMix_nonneg hp0 hp1.le R v),
      ?_⟩
    rw [integral_avgGaussian_mul_psiMix_eq hp0 hp1 hR1]
    let g₁ : ℝ → ℝ := fun θ ↦ ∫ v : ℝ, isotropicGaussianPDF (tempProfile R θ) v * psiMix p R v
    let g₂ : ℝ → ℝ := fun θ ↦
      (C * (Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 4 : ℝ))) * |Real.sin θ| ^ (-(1 / 2 : ℝ))
    have hg₁_cont : Continuous g₁ := by
      refine continuous_of_dominated (fun θ ↦
          ((contDiff_isotropicGaussianPDF (tempProfile R θ) (k := 0)).continuous.mul
            (continuous_psiMix hp0 hp1.le R)).aestronglyMeasurable)
        (fun θ ↦ ae_of_all _ fun v ↦ ?_)
        ((integrable_isotropicGaussianPDF R).const_mul
          (Real.log (1 + mixRatio p * Real.sqrt R) * Real.sqrt R))
        (ae_of_all _ fun v ↦
          (continuous_isotropicGaussianPDF_of_pos (continuous_tempProfile R)
            (tempProfile_pos hR0) v).mul continuous_const)
      rw [Real.norm_of_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg _ _)
        (psiMix_nonneg hp0 hp1.le R v))]
      have hG : isotropicGaussianPDF (tempProfile R θ) v ≤
          Real.sqrt R * isotropicGaussianPDF R v := by
        simpa only [div_one] using gaussianPDF_le_mul_of_le one_pos (one_le_tempProfile hR1 θ)
          (tempProfile_le hR1 θ) v
      have hlog_nn : 0 ≤ Real.log (1 + mixRatio p * Real.sqrt R) :=
        Real.log_nonneg (by linarith [mul_nonneg (mixRatio_nonneg hp0 hp1.le) (Real.sqrt_nonneg R)])
      calc isotropicGaussianPDF (tempProfile R θ) v * psiMix p R v
          ≤ (Real.sqrt R * isotropicGaussianPDF R v) *
              Real.log (1 + mixRatio p * Real.sqrt R) :=
            mul_le_mul hG (psiMix_le_log_one_add hp0 hp1.le hR1 v)
              (psiMix_nonneg hp0 hp1.le R v)
            (mul_nonneg (Real.sqrt_nonneg R) (isotropicGaussianPDF_nonneg _ _))
        _ = (Real.log (1 + mixRatio p * Real.sqrt R) * Real.sqrt R) *
              isotropicGaussianPDF R v := by ring
    have hae : ∀ᵐ θ ∂μθ, g₁ θ ≤ g₂ θ := by
      refine ae_sin_ne_zero.mono fun θ hsin ↦ ?_
      have hT1 : 1 ≤ tempProfile R θ := one_le_tempProfile hR1 θ
      have h1 := (hbd R hR (tempProfile R θ) hT1).2
      have h2 := inv_sqrt_le_rpow_neg_quarter hT1 (mul_pos hR0 (sq_pos_of_ne_zero hsin))
        (mul_sin_sq_le_tempProfile R θ)
      dsimp only [g₁, g₂]
      calc ∫ v : ℝ, isotropicGaussianPDF (tempProfile R θ) v * psiMix p R v
          ≤ C * (Real.log R) ^ (3 / 2 : ℝ) * (Real.sqrt (tempProfile R θ))⁻¹ := by
            simpa only [div_eq_mul_inv] using h1
        _ ≤ C * (Real.log R) ^ (3 / 2 : ℝ) * (R ^ (-(1 / 4 : ℝ)) * |Real.sin θ| ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h2
              (mul_nonneg hC0 (Real.rpow_nonneg (Real.log_nonneg hR1) _))
        _ = (C * (Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 4 : ℝ))) *
              |Real.sin θ| ^ (-(1 / 2 : ℝ)) := by ring
    refine (angularAvg_mono_ae (hg₁_cont.intervalIntegrable 0 (2 * π))
      (hint_sin.const_mul _) hae).trans_eq ?_
    rw [angularAvg_const_mul, ← sinNegHalfAvg_def]
    ring
  have hlim : Tendsto (fun R : ℝ ↦ (C * sinNegHalfAvg) *
      ((Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_log_rpow_mul_rpow_neg_atTop (3 / 2) (1 / 4) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

private theorem integral_double_angularAvg_gaussian_mul_psiMix {p R : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hR : 1 ≤ R) (S : ℝ → ℝ → ℝ) (hS_cont : Continuous (Function.uncurry S))
    (hS_ge1 : ∀ ϑ θ : ℝ, 1 ≤ S ϑ θ) (hS_leR : ∀ ϑ θ : ℝ, S ϑ θ ≤ R) :
    (∫ v : ℝ, (angularAvg fun ϑ ↦ angularAvg fun θ ↦
      isotropicGaussianPDF (S ϑ θ) v) * psiMix p R v) =
      angularAvg fun ϑ ↦ angularAvg fun θ ↦
        ∫ v : ℝ, isotropicGaussianPDF (S ϑ θ) v * psiMix p R v := by
  have : IsFiniteMeasure μθ := finite_μθ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hS_pos (ϑ θ : ℝ) : 0 < S ϑ θ := zero_lt_one.trans_le (hS_ge1 ϑ θ)
  let B : ℝ → ℝ := fun v ↦
    (Real.log (1 + mixRatio p * Real.sqrt R) * Real.sqrt R) * isotropicGaussianPDF R v
  have hB_int : Integrable B volume := (integrable_isotropicGaussianPDF R).const_mul _
  have hlog_nn : 0 ≤ Real.log (1 + mixRatio p * Real.sqrt R) :=
    Real.log_nonneg (by linarith [mul_nonneg (mixRatio_nonneg hp0 hp1.le) (Real.sqrt_nonneg R)])
  have hswap1 (ϑ : ℝ) :
      (∫ v : ℝ, (angularAvg fun θ ↦ isotropicGaussianPDF (S ϑ θ) v) * psiMix p R v) =
        angularAvg fun θ ↦ ∫ v : ℝ, isotropicGaussianPDF (S ϑ θ) v * psiMix p R v := by
    let F : ℝ → ℝ → ℝ := fun θ v ↦ isotropicGaussianPDF (S ϑ θ) v * psiMix p R v
    have hF_cont : Continuous (Function.uncurry F) :=
      (continuous_isotropicGaussianPDF_comp
        (hS_cont.comp (continuous_const.prodMk continuous_id)) (hS_pos ϑ)).mul
        ((continuous_psiMix hp0 hp1.le R).comp continuous_snd)
    have hF_int : Integrable (Function.uncurry F) (μθ.prod volume) :=
      (hB_int.comp_snd μθ).mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        dsimp only [Function.uncurry, F]
        rw [Real.norm_of_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg _ _)
          (psiMix_nonneg hp0 hp1.le R z.2))]
        have hG : isotropicGaussianPDF (S ϑ z.1) z.2 ≤
            Real.sqrt R * isotropicGaussianPDF R z.2 := by
          simpa only [div_one] using gaussianPDF_le_mul_of_le one_pos (hS_ge1 ϑ z.1)
            (hS_leR ϑ z.1) z.2
        calc isotropicGaussianPDF (S ϑ z.1) z.2 * psiMix p R z.2
            ≤ (Real.sqrt R * isotropicGaussianPDF R z.2) *
                Real.log (1 + mixRatio p * Real.sqrt R) :=
              mul_le_mul hG (psiMix_le_log_one_add hp0 hp1.le hR z.2)
                (psiMix_nonneg hp0 hp1.le R z.2)
                (mul_nonneg (Real.sqrt_nonneg R) (isotropicGaussianPDF_nonneg _ _))
          _ = B z.2 := by dsimp only [B]; ring)
    have hrew (v : ℝ) : (angularAvg fun θ ↦ isotropicGaussianPDF (S ϑ θ) v) * psiMix p R v =
        angularAvg fun θ ↦ F θ v := by
      rw [mul_comm, ← angularAvg_const_mul]
      exact angularAvg_congr fun θ _ ↦ by dsimp only [F]; ring
    simp_rw [hrew]
    exact (integral_angularAvg_swap hF_int).2
  let H : ℝ → ℝ → ℝ := fun ϑ v ↦
    (angularAvg fun θ ↦ isotropicGaussianPDF (S ϑ θ) v) * psiMix p R v
  have hJ_cont : Continuous (fun q : ℝ × ℝ ↦
      ∫ θ in (0 : ℝ)..(2 * π), isotropicGaussianPDF (S q.1 θ) q.2) := by
    have hcomp : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ isotropicGaussianPDF (S z.1.1 z.2) z.1.2) := by
      have hc := continuous_isotropicGaussianPDF_comp
        (hS_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        fun z : (ℝ × ℝ) × ℝ ↦ hS_pos z.1.1 z.2
      exact hc.comp (continuous_id.prodMk (continuous_snd.comp continuous_fst))
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun _ ↦ (Real.sqrt (2 * π * 1))⁻¹)
      (fun q ↦ (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun q ↦ ae_of_all _ fun θ _ ↦ ?_) intervalIntegrable_const
      (ae_of_all _ fun θ _ ↦ hcomp.comp (continuous_id.prodMk continuous_const))
    rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg _ _),
      isotropicGaussianPDF_real_apply (hS_pos q.1 θ)]
    have hexp : Real.exp (-q.2 ^ 2 / (2 * S q.1 θ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg q.2))
        (by positivity [hS_pos q.1 θ]))
    have hpre : (Real.sqrt (2 * π * S q.1 θ))⁻¹ ≤ (Real.sqrt (2 * π * 1))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hS_ge1 q.1 θ) (by positivity)))
    exact (mul_le_of_le_one_right (by positivity) hexp).trans hpre
  have hH_cont : Continuous (Function.uncurry H) := by
    have h1 : Continuous (fun q : ℝ × ℝ ↦
        angularAvg fun θ ↦ isotropicGaussianPDF (S q.1 θ) q.2) := by
      simp_rw [angularAvg_apply]
      exact continuous_const.mul hJ_cont
    exact h1.mul ((continuous_psiMix hp0 hp1.le R).comp continuous_snd)
  have hH_int : Integrable (Function.uncurry H) (μθ.prod volume) :=
    (hB_int.comp_snd μθ).mono' hH_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      dsimp only [Function.uncurry, H]
      have havg_nn : 0 ≤ angularAvg fun θ ↦ isotropicGaussianPDF (S z.1 θ) z.2 :=
        angularAvg_nonneg fun θ _ ↦ isotropicGaussianPDF_nonneg _ _
      rw [Real.norm_of_nonneg (mul_nonneg havg_nn (psiMix_nonneg hp0 hp1.le R z.2))]
      have havg_le : (angularAvg fun θ ↦ isotropicGaussianPDF (S z.1 θ) z.2) ≤
          Real.sqrt R * isotropicGaussianPDF R z.2 := by
        have hc : Continuous (fun θ : ℝ ↦ isotropicGaussianPDF (S z.1 θ) z.2) :=
          continuous_isotropicGaussianPDF_of_pos
            (hS_cont.comp (continuous_const.prodMk continuous_id)) (hS_pos z.1) z.2
        refine (angularAvg_mono (hc.intervalIntegrable 0 (2 * π)) intervalIntegrable_const
          fun θ _ ↦ ?_).trans_eq (angularAvg_const _)
        simpa only [div_one] using gaussianPDF_le_mul_of_le one_pos (hS_ge1 z.1 θ)
          (hS_leR z.1 θ) z.2
      calc (angularAvg fun θ ↦ isotropicGaussianPDF (S z.1 θ) z.2) * psiMix p R z.2
          ≤ (Real.sqrt R * isotropicGaussianPDF R z.2) *
              Real.log (1 + mixRatio p * Real.sqrt R) :=
            mul_le_mul havg_le (psiMix_le_log_one_add hp0 hp1.le hR z.2)
              (psiMix_nonneg hp0 hp1.le R z.2)
            (mul_nonneg (Real.sqrt_nonneg R) (isotropicGaussianPDF_nonneg _ _))
        _ = B z.2 := by dsimp only [B]; ring)
  have hrew (v : ℝ) : (angularAvg fun ϑ ↦ angularAvg fun θ ↦
      isotropicGaussianPDF (S ϑ θ) v) * psiMix p R v = angularAvg fun ϑ ↦ H ϑ v := by
    rw [mul_comm, ← angularAvg_const_mul]
    exact angularAvg_congr fun ϑ _ ↦ by dsimp only [H]; ring
  simp_rw [hrew]
  rw [(integral_angularAvg_swap hH_int).2]
  exact angularAvg_congr fun ϑ _ ↦ hswap1 ϑ

private theorem tendsto_double_angularAvg_gaussian_mul_psiMix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S : ℝ → ℝ → ℝ → ℝ) (hS_cont : ∀ R : ℝ, 2 ≤ R → Continuous (Function.uncurry (S R)))
    (hS_ge1 : ∀ R : ℝ, 2 ≤ R → ∀ ϑ θ : ℝ, 1 ≤ S R ϑ θ)
    (hS_leR : ∀ R : ℝ, 2 ≤ R → ∀ ϑ θ : ℝ, S R ϑ θ ≤ R)
    (w : ℝ → ℝ → ℝ) (hw_int : IntervalIntegrable (fun ϑ : ℝ ↦ angularAvg (w ϑ)) volume 0 (2 * π))
    (hw_slice : ∀ ϑ : ℝ, IntervalIntegrable (w ϑ) volume 0 (2 * π))
    (hw_ae : ∀ R : ℝ, 2 ≤ R → ∀ᵐ ϑ ∂μθ, ∀ᵐ θ ∂μθ,
      (Real.sqrt (S R ϑ θ))⁻¹ ≤ R ^ (-(1 / 4 : ℝ)) * w ϑ θ) :
    Tendsto (fun R : ℝ ↦ ∫ v : ℝ, (angularAvg fun ϑ ↦ angularAvg fun θ ↦
      isotropicGaussianPDF (S R ϑ θ) v) * psiMix p R v) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hbd⟩ := integral_gaussian_mul_psiMix_bound hp0 hp1
  let K : ℝ := angularAvg fun ϑ ↦ angularAvg (w ϑ)
  have hbound : ∀ᶠ R : ℝ in atTop,
      0 ≤ (∫ v : ℝ, (angularAvg fun ϑ ↦ angularAvg fun θ ↦
          isotropicGaussianPDF (S R ϑ θ) v) * psiMix p R v) ∧
        (∫ v : ℝ, (angularAvg fun ϑ ↦ angularAvg fun θ ↦
          isotropicGaussianPDF (S R ϑ θ) v) * psiMix p R v) ≤
          (C * K) * ((Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 4 : ℝ))) := by
    refine (eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦ ?_
    have hR1 : 1 ≤ R := by linarith
    have hR0 : 0 < R := by linarith
    have hS_pos (ϑ θ : ℝ) : 0 < S R ϑ θ := zero_lt_one.trans_le (hS_ge1 R hR ϑ θ)
    refine ⟨integral_nonneg fun v ↦ mul_nonneg (angularAvg_nonneg fun ϑ _ ↦
      angularAvg_nonneg fun θ _ ↦ isotropicGaussianPDF_nonneg _ _) (psiMix_nonneg hp0 hp1.le R v),
      ?_⟩
    rw [integral_double_angularAvg_gaussian_mul_psiMix hp0 hp1 hR1 (S R) (hS_cont R hR)
      (hS_ge1 R hR) (hS_leR R hR)]
    let B : ℝ → ℝ := fun v ↦
      (Real.log (1 + mixRatio p * Real.sqrt R) * Real.sqrt R) * isotropicGaussianPDF R v
    have hB_int : Integrable B volume := (integrable_isotropicGaussianPDF R).const_mul _
    have hlog_nn : 0 ≤ Real.log (1 + mixRatio p * Real.sqrt R) :=
      Real.log_nonneg (by linarith [mul_nonneg (mixRatio_nonneg hp0 hp1.le) (Real.sqrt_nonneg R)])
    let g₁ : ℝ → ℝ → ℝ := fun ϑ θ ↦ ∫ v : ℝ, isotropicGaussianPDF (S R ϑ θ) v * psiMix p R v
    have hg₁_cont (ϑ : ℝ) : Continuous (g₁ ϑ) := by
      refine continuous_of_dominated (fun θ ↦
          ((contDiff_isotropicGaussianPDF (S R ϑ θ) (k := 0)).continuous.mul
            (continuous_psiMix hp0 hp1.le R)).aestronglyMeasurable)
        (fun θ ↦ ae_of_all _ fun v ↦ ?_) hB_int
        (ae_of_all _ fun v ↦
          (continuous_isotropicGaussianPDF_of_pos
            ((hS_cont R hR).comp (continuous_const.prodMk continuous_id))
            (hS_pos ϑ) v).mul continuous_const)
      rw [Real.norm_of_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg _ _)
        (psiMix_nonneg hp0 hp1.le R v))]
      have hG : isotropicGaussianPDF (S R ϑ θ) v ≤
          Real.sqrt R * isotropicGaussianPDF R v := by
        simpa only [div_one] using gaussianPDF_le_mul_of_le one_pos (hS_ge1 R hR ϑ θ)
          (hS_leR R hR ϑ θ) v
      calc isotropicGaussianPDF (S R ϑ θ) v * psiMix p R v
          ≤ (Real.sqrt R * isotropicGaussianPDF R v) *
              Real.log (1 + mixRatio p * Real.sqrt R) :=
            mul_le_mul hG (psiMix_le_log_one_add hp0 hp1.le hR1 v)
              (psiMix_nonneg hp0 hp1.le R v)
            (mul_nonneg (Real.sqrt_nonneg R) (isotropicGaussianPDF_nonneg _ _))
        _ = B v := by dsimp only [B]; ring
    have houter_cont : Continuous (fun ϑ : ℝ ↦ angularAvg (g₁ ϑ)) := by
      let H : ℝ → ℝ → ℝ := fun ϑ v ↦
        (angularAvg fun θ ↦ isotropicGaussianPDF (S R ϑ θ) v) * psiMix p R v
      have hJ_cont : Continuous (fun q : ℝ × ℝ ↦
          ∫ θ in (0 : ℝ)..(2 * π), isotropicGaussianPDF (S R q.1 θ) q.2) := by
        have hcomp : Continuous (fun z : (ℝ × ℝ) × ℝ ↦
            isotropicGaussianPDF (S R z.1.1 z.2) z.1.2) := by
          have hc := continuous_isotropicGaussianPDF_comp
            ((hS_cont R hR).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
            fun z : (ℝ × ℝ) × ℝ ↦ hS_pos z.1.1 z.2
          exact hc.comp (continuous_id.prodMk (continuous_snd.comp continuous_fst))
        refine intervalIntegral.continuous_of_dominated_interval
          (bound := fun _ ↦ (Real.sqrt (2 * π * 1))⁻¹)
          (fun q ↦ (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun q ↦ ae_of_all _ fun θ _ ↦ ?_) intervalIntegrable_const
          (ae_of_all _ fun θ _ ↦ hcomp.comp (continuous_id.prodMk continuous_const))
        rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg _ _),
          isotropicGaussianPDF_real_apply (hS_pos q.1 θ)]
        have hexp : Real.exp (-q.2 ^ 2 / (2 * S R q.1 θ)) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg q.2))
            (by positivity [hS_pos q.1 θ]))
        have hpre : (Real.sqrt (2 * π * S R q.1 θ))⁻¹ ≤ (Real.sqrt (2 * π * 1))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hS_ge1 R hR q.1 θ) (by positivity)))
        exact (mul_le_of_le_one_right (by positivity) hexp).trans hpre
      have hH_cont : Continuous (Function.uncurry H) := by
        have h1 : Continuous (fun q : ℝ × ℝ ↦
            angularAvg fun θ ↦ isotropicGaussianPDF (S R q.1 θ) q.2) := by
          simp_rw [angularAvg_apply]
          exact continuous_const.mul hJ_cont
        exact h1.mul ((continuous_psiMix hp0 hp1.le R).comp continuous_snd)
      have hrew (ϑ : ℝ) : angularAvg (g₁ ϑ) = ∫ v : ℝ, H ϑ v := by
        let F : ℝ → ℝ → ℝ := fun θ v ↦ isotropicGaussianPDF (S R ϑ θ) v * psiMix p R v
        have hF_cont : Continuous (Function.uncurry F) :=
          (continuous_isotropicGaussianPDF_comp
            ((hS_cont R hR).comp (continuous_const.prodMk continuous_id)) (hS_pos ϑ)).mul
            ((continuous_psiMix hp0 hp1.le R).comp continuous_snd)
        have hF_int : Integrable (Function.uncurry F) (μθ.prod volume) :=
          (hB_int.comp_snd μθ).mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
            dsimp only [Function.uncurry, F]
            rw [Real.norm_of_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg _ _)
              (psiMix_nonneg hp0 hp1.le R z.2))]
            have hG : isotropicGaussianPDF (S R ϑ z.1) z.2 ≤
                Real.sqrt R * isotropicGaussianPDF R z.2 := by
              simpa only [div_one] using gaussianPDF_le_mul_of_le one_pos (hS_ge1 R hR ϑ z.1)
                (hS_leR R hR ϑ z.1) z.2
            calc isotropicGaussianPDF (S R ϑ z.1) z.2 * psiMix p R z.2
                ≤ (Real.sqrt R * isotropicGaussianPDF R z.2) *
                    Real.log (1 + mixRatio p * Real.sqrt R) :=
                  mul_le_mul hG (psiMix_le_log_one_add hp0 hp1.le hR1 z.2)
                    (psiMix_nonneg hp0 hp1.le R z.2)
                    (mul_nonneg (Real.sqrt_nonneg R) (isotropicGaussianPDF_nonneg _ _))
              _ = B z.2 := by dsimp only [B]; ring)
        have h1 (v : ℝ) : H ϑ v = angularAvg fun θ ↦ F θ v := by
          dsimp only [H, F]
          rw [mul_comm, ← angularAvg_const_mul]
          exact angularAvg_congr fun θ _ ↦ mul_comm _ _
        simp_rw [h1]
        exact (integral_angularAvg_swap hF_int).2.symm
      simp_rw [hrew]
      refine continuous_of_dominated (fun ϑ ↦
          (hH_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun ϑ ↦ ae_of_all _ fun v ↦ ?_) hB_int
        (ae_of_all _ fun v ↦ hH_cont.comp (continuous_id.prodMk continuous_const))
      have havg_nn : 0 ≤ angularAvg fun θ ↦ isotropicGaussianPDF (S R ϑ θ) v :=
        angularAvg_nonneg fun θ _ ↦ isotropicGaussianPDF_nonneg _ _
      rw [Real.norm_of_nonneg (mul_nonneg havg_nn (psiMix_nonneg hp0 hp1.le R v))]
      have havg_le : (angularAvg fun θ ↦ isotropicGaussianPDF (S R ϑ θ) v) ≤
          Real.sqrt R * isotropicGaussianPDF R v := by
        have hc : Continuous (fun θ : ℝ ↦ isotropicGaussianPDF (S R ϑ θ) v) :=
          continuous_isotropicGaussianPDF_of_pos
            ((hS_cont R hR).comp (continuous_const.prodMk continuous_id)) (hS_pos ϑ) v
        refine (angularAvg_mono (hc.intervalIntegrable 0 (2 * π)) intervalIntegrable_const
          fun θ _ ↦ ?_).trans_eq (angularAvg_const _)
        simpa only [div_one] using gaussianPDF_le_mul_of_le one_pos (hS_ge1 R hR ϑ θ)
          (hS_leR R hR ϑ θ) v
      calc (angularAvg fun θ ↦ isotropicGaussianPDF (S R ϑ θ) v) * psiMix p R v
          ≤ (Real.sqrt R * isotropicGaussianPDF R v) *
              Real.log (1 + mixRatio p * Real.sqrt R) :=
            mul_le_mul havg_le (psiMix_le_log_one_add hp0 hp1.le hR1 v)
              (psiMix_nonneg hp0 hp1.le R v)
              (mul_nonneg (Real.sqrt_nonneg R) (isotropicGaussianPDF_nonneg _ _))
        _ = B v := by dsimp only [B]; ring
    let cR : ℝ := C * (Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 4 : ℝ))
    have hcR_nn : 0 ≤ cR :=
      mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (Real.log_nonneg hR1) _))
        (Real.rpow_nonneg hR0.le _)
    have hae_outer : ∀ᵐ ϑ ∂μθ, angularAvg (g₁ ϑ) ≤ cR * angularAvg (w ϑ) := by
      refine (hw_ae R hR).mono fun ϑ hϑ ↦ ?_
      rw [← angularAvg_const_mul]
      refine angularAvg_mono_ae ((hg₁_cont ϑ).intervalIntegrable 0 (2 * π))
        ((hw_slice ϑ).const_mul cR) (hϑ.mono fun θ hθ ↦ ?_)
      have h1 := (hbd R hR (S R ϑ θ) (hS_ge1 R hR ϑ θ)).2
      dsimp only [g₁, cR]
      calc ∫ v : ℝ, isotropicGaussianPDF (S R ϑ θ) v * psiMix p R v
          ≤ C * (Real.log R) ^ (3 / 2 : ℝ) * (Real.sqrt (S R ϑ θ))⁻¹ := by
            simpa only [div_eq_mul_inv] using h1
        _ ≤ C * (Real.log R) ^ (3 / 2 : ℝ) * (R ^ (-(1 / 4 : ℝ)) * w ϑ θ) :=
            mul_le_mul_of_nonneg_left hθ
              (mul_nonneg hC0 (Real.rpow_nonneg (Real.log_nonneg hR1) _))
        _ = (C * (Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 4 : ℝ))) * w ϑ θ := by ring
    refine (angularAvg_mono_ae (houter_cont.intervalIntegrable 0 (2 * π))
      (hw_int.const_mul cR) hae_outer).trans_eq ?_
    rw [angularAvg_const_mul]
    dsimp only [cR, K]
    ring
  have hlim : Tendsto (fun R : ℝ ↦ (C * K) *
      ((Real.log R) ^ (3 / 2 : ℝ) * R ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_log_rpow_mul_rpow_neg_atTop (3 / 2) (1 / 4) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Third part of **Lemma 4.2 (`lem:vanishing`, `\eqref{eq:vanishing}`)**:
$\int_{\mathbb{R}} G_{2,R}^{(1)}(v) \psi_R(v)\,dv \to 0$ as $R \to \infty$. -/
theorem tendsto_integral_secondGain1_mul_psiMix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ ∫ v : ℝ, secondGain1 R v * psiMix p R v) atTop (𝓝 0) := by
  have hrew : (fun R : ℝ ↦ ∫ v : ℝ, secondGain1 R v * psiMix p R v) =ᶠ[atTop]
      fun R : ℝ ↦ ∫ v : ℝ, (angularAvg fun ϑ ↦ angularAvg fun θ ↦
        isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 + Real.sin θ ^ 2) v) *
          psiMix p R v :=
    (eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦
      integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [secondGain1_eq (by linarith)])
  refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
  let w : ℝ → ℝ → ℝ := fun ϑ θ ↦ |Real.sin ϑ| ^ (-(1 / 2 : ℝ)) * |Real.cos θ| ^ (-(1 / 2 : ℝ))
  have hw_slice (ϑ : ℝ) : IntervalIntegrable (w ϑ) volume 0 (2 * π) :=
    intervalIntegrable_abs_cos_rpow_neg_half.const_mul _
  have hw_int : IntervalIntegrable (fun ϑ : ℝ ↦ angularAvg (w ϑ)) volume 0 (2 * π) := by
    have heq : (fun ϑ : ℝ ↦ angularAvg (w ϑ)) =
        fun ϑ : ℝ ↦ sinNegHalfAvg * |Real.sin ϑ| ^ (-(1 / 2 : ℝ)) := funext fun ϑ ↦ by
      dsimp only [w]
      rw [angularAvg_const_mul, angularAvg_abs_cos_rpow_neg_half, mul_comm]
    rw [heq]
    exact intervalIntegrable_abs_sin_rpow_neg_half.const_mul _
  refine tendsto_double_angularAvg_gaussian_mul_psiMix hp0 hp1
    (fun R ϑ θ ↦ tempProfile R ϑ * Real.cos θ ^ 2 + Real.sin θ ^ 2)
    (fun R _ ↦ (((continuous_tempProfile R).comp continuous_fst).mul
      (Real.continuous_cos.comp continuous_snd |>.pow 2)).add
      (Real.continuous_sin.comp continuous_snd |>.pow 2))
    (fun R hR ϑ θ ↦ by
      have h1 := one_le_tempProfile (by linarith : 1 ≤ R) ϑ
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)])
    (fun R hR ϑ θ ↦ by
      have h1 := tempProfile_le (by linarith : 1 ≤ R) ϑ
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)])
    w hw_int hw_slice fun R hR ↦ ?_
  refine ae_sin_ne_zero.mono fun ϑ hsin ↦ ae_cos_ne_zero.mono fun θ hcos ↦ ?_
  have hT1 : 1 ≤ tempProfile R ϑ * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
    have h1 := one_le_tempProfile (by linarith : 1 ≤ R) ϑ
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
  have hlow : R * (Real.sin ϑ * Real.cos θ) ^ 2 ≤
      tempProfile R ϑ * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
    rw [tempProfile_apply]
    nlinarith [sq_nonneg (Real.cos ϑ * Real.cos θ), sq_nonneg (Real.sin θ)]
  have hprod_ne : Real.sin ϑ * Real.cos θ ≠ 0 := mul_ne_zero hsin hcos
  refine (inv_sqrt_le_rpow_neg_quarter hT1 (mul_pos (by linarith) (sq_pos_of_ne_zero hprod_ne))
    hlow).trans_eq ?_
  dsimp only [w]
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- Fourth part of **Lemma 4.2 (`lem:vanishing`, `\eqref{eq:vanishing}`)**:
$\int_{\mathbb{R}} G_{2,R}^{(R)}(v) \psi_R(v)\,dv \to 0$ as $R \to \infty$. -/
theorem tendsto_integral_secondGainR_mul_psiMix {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ ∫ v : ℝ, secondGainR R v * psiMix p R v) atTop (𝓝 0) := by
  have hrew : (fun R : ℝ ↦ ∫ v : ℝ, secondGainR R v * psiMix p R v) =ᶠ[atTop]
      fun R : ℝ ↦ ∫ v : ℝ, (angularAvg fun ϑ ↦ angularAvg fun θ ↦
        isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 + R * Real.sin θ ^ 2) v) *
          psiMix p R v :=
    (eventually_ge_atTop (2 : ℝ)).mono fun R hR ↦
      integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [secondGainR_eq (by linarith)])
  refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
  let w : ℝ → ℝ → ℝ := fun _ θ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))
  have hw_slice (_ : ℝ) : IntervalIntegrable (w 0) volume 0 (2 * π) :=
    intervalIntegrable_abs_sin_rpow_neg_half
  have hw_int : IntervalIntegrable (fun ϑ : ℝ ↦ angularAvg (w ϑ)) volume 0 (2 * π) := by
    dsimp only [w]
    exact intervalIntegrable_const
  refine tendsto_double_angularAvg_gaussian_mul_psiMix hp0 hp1
    (fun R ϑ θ ↦ tempProfile R ϑ * Real.cos θ ^ 2 + R * Real.sin θ ^ 2)
    (fun R _ ↦ (((continuous_tempProfile R).comp continuous_fst).mul
      (Real.continuous_cos.comp continuous_snd |>.pow 2)).add
      (continuous_const.mul (Real.continuous_sin.comp continuous_snd |>.pow 2)))
    (fun R hR ϑ θ ↦ by
      have h1 := one_le_tempProfile (by linarith : 1 ≤ R) ϑ
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)])
    (fun R hR ϑ θ ↦ by
      have h1 := tempProfile_le (by linarith : 1 ≤ R) ϑ
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)])
    w hw_int hw_slice fun R hR ↦ ae_of_all _ fun ϑ ↦ ae_sin_ne_zero.mono fun θ hsin ↦ ?_
  have hT1 : 1 ≤ tempProfile R ϑ * Real.cos θ ^ 2 + R * Real.sin θ ^ 2 := by
    have h1 := one_le_tempProfile (by linarith : 1 ≤ R) ϑ
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have hlow : R * Real.sin θ ^ 2 ≤ tempProfile R ϑ * Real.cos θ ^ 2 + R * Real.sin θ ^ 2 := by
    have hpos := tempProfile_pos (by linarith : 0 < R) ϑ
    nlinarith [sq_nonneg (Real.cos θ)]
  exact inv_sqrt_le_rpow_neg_quarter hT1 (mul_pos (by linarith) (sq_pos_of_ne_zero hsin)) hlow

/-! ### 4. Proposition 4.3 (`prop:linear`): linear-term asymptotics -/

/-- Asymptotic expansion of
$\int_{\mathbb{R}} A_R(v) \psi_R(v)\,dv = -\frac{1}{2}\Lambda_R + o_p(1)$
(Proposition 4.3, line 541). -/
theorem tendsto_integral_collisionProfile_mul_psiMix_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ (∫ v : ℝ, collisionProfile R v * psiMix p R v) -
      (-(1 / 2 : ℝ) * mixLambda p R)) atTop (𝓝 0) := by
  have hrew : (fun R : ℝ ↦ (∫ v : ℝ, collisionProfile R v * psiMix p R v) -
      (-(1 / 2 : ℝ) * mixLambda p R)) =ᶠ[atTop]
      fun R : ℝ ↦ (∫ v : ℝ, avgGaussian R v * psiMix p R v) -
        (1 / 2 : ℝ) * ((∫ v : ℝ, isotropicGaussianPDF 1 v * psiMix p R v) - mixLambda p R) -
        (1 / 2 : ℝ) * (∫ v : ℝ, isotropicGaussianPDF R v * psiMix p R v) := by
    refine (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_
    dsimp only
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hG := integrable_mul_psiMix (integrable_avgGaussian hR0) hp0 hp1.le hR
    have h1 := (integrable_mul_psiMix (integrable_isotropicGaussianPDF 1) hp0 hp1.le hR).const_mul
      (1 / 2 : ℝ)
    have hR_int := (integrable_mul_psiMix (integrable_isotropicGaussianPDF R) hp0 hp1.le
      hR).const_mul (1 / 2 : ℝ)
    have hsub12 : Integrable (fun v : ℝ ↦ avgGaussian R v * psiMix p R v -
        (1 / 2 : ℝ) * (isotropicGaussianPDF 1 v * psiMix p R v)) volume := hG.sub h1
    have hfun : (fun v : ℝ ↦ collisionProfile R v * psiMix p R v) =
        fun v ↦ avgGaussian R v * psiMix p R v -
          (1 / 2 : ℝ) * (isotropicGaussianPDF 1 v * psiMix p R v) -
          (1 / 2 : ℝ) * (isotropicGaussianPDF R v * psiMix p R v) := funext fun v ↦ by
      rw [collisionProfile_apply]; ring
    rw [hfun, integral_sub hsub12 hR_int, integral_sub hG h1,
      integral_const_mul, integral_const_mul]
    ring
  refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
  have hlim := ((tendsto_integral_avgGaussian_mul_psiMix hp0 hp1).sub
    ((tendsto_integral_gaussianOne_mul_psiMix_sub hp0 hp1).const_mul (1 / 2 : ℝ))).sub
    ((tendsto_integral_gaussianR_mul_psiMix hp0 hp1).const_mul (1 / 2 : ℝ))
  simpa only [mul_zero, sub_zero] using hlim

/-- Asymptotic expansion of $\int_{\mathbb{R}} \Pi_R(v) \psi_R(v)\,dv = -(1 - p)\Lambda_R + o_p(1)$
(Proposition 4.3, line 545). -/
theorem tendsto_integral_piMix_mul_psiMix_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ (∫ v : ℝ, piMix p R v * psiMix p R v) -
      (-(1 - p) * mixLambda p R)) atTop (𝓝 0) := by
  have hrew : (fun R : ℝ ↦ (∫ v : ℝ, piMix p R v * psiMix p R v) -
      (-(1 - p) * mixLambda p R)) =ᶠ[atTop]
      fun R : ℝ ↦ 2 * (1 - p) * (∫ v : ℝ, secondGain1 R v * psiMix p R v) +
        2 * p * (∫ v : ℝ, secondGainR R v * psiMix p R v) -
        (1 - p) * ((∫ v : ℝ, isotropicGaussianPDF 1 v * psiMix p R v) - mixLambda p R) -
        p * (∫ v : ℝ, isotropicGaussianPDF R v * psiMix p R v) -
        (∫ v : ℝ, avgGaussian R v * psiMix p R v) := by
    refine (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_
    dsimp only
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have i1 := (integrable_mul_psiMix (integrable_secondGain1 hR0) hp0 hp1.le hR).const_mul
      (2 * (1 - p))
    have i2 := (integrable_mul_psiMix (integrable_secondGainR hR0) hp0 hp1.le hR).const_mul (2 * p)
    have i3 := (integrable_mul_psiMix (integrable_isotropicGaussianPDF 1) hp0 hp1.le hR).const_mul
      (1 - p)
    have i4 := (integrable_mul_psiMix (integrable_isotropicGaussianPDF R) hp0 hp1.le hR).const_mul p
    have i5 := integrable_mul_psiMix (integrable_avgGaussian hR0) hp0 hp1.le hR
    have i12 : Integrable (fun v : ℝ ↦ 2 * (1 - p) * (secondGain1 R v * psiMix p R v) +
        2 * p * (secondGainR R v * psiMix p R v)) volume := i1.add i2
    have i123 : Integrable (fun v : ℝ ↦ 2 * (1 - p) * (secondGain1 R v * psiMix p R v) +
        2 * p * (secondGainR R v * psiMix p R v) -
        (1 - p) * (isotropicGaussianPDF 1 v * psiMix p R v)) volume := i12.sub i3
    have i1234 : Integrable (fun v : ℝ ↦ 2 * (1 - p) * (secondGain1 R v * psiMix p R v) +
        2 * p * (secondGainR R v * psiMix p R v) -
        (1 - p) * (isotropicGaussianPDF 1 v * psiMix p R v) -
        p * (isotropicGaussianPDF R v * psiMix p R v)) volume := i123.sub i4
    have hfun : (fun v : ℝ ↦ piMix p R v * psiMix p R v) =
        fun v ↦ 2 * (1 - p) * (secondGain1 R v * psiMix p R v) +
          2 * p * (secondGainR R v * psiMix p R v) -
          (1 - p) * (isotropicGaussianPDF 1 v * psiMix p R v) -
          p * (isotropicGaussianPDF R v * psiMix p R v) -
          avgGaussian R v * psiMix p R v := funext fun v ↦ by
      rw [piMix_eq p hR0 v]; ring
    rw [hfun, integral_sub i1234 i5, integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
  have hlim := (((((tendsto_integral_secondGain1_mul_psiMix hp0 hp1).const_mul (2 * (1 - p))).add
    ((tendsto_integral_secondGainR_mul_psiMix hp0 hp1).const_mul (2 * p))).sub
    ((tendsto_integral_gaussianOne_mul_psiMix_sub hp0 hp1).const_mul (1 - p))).sub
    ((tendsto_integral_gaussianR_mul_psiMix hp0 hp1).const_mul p)).sub
    (tendsto_integral_avgGaussian_mul_psiMix hp0 hp1)
  simpa only [mul_zero, add_zero, sub_zero] using hlim

/-- **Proposition 4.3 (`prop:linear`, `\eqref{eq:linear-main}`)**:
for fixed $0 < p < 1$, $\int_{\mathbb{R}} A_R(v) L_R(v)\,dv - (1/2 - p)\Lambda_R \to 0$
as $R \to \infty$. -/
theorem tendsto_integral_collisionProfile_mul_kacLOp_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ (∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
      (1 / 2 - p) * mixLambda p R) atTop (𝓝 0) := by
  have hrew : (fun R : ℝ ↦ (∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v) -
      (1 / 2 - p) * mixLambda p R) =ᶠ[atTop]
      fun R : ℝ ↦ ((∫ v : ℝ, collisionProfile R v * psiMix p R v) -
          (-(1 / 2 : ℝ) * mixLambda p R)) -
        ((∫ v : ℝ, piMix p R v * psiMix p R v) - (-(1 - p) * mixLambda p R)) := by
    refine (eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_
    dsimp only
    rw [integral_collisionProfile_mul_kacLOp hp0 hp1 hR]
    ring
  refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
  simpa only [sub_zero] using (tendsto_integral_collisionProfile_mul_psiMix_sub hp0 hp1).sub
    (tendsto_integral_piMix_mul_psiMix_sub hp0 hp1)

end Papers.arxiv_2609_06290
