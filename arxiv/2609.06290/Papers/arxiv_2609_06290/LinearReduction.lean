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

public import Papers.arxiv_2609_06290.GaussianReduction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Logarithmic Mixture Decomposition, Further Gain Terms, and Linear Reduction

Section 3 of `arXiv:2609.06290v1`: logarithmic mixture perturbation $\psi_R$ (`eq:psi`,
`eq:log-f`), simplified logarithmic collision operator $L_R$ (`eq:L-psi`), double angular-average
formulas for the second gain terms $G_{2,R}^{(1)} = P(G_R, M_1)$ and
$G_{2,R}^{(R)} = P(G_R, M_R)$ (`eq:second-gains`), and the linear reduction identity for
$\Pi_R = P(A_R, f_R) + P(f_R, A_R)$ (`lem:linear-reduction`, `eq:Pi`, `eq:AL`).

## Main declarations

- `mixRatio`, `mixAlpha`, `psiMix`: mixture ratio $q = (1 - p)/p$, decay exponent
  $\alpha_R = (R - 1)/(2R)$, and logarithmic perturbation $\psi_R(v)$ (`eq:psi`).
- `log_twoTempMixture_eq`, `kacLOp_twoTempMixture_eq`: exact formulas for $\log f_R$ (`eq:log-f`)
  and $L_R = L_{f_R}$ (`eq:L-psi`).
- `secondGain1`, `secondGainR`: second gain terms $G_{2,R}^{(1)}$ and $G_{2,R}^{(R)}$ with double
  angular-average representations `secondGain1_eq` and `secondGainR_eq` (`eq:second-gains`).
- `piMix`, `piMix_eq`: signed gain combination $\Pi_R$ and its Gaussian expansion (`eq:Pi`).
- `integral_collisionProfile_mul_kacLOp`: linear reduction identity
  $\int A_R L_R = \int A_R \psi_R - \int \Pi_R \psi_R$ (`eq:AL`).

## Source correspondence

- `main0905.tex` (`arXiv:2609.06290v1`): Section 3 (`eq:psi`,
  `eq:log-f`, `eq:L-psi`, `eq:second-gains`, `lem:linear-reduction`, `eq:Pi`, `eq:AL`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06290

open Filter InformationTheory MeasureTheory Real Set
open scoped NNReal Topology

private abbrev μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))

private theorem finite_μθ : IsFiniteMeasure μθ := ⟨by
  rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top⟩

private theorem kacRotEquiv_measEmb (θ : ℝ) : MeasurableEmbedding (kacRotEquiv θ) :=
  (kacRotEquiv θ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

/-! ### 1. Mixture parameters, `psiMix`, `log_twoTempMixture_eq`, and `kacLOp_twoTempMixture_eq` -/

/-- Mixture weight ratio $q = (1 - p) / p$ (`eq:psi`). -/
def mixRatio (p : ℝ) : ℝ := (1 - p) / p

theorem mixRatio_def : mixRatio = fun p : ℝ ↦ (1 - p) / p := by ext p; rw [mixRatio]

theorem mixRatio_apply (p : ℝ) : mixRatio p = (1 - p) / p := by rw [mixRatio]

/-- Positivity of `mixRatio p` for $0 < p < 1$. -/
theorem mixRatio_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < mixRatio p := by
  rw [mixRatio_apply]; exact div_pos (sub_pos.mpr hp1) hp0

/-- Nonnegativity of `mixRatio p` for $0 < p \le 1$. -/
theorem mixRatio_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) : 0 ≤ mixRatio p := by
  rw [mixRatio_apply]; exact div_nonneg (sub_nonneg.mpr hp1) hp0.le

/-- Gaussian exponent gap $\alpha_R = (R - 1) / (2R)$ (`eq:psi`). -/
def mixAlpha (R : ℝ) : ℝ := (R - 1) / (2 * R)

theorem mixAlpha_def : mixAlpha = fun R : ℝ ↦ (R - 1) / (2 * R) := by ext R; rw [mixAlpha]

theorem mixAlpha_apply (R : ℝ) : mixAlpha R = (R - 1) / (2 * R) := by rw [mixAlpha]

/-- Nonnegativity of `mixAlpha R` for $R \ge 1$. -/
theorem mixAlpha_nonneg {R : ℝ} (hR : 1 ≤ R) : 0 ≤ mixAlpha R := by
  rw [mixAlpha_apply]; exact div_nonneg (sub_nonneg.mpr hR) (by linarith)

/-- Strict positivity of `mixAlpha R` for $R > 1$. -/
theorem mixAlpha_pos {R : ℝ} (hR : 1 < R) : 0 < mixAlpha R := by
  rw [mixAlpha_apply]; exact div_pos (sub_pos.mpr hR) (by linarith)

/-- Uniform lower bound $1/4 \le \alpha_R$ for $R \ge 2$. -/
theorem one_fourth_le_mixAlpha {R : ℝ} (hR : 2 ≤ R) : (1 / 4 : ℝ) ≤ mixAlpha R := by
  rw [mixAlpha_apply, le_div_iff₀ (by linarith)]; linarith

/-- Uniform upper bound $\alpha_R \le 1/2$ for $R > 0$. -/
theorem mixAlpha_le_half {R : ℝ} (hR : 0 < R) : mixAlpha R ≤ (1 / 2 : ℝ) := by
  rw [mixAlpha_apply, div_le_iff₀ (by linarith)]; linarith

/-- Logarithmic mixture perturbation
$\psi_R(v) = \log(1 + q \sqrt{R} e^{-\alpha_R v^2})$ (`eq:psi`). -/
def psiMix (p R v : ℝ) : ℝ :=
  Real.log (1 + mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2))

theorem psiMix_def : psiMix = fun p R v : ℝ ↦
    Real.log (1 + mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2)) := by
  ext p R v; rw [psiMix]

theorem psiMix_apply (p R v : ℝ) :
    psiMix p R v = Real.log (1 + mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2)) := by
  rw [psiMix]

/-- Nonnegativity $\psi_R(v) \ge 0$ for $0 < p \le 1$. -/
theorem psiMix_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (R v : ℝ) :
    0 ≤ psiMix p R v := by
  rw [psiMix_apply]
  have hprod : 0 ≤ mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) :=
    mul_nonneg (mul_nonneg (mixRatio_nonneg hp0 hp1) (Real.sqrt_nonneg R))
      (Real.exp_pos (-mixAlpha R * v ^ 2)).le
  exact Real.log_nonneg (by linarith)

/-- Evenness $\psi_R(-v) = \psi_R(v)$. -/
theorem psiMix_even (p R v : ℝ) : psiMix p R (-v) = psiMix p R v := by
  simp only [psiMix_apply, neg_sq]

/-- Continuity of $v \mapsto \psi_R(v)$ for $0 < p \le 1$. -/
theorem continuous_psiMix {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (R : ℝ) :
    Continuous (psiMix p R) := by
  simp_rw [psiMix_def]
  refine (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_pow 2))))).log fun v ↦ ?_
  have h1 : 0 ≤ mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) :=
    mul_nonneg (mul_nonneg (mixRatio_nonneg hp0 hp1) (Real.sqrt_nonneg R))
      (Real.exp_pos (-mixAlpha R * v ^ 2)).le
  change 1 + mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) ≠ 0
  linarith

/-- Uniform upper bound $\psi_R(v) \le \log(1 + q\sqrt{R})$ for $0 < p \le 1$ and $R \ge 1$. -/
theorem psiMix_le_log_one_add {p R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 1 ≤ R) (v : ℝ) :
    psiMix p R v ≤ Real.log (1 + mixRatio p * Real.sqrt R) := by
  have hq : 0 ≤ mixRatio p := mixRatio_nonneg hp0 hp1
  have hexp : Real.exp (-mixAlpha R * v ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mixAlpha_nonneg hR)) (sq_nonneg v))
  have hprod : 0 ≤ mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) :=
    mul_nonneg (mul_nonneg hq (Real.sqrt_nonneg R)) (Real.exp_pos (-mixAlpha R * v ^ 2)).le
  rw [psiMix_apply]
  exact Real.log_le_log (by linarith) (by
    have hle := mul_le_of_le_one_right (mul_nonneg hq (Real.sqrt_nonneg R)) hexp
    linarith)

/-- Uniform absolute bound $|\psi_R(v)| \le \log(1 + q\sqrt{R})$ for $0 < p \le 1$, $R \ge 1$. -/
theorem abs_psiMix_le {p R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 1 ≤ R) (v : ℝ) :
    |psiMix p R v| ≤ Real.log (1 + mixRatio p * Real.sqrt R) := by
  rw [abs_of_nonneg (psiMix_nonneg hp0 hp1 R v)]
  exact psiMix_le_log_one_add hp0 hp1 hR v

/-- Integrability of $g \psi_R$ on $\mathbb{R}$ whenever $g$ is integrable, $0 < p \le 1$, and
$R \ge 1$. -/
theorem integrable_mul_psiMix {g : ℝ → ℝ} (hg : Integrable g volume) {p R : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hR : 1 ≤ R) : Integrable (fun v : ℝ ↦ g v * psiMix p R v) volume := by
  let C : ℝ := Real.log (1 + mixRatio p * Real.sqrt R)
  refine (hg.norm.const_mul C).mono'
    (hg.aestronglyMeasurable.mul (continuous_psiMix hp0 hp1 R).aestronglyMeasurable)
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (abs_psiMix_le hp0 hp1 hR v) (abs_nonneg _)

/-- Exact logarithmic decomposition of $f_R$ (`eq:log-f`):
$\log f_R(v) = \log(p/\sqrt{2\pi R}) - v^2/(2R) + \psi_R(v)$. -/
theorem log_twoTempMixture_eq {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) (v : ℝ) :
    Real.log (twoTempMixture p R v) =
      Real.log (p / Real.sqrt (2 * π * R)) - v ^ 2 / (2 * R) + psiMix p R v := by
  have hp_pos : 0 < p / Real.sqrt (2 * π * R) := div_pos hp0 (Real.sqrt_pos.mpr (by positivity))
  have hprod : 0 ≤ mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) :=
    mul_nonneg (mul_nonneg (mixRatio_pos hp0 hp1).le (Real.sqrt_nonneg R))
      (Real.exp_pos (-mixAlpha R * v ^ 2)).le
  have harg_pos : 0 < 1 + mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) := by linarith
  have hratio : Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) *
      (Real.sqrt (2 * π * R))⁻¹ * Real.exp (-v ^ 2 / (2 * R)) =
      (Real.sqrt (2 * π * 1))⁻¹ * Real.exp (-v ^ 2 / (2 * 1)) := by
    have hsqrt : Real.sqrt R * (Real.sqrt (2 * π * R))⁻¹ = (Real.sqrt (2 * π * 1))⁻¹ := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      simp only [mul_pow, inv_pow, Real.sq_sqrt hR.le,
        Real.sq_sqrt (by positivity : 0 ≤ 2 * π * R),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * π * 1)]
      field_simp [Real.pi_ne_zero, hR.ne']
    have hexp : -mixAlpha R * v ^ 2 + -v ^ 2 / (2 * R) = -v ^ 2 / (2 * 1) := by
      rw [mixAlpha_apply]; field_simp [hR.ne']; ring
    calc Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2) * (Real.sqrt (2 * π * R))⁻¹ *
          Real.exp (-v ^ 2 / (2 * R))
        = (Real.sqrt R * (Real.sqrt (2 * π * R))⁻¹) *
            (Real.exp (-mixAlpha R * v ^ 2) * Real.exp (-v ^ 2 / (2 * R))) := by ring
      _ = (Real.sqrt (2 * π * 1))⁻¹ * Real.exp (-v ^ 2 / (2 * 1)) := by
          rw [hsqrt, ← Real.exp_add, hexp]
  have hfac : twoTempMixture p R v =
      (p / Real.sqrt (2 * π * R) * Real.exp (-v ^ 2 / (2 * R))) *
        (1 + mixRatio p * Real.sqrt R * Real.exp (-mixAlpha R * v ^ 2)) := by
    rw [twoTempMixture_apply, isotropicGaussianPDF_real_apply one_pos,
      isotropicGaussianPDF_real_apply hR, ← hratio, mixRatio_apply]
    field_simp [hp0.ne', hR.ne']; ring
  rw [hfac, Real.log_mul (mul_pos hp_pos (Real.exp_pos _)).ne' harg_pos.ne',
    Real.log_mul hp_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← psiMix_apply]
  ring

/-- Simplified logarithmic collision operator $L_R = L_{f_R}$ (`eq:L-psi`):
the constant and quadratic terms of $\log f_R$ cancel by energy conservation. -/
theorem kacLOp_twoTempMixture_eq {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) (v : ℝ) :
    kacLOp (twoTempMixture p R) v = angularAvg fun θ ↦
      ∫ vStar : ℝ, twoTempMixture p R vStar *
        (psiMix p R v + psiMix p R vStar -
          psiMix p R (kacVel' v vStar θ) - psiMix p R (kacVelStar' v vStar θ)) := by
  rw [kacLOp_apply]
  refine angularAvg_congr fun θ _ ↦ ?_
  congr 1; ext vStar
  have hpos := twoTempMixture_pos hp0 hp1 hR
  have hlog : Real.log (twoTempMixture p R v * twoTempMixture p R vStar /
      (twoTempMixture p R (kacVel' v vStar θ) * twoTempMixture p R (kacVelStar' v vStar θ))) =
      psiMix p R v + psiMix p R vStar -
        psiMix p R (kacVel' v vStar θ) - psiMix p R (kacVelStar' v vStar θ) := by
    rw [Real.log_div (mul_pos (hpos _) (hpos _)).ne' (mul_pos (hpos _) (hpos _)).ne',
      Real.log_mul (hpos _).ne' (hpos _).ne', Real.log_mul (hpos _).ne' (hpos _).ne',
      log_twoTempMixture_eq hp0 hp1 hR v, log_twoTempMixture_eq hp0 hp1 hR vStar,
      log_twoTempMixture_eq hp0 hp1 hR (kacVel' v vStar θ),
      log_twoTempMixture_eq hp0 hp1 hR (kacVelStar' v vStar θ)]
    have hE := congrArg (· / (2 * R)) (kacVel'_sq_add_kacVelStar'_sq v vStar θ)
    field_simp [hR.ne'] at hE ⊢
    linarith
  rw [hlog]

/-! ### 2. Symmetry of `kacGain` and second gain terms (`eq:second-gains`) -/

/-- Evenness of `kacGain g h` when both `g` and `h` are even. -/
theorem kacGain_even {g h : ℝ → ℝ} (hg : ∀ v : ℝ, g (-v) = g v) (hh : ∀ v : ℝ, h (-v) = h v)
    (v : ℝ) : kacGain g h (-v) = kacGain g h v := by
  simp only [kacGain_apply]
  refine angularAvg_congr fun θ _ ↦ ?_
  rw [← integral_neg_eq_self (fun vStar ↦ g (kacVel' (-v) vStar θ) * h (kacVelStar' (-v) vStar θ))]
  congr 1; ext vStar
  rw [kacVel'_neg_neg, kacVelStar'_neg_neg, hg, hh]

/-- Second gain term $G_{2,R}^{(1)} = P(G_R, M_1)$ (`eq:second-gains`). -/
def secondGain1 (R v : ℝ) : ℝ :=
  kacGain (avgGaussian R) (InformationTheory.isotropicGaussianPDF 1) v

theorem secondGain1_def : secondGain1 = fun R v : ℝ ↦
    kacGain (avgGaussian R) (InformationTheory.isotropicGaussianPDF 1) v := by
  ext R v; rw [secondGain1]

theorem secondGain1_apply (R v : ℝ) :
    secondGain1 R v = kacGain (avgGaussian R) (InformationTheory.isotropicGaussianPDF 1) v := by
  rw [secondGain1]

/-- Second gain term $G_{2,R}^{(R)} = P(G_R, M_R)$ (`eq:second-gains`). -/
def secondGainR (R v : ℝ) : ℝ :=
  kacGain (avgGaussian R) (InformationTheory.isotropicGaussianPDF R) v

theorem secondGainR_def : secondGainR = fun R v : ℝ ↦
    kacGain (avgGaussian R) (InformationTheory.isotropicGaussianPDF R) v := by
  ext R v; rw [secondGainR]

theorem secondGainR_apply (R v : ℝ) :
    secondGainR R v = kacGain (avgGaussian R) (InformationTheory.isotropicGaussianPDF R) v := by
  rw [secondGainR]

private theorem angularAvg_swap {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (hbd : ∃ C : ℝ, ∀ θ ϑ : ℝ, |G θ ϑ| ≤ C) :
    angularAvg (fun θ ↦ angularAvg fun ϑ ↦ G θ ϑ) =
      angularAvg (fun ϑ ↦ angularAvg fun θ ↦ G θ ϑ) := by
  have : IsFiniteMeasure μθ := finite_μθ
  rcases hbd with ⟨C, hC⟩
  have hInt : Integrable (Function.uncurry G) (μθ.prod μθ) :=
    (integrable_const C).mono' hG.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs]; exact hC p.1 p.2)
  have hsw : (∫ θ : ℝ, ∫ ϑ : ℝ, G θ ϑ ∂μθ ∂μθ) = ∫ ϑ : ℝ, ∫ θ : ℝ, G θ ϑ ∂μθ ∂μθ :=
    integral_integral_swap hInt
  simp_rw [angularAvg_apply, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    integral_const_mul]
  simpa only [mul_assoc] using congrArg (fun x ↦ (2 * π)⁻¹ * ((2 * π)⁻¹ * x)) hsw

/-- General double angular-average formula for $P(G_R, M_T)$ with $R, T > 0$. -/
theorem kacGain_avgGaussian_isotropicGaussianPDF {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (v : ℝ) :
    kacGain (avgGaussian R) (InformationTheory.isotropicGaussianPDF T) v =
      angularAvg fun ϑ ↦ angularAvg fun θ ↦
        InformationTheory.isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 +
          T * Real.sin θ ^ 2) v := by
  have : IsFiniteMeasure μθ := finite_μθ
  let a := min 1 R; let b := max 1 R; let B := max b T
  have ha : 0 < a := lt_min one_pos hR
  have hb : 0 < b := lt_max_of_lt_left one_pos
  have hB : 0 < B := lt_max_of_lt_left hb
  have hT_pos := tempProfile_pos hR
  have hpre_le (ϑ : ℝ) : (Real.sqrt (2 * π * tempProfile R ϑ))⁻¹ ≤ (Real.sqrt (2 * π * a))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity [hT_pos ϑ]))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_tempProfile R ϑ) (by positivity)))
  have hbd_prod (θ ϑ vStar : ℝ) :
      |isotropicGaussianPDF (tempProfile R ϑ) (kacVel' v vStar θ) *
          isotropicGaussianPDF T (kacVelStar' v vStar θ)| ≤
        ((Real.sqrt (2 * π * a))⁻¹ * (Real.sqrt (2 * π * T))⁻¹) *
          Real.exp (-vStar ^ 2 / (2 * B)) := by
    have h1 : isotropicGaussianPDF (tempProfile R ϑ) (kacVel' v vStar θ) ≤
        (Real.sqrt (2 * π * a))⁻¹ * Real.exp (-kacVel' v vStar θ ^ 2 / (2 * B)) := by
      rw [isotropicGaussianPDF_real_apply (hT_pos ϑ)]
      refine mul_le_mul (hpre_le ϑ) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [hT_pos ϑ])
        (by linarith [tempProfile_le_max R ϑ, le_max_left b T])
    have h2 : isotropicGaussianPDF T (kacVelStar' v vStar θ) ≤
        (Real.sqrt (2 * π * T))⁻¹ * Real.exp (-kacVelStar' v vStar θ ^ 2 / (2 * B)) := by
      rw [isotropicGaussianPDF_real_apply hT]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [le_max_right b T])
    rw [abs_of_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg _ _)
      (isotropicGaussianPDF_nonneg _ _))]
    calc isotropicGaussianPDF (tempProfile R ϑ) (kacVel' v vStar θ) *
            isotropicGaussianPDF T (kacVelStar' v vStar θ)
        ≤ ((Real.sqrt (2 * π * a))⁻¹ * Real.exp (-kacVel' v vStar θ ^ 2 / (2 * B))) *
            ((Real.sqrt (2 * π * T))⁻¹ * Real.exp (-kacVelStar' v vStar θ ^ 2 / (2 * B))) :=
          mul_le_mul h1 h2 (isotropicGaussianPDF_nonneg _ _) (by positivity)
      _ = ((Real.sqrt (2 * π * a))⁻¹ * (Real.sqrt (2 * π * T))⁻¹) *
            Real.exp (-(v ^ 2 + vStar ^ 2) / (2 * B)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add,
            show -kacVel' v vStar θ ^ 2 / (2 * B) + -kacVelStar' v vStar θ ^ 2 / (2 * B) =
              -(kacVel' v vStar θ ^ 2 + kacVelStar' v vStar θ ^ 2) / (2 * B) by ring,
            kacVel'_sq_add_kacVelStar'_sq]
      _ ≤ ((Real.sqrt (2 * π * a))⁻¹ * (Real.sqrt (2 * π * T))⁻¹) *
            Real.exp (-vStar ^ 2 / (2 * B)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right (by linarith [sq_nonneg v]) (by positivity)
  have hslice (θ : ℝ) :
      (∫ vStar : ℝ, avgGaussian R (kacVel' v vStar θ) *
          isotropicGaussianPDF T (kacVelStar' v vStar θ)) =
        angularAvg fun ϑ ↦ isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 +
          T * Real.sin θ ^ 2) v := by
    let F (ϑ vStar : ℝ) := isotropicGaussianPDF (tempProfile R ϑ) (kacVel' v vStar θ) *
      isotropicGaussianPDF T (kacVelStar' v vStar θ)
    have hF_cont : Continuous (Function.uncurry F) := by
      have hc1 := continuous_isotropicGaussianPDF_comp (continuous_tempProfile R) hT_pos
      have hc2 := (contDiff_isotropicGaussianPDF (E := ℝ) T (k := 0)).continuous
      exact (hc1.comp (continuous_fst.prodMk ((continuous_kacVel'_pair v).comp
        (continuous_snd.prodMk continuous_const)))).mul (hc2.comp
        ((continuous_kacVelStar'_pair v).comp (continuous_snd.prodMk continuous_const)))
    have hF_bd : Integrable (fun vStar : ℝ ↦
        ((Real.sqrt (2 * π * a))⁻¹ * (Real.sqrt (2 * π * T))⁻¹) *
          Real.exp (-(2 * B)⁻¹ * vStar ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    have hF_int : Integrable (Function.uncurry F) (μθ.prod volume) :=
      (hF_bd.comp_snd μθ).mono' hF_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, F]
        simpa only [show -(2 * B)⁻¹ * z.2 ^ 2 = -z.2 ^ 2 / (2 * B) by ring] using
          hbd_prod θ z.1 z.2)
    have hrew : (fun vStar : ℝ ↦ avgGaussian R (kacVel' v vStar θ) *
        isotropicGaussianPDF T (kacVelStar' v vStar θ)) =
        fun vStar ↦ angularAvg fun ϑ ↦ F ϑ vStar := by
      ext vStar
      rw [avgGaussian_apply, mul_comm, ← angularAvg_const_mul]
      congr 1; ext ϑ; simp only [F, mul_comm]
    rw [hrew, (integral_angularAvg_swap hF_int).2]
    exact angularAvg_congr fun ϑ _ ↦
      integral_kacVel'_isotropicGaussianPDF (hT_pos ϑ) hT v θ
  rw [kacGain_apply]
  simp_rw [hslice]
  have hTemp_cont : Continuous (fun p : ℝ × ℝ ↦ tempProfile R p.2 * Real.cos p.1 ^ 2 +
      T * Real.sin p.1 ^ 2) :=
    (((continuous_tempProfile R).comp continuous_snd).mul
      (Real.continuous_cos.comp continuous_fst |>.pow 2)).add
      (continuous_const.mul (Real.continuous_sin.comp continuous_fst |>.pow 2))
  have hTemp_pos (p : ℝ × ℝ) : 0 < tempProfile R p.2 * Real.cos p.1 ^ 2 + T * Real.sin p.1 ^ 2 := by
    have hm := lt_min (hT_pos p.2) hT
    nlinarith [Real.cos_sq_add_sin_sq p.1, sq_nonneg (Real.cos p.1), sq_nonneg (Real.sin p.1),
      min_le_left (tempProfile R p.2) T, min_le_right (tempProfile R p.2) T]
  have hm : 0 < min a T := lt_min ha hT
  have hTemp_low (θ ϑ : ℝ) : min a T ≤ tempProfile R ϑ * Real.cos θ ^ 2 + T * Real.sin θ ^ 2 := by
    have hc := min_le_tempProfile R ϑ
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ),
      min_le_left a T, min_le_right a T]
  exact angularAvg_swap (continuous_isotropicGaussianPDF_of_pos hTemp_cont hTemp_pos v)
    ⟨(Real.sqrt (2 * π * min a T))⁻¹, fun θ ϑ ↦ by
      rw [abs_of_nonneg (isotropicGaussianPDF_nonneg _ _),
        isotropicGaussianPDF_real_apply (hTemp_pos (θ, ϑ))]
      have hexp : Real.exp (-v ^ 2 / (2 * (tempProfile R ϑ * Real.cos θ ^ 2 +
          T * Real.sin θ ^ 2))) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg v))
          (by positivity [hTemp_pos (θ, ϑ)]))
      have hpre : (Real.sqrt (2 * π * (tempProfile R ϑ * Real.cos θ ^ 2 +
          T * Real.sin θ ^ 2)))⁻¹ ≤ (Real.sqrt (2 * π * min a T))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hTemp_low θ ϑ) (by positivity)))
      exact (mul_le_of_le_one_right (by positivity) hexp).trans hpre⟩

/-- Double angular-average formula for $G_{2,R}^{(1)}$ (`eq:second-gains`). -/
theorem secondGain1_eq {R : ℝ} (hR : 0 < R) (v : ℝ) :
    secondGain1 R v = angularAvg fun ϑ ↦ angularAvg fun θ ↦
      InformationTheory.isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 +
        Real.sin θ ^ 2) v := by
  rw [secondGain1_apply]
  simpa only [one_mul] using kacGain_avgGaussian_isotropicGaussianPDF hR one_pos v

/-- Double angular-average formula for $G_{2,R}^{(R)}$ (`eq:second-gains`). -/
theorem secondGainR_eq {R : ℝ} (hR : 0 < R) (v : ℝ) :
    secondGainR R v = angularAvg fun ϑ ↦ angularAvg fun θ ↦
      InformationTheory.isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 +
        R * Real.sin θ ^ 2) v := by
  rw [secondGainR_apply]
  exact kacGain_avgGaussian_isotropicGaussianPDF hR hR v

theorem secondGain1_nonneg (R v : ℝ) : 0 ≤ secondGain1 R v := by
  rw [secondGain1_apply, kacGain_apply]
  exact angularAvg_nonneg fun θ _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (avgGaussian_nonneg _ _) (isotropicGaussianPDF_nonneg _ _)

theorem secondGainR_nonneg (R v : ℝ) : 0 ≤ secondGainR R v := by
  rw [secondGainR_apply, kacGain_apply]
  exact angularAvg_nonneg fun θ _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (avgGaussian_nonneg _ _) (isotropicGaussianPDF_nonneg _ _)

theorem secondGain1_even (R v : ℝ) : secondGain1 R (-v) = secondGain1 R v := by
  rw [secondGain1_apply, secondGain1_apply]
  exact kacGain_even (avgGaussian_even R) (isotropicGaussianPDF_neg 1) v

theorem secondGainR_even (R v : ℝ) : secondGainR R (-v) = secondGainR R v := by
  rw [secondGainR_apply, secondGainR_apply]
  exact kacGain_even (avgGaussian_even R) (isotropicGaussianPDF_neg R) v

private theorem continuous_avgGaussian_kacTemp {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    Continuous (fun v : ℝ ↦ angularAvg fun ϑ ↦ angularAvg fun θ ↦
      isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 + T * Real.sin θ ^ 2) v) := by
  let a := min (min 1 R) T
  have ha : 0 < a := lt_min (lt_min one_pos hR) hT
  have hT_pos (ϑ θ : ℝ) : 0 < tempProfile R ϑ * Real.cos θ ^ 2 + T * Real.sin θ ^ 2 := by
    have hm := lt_min (tempProfile_pos hR ϑ) hT
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ),
      min_le_left (tempProfile R ϑ) T, min_le_right (tempProfile R ϑ) T]
  have hT_low (ϑ θ : ℝ) : a ≤ tempProfile R ϑ * Real.cos θ ^ 2 + T * Real.sin θ ^ 2 := by
    have hc := min_le_tempProfile R ϑ
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ),
      min_le_left (min 1 R) T, min_le_right (min 1 R) T]
  have hTemp_cont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      tempProfile R q.1.2 * Real.cos q.2 ^ 2 + T * Real.sin q.2 ^ 2) :=
    (((continuous_tempProfile R).comp (continuous_snd.comp continuous_fst)).mul
      (Real.continuous_cos.comp continuous_snd |>.pow 2)).add
      (continuous_const.mul (Real.continuous_sin.comp continuous_snd |>.pow 2))
  have hcomp : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      isotropicGaussianPDF (tempProfile R q.1.2 * Real.cos q.2 ^ 2 + T * Real.sin q.2 ^ 2)
        q.1.1) := by
    have hc := continuous_isotropicGaussianPDF_comp hTemp_cont fun q ↦ hT_pos q.1.2 q.2
    exact hc.comp (continuous_id.prodMk (continuous_fst.comp continuous_fst))
  have hbd (v ϑ θ : ℝ) :
      |isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 + T * Real.sin θ ^ 2) v| ≤
        (Real.sqrt (2 * π * a))⁻¹ := by
    rw [abs_of_nonneg (isotropicGaussianPDF_nonneg _ _),
      isotropicGaussianPDF_real_apply (hT_pos ϑ θ)]
    have hexp : Real.exp (-v ^ 2 / (2 * (tempProfile R ϑ * Real.cos θ ^ 2 +
        T * Real.sin θ ^ 2))) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg v)) (by positivity [hT_pos ϑ θ]))
    have hpre : (Real.sqrt (2 * π * (tempProfile R ϑ * Real.cos θ ^ 2 +
        T * Real.sin θ ^ 2)))⁻¹ ≤ (Real.sqrt (2 * π * a))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hT_low ϑ θ) (by positivity)))
    exact (mul_le_of_le_one_right (by positivity) hexp).trans hpre
  let J (v ϑ : ℝ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π),
    isotropicGaussianPDF (tempProfile R ϑ * Real.cos θ ^ 2 + T * Real.sin θ ^ 2) v
  have hJ_cont : Continuous (Function.uncurry J) :=
    intervalIntegral.continuous_of_dominated_interval
      (bound := fun _ ↦ (Real.sqrt (2 * π * a))⁻¹)
      (fun p ↦ (hcomp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ fun θ _ ↦ by simpa only [Real.norm_eq_abs] using hbd p.1 p.2 θ)
      intervalIntegrable_const
      (ae_of_all _ fun θ _ ↦ hcomp.comp (continuous_id.prodMk continuous_const))
  have hJ_bd (v ϑ : ℝ) : |J v ϑ| ≤ (2 * π) * (Real.sqrt (2 * π * a))⁻¹ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
      (C := (Real.sqrt (2 * π * a))⁻¹) (f := fun θ ↦ isotropicGaussianPDF
        (tempProfile R ϑ * Real.cos θ ^ 2 + T * Real.sin θ ^ 2) v)
      fun θ _ ↦ by simpa only [Real.norm_eq_abs] using hbd v ϑ θ
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)] at hle
    exact hle.trans_eq (mul_comm _ _)
  have hrew (v : ℝ) : (angularAvg fun ϑ ↦ angularAvg fun θ ↦ isotropicGaussianPDF
      (tempProfile R ϑ * Real.cos θ ^ 2 + T * Real.sin θ ^ 2) v) =
      (2 * π)⁻¹ * ∫ ϑ in (0 : ℝ)..(2 * π), (2 * π)⁻¹ * J v ϑ := by
    simp only [angularAvg_apply, J]
  simp_rw [hrew]
  refine continuous_const.mul (intervalIntegral.continuous_of_dominated_interval
    (bound := fun _ ↦ (2 * π)⁻¹ * ((2 * π) * (Real.sqrt (2 * π * a))⁻¹))
    (fun v ↦ (continuous_const.mul (hJ_cont.comp (continuous_const (y := v) |>.prodMk
      continuous_id))).aestronglyMeasurable)
    (fun v ↦ ae_of_all _ fun ϑ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hJ_bd v ϑ) (by positivity))
    intervalIntegrable_const
    (ae_of_all _ fun ϑ _ ↦ continuous_const.mul (hJ_cont.comp (continuous_id.prodMk
      (continuous_const (y := ϑ))))))

theorem continuous_secondGain1 {R : ℝ} (hR : 0 < R) : Continuous (secondGain1 R) := by
  simpa only [funext (secondGain1_eq hR), one_mul] using
    continuous_avgGaussian_kacTemp hR one_pos

theorem continuous_secondGainR {R : ℝ} (hR : 0 < R) : Continuous (secondGainR R) := by
  simpa only [funext (secondGainR_eq hR)] using continuous_avgGaussian_kacTemp hR hR

theorem integrable_secondGain1 {R : ℝ} (hR : 0 < R) : Integrable (secondGain1 R) volume := by
  simpa only [secondGain1_def] using
    integrable_kacGain (integrable_avgGaussian hR) (integrable_isotropicGaussianPDF 1)

theorem integrable_secondGainR {R : ℝ} (hR : 0 < R) : Integrable (secondGainR R) volume := by
  simpa only [secondGainR_def] using
    integrable_kacGain (integrable_avgGaussian hR) (integrable_isotropicGaussianPDF R)

/-! ### 3. $\Pi_R$ and linear reduction (`lem:linear-reduction`, `eq:Pi`, `eq:AL`) -/

/-- Symmetrized linear gain term $\Pi_R = P(A_R, f_R) + P(f_R, A_R)$ (`lem:linear-reduction`). -/
def piMix (p R v : ℝ) : ℝ :=
  kacGain (collisionProfile R) (twoTempMixture p R) v +
    kacGain (twoTempMixture p R) (collisionProfile R) v

theorem piMix_def : piMix = fun p R v : ℝ ↦
    kacGain (collisionProfile R) (twoTempMixture p R) v +
      kacGain (twoTempMixture p R) (collisionProfile R) v := by
  ext p R v; rw [piMix]

theorem piMix_apply (p R v : ℝ) :
    piMix p R v = kacGain (collisionProfile R) (twoTempMixture p R) v +
      kacGain (twoTempMixture p R) (collisionProfile R) v := by
  rw [piMix]

theorem piMix_even (p R v : ℝ) : piMix p R (-v) = piMix p R v := by
  rw [piMix_apply, piMix_apply,
    kacGain_even (collisionProfile_even R) (twoTempMixture_even p R) v,
    kacGain_even (twoTempMixture_even p R) (collisionProfile_even R) v]

theorem integrable_piMix (p : ℝ) {R : ℝ} (hR : 0 < R) : Integrable (piMix p R) volume := by
  rw [piMix_def]
  exact ((integrable_kacGain (integrable_collisionProfile hR) (integrable_twoTempMixture p R)).add
    (integrable_kacGain (integrable_twoTempMixture p R) (integrable_collisionProfile hR))).congr
    (ae_of_all _ fun _ ↦ rfl)

/-- Explicit Gaussian expansion of $\Pi_R$ (`eq:Pi`):
$\Pi_R = 2(1-p) G_{2,R}^{(1)} + 2p G_{2,R}^{(R)} - (1-p) M_1 - p M_R - G_R$. -/
theorem piMix_eq (p : ℝ) {R : ℝ} (hR : 0 < R) (v : ℝ) :
    piMix p R v = 2 * (1 - p) * secondGain1 R v + 2 * p * secondGainR R v -
      (1 - p) * InformationTheory.isotropicGaussianPDF 1 v -
      p * InformationTheory.isotropicGaussianPDF R v - avgGaussian R v := by
  rw [piMix_apply, kacGain_comm (twoTempMixture p R) (collisionProfile R) v]
  have hM1 := hasGaussBound_isotropicGaussianPDF one_pos
  have hMR := hasGaussBound_isotropicGaussianPDF hR
  have hG := hasGaussBound_avgGaussian hR
  have hc1 := hasGaussBound_const_mul (1 - p) hM1
  have hcR := hasGaussBound_const_mul p hMR
  have hf := hasGaussBound_twoTempMixture p hR
  have hhalf1 := hasGaussBound_const_mul (1 / 2 : ℝ) hM1
  have hhalfR := hasGaussBound_const_mul (1 / 2 : ℝ) hMR
  have hA : collisionProfile R = fun x ↦ avgGaussian R x -
      ((1 / 2 : ℝ) * isotropicGaussianPDF 1 x + (1 / 2 : ℝ) * isotropicGaussianPDF R x) :=
    funext fun x ↦ by rw [collisionProfile_apply]; ring
  have hf_eq : twoTempMixture p R = fun x ↦ (1 - p) * isotropicGaussianPDF 1 x +
      p * isotropicGaussianPDF R x := funext (twoTempMixture_apply p R)
  rw [hA, kacGain_sub_left hG (hasGaussBound_add hhalf1 hhalfR) hf v,
    kacGain_add_left hhalf1 hhalfR hf v, hf_eq,
    kacGain_add_right hG hc1 hcR v, kacGain_add_right hhalf1 hc1 hcR v,
    kacGain_add_right hhalfR hc1 hcR v]
  simp only [kacGain_const_mul_left, kacGain_const_mul_right,
    kacGain_isotropicGaussianPDF_self one_pos, kacGain_isotropicGaussianPDF_self hR,
    ← avgGaussian_eq_kacGain hR, ← avgGaussian_eq_kacGain_comm hR,
    ← secondGain1_apply, ← secondGainR_apply]
  ring

theorem continuous_piMix (p : ℝ) {R : ℝ} (hR : 0 < R) : Continuous (piMix p R) := by
  rw [show piMix p R = fun v ↦ 2 * (1 - p) * secondGain1 R v + 2 * p * secondGainR R v -
      (1 - p) * isotropicGaussianPDF 1 v - p * isotropicGaussianPDF R v - avgGaussian R v from
    funext (piMix_eq p hR)]
  exact (((((continuous_const.mul (continuous_secondGain1 hR)).add
    (continuous_const.mul (continuous_secondGainR hR))).sub
    (continuous_const.mul (contDiff_isotropicGaussianPDF 1 (k := 0)).continuous)).sub
    (continuous_const.mul (contDiff_isotropicGaussianPDF R (k := 0)).continuous)).sub
    (continuous_avgGaussian hR))

theorem integrable_collisionProfile_mul_psiMix {p R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hR : 1 ≤ R) : Integrable (fun v : ℝ ↦ collisionProfile R v * psiMix p R v) volume :=
  integrable_mul_psiMix (integrable_collisionProfile (zero_lt_one.trans_le hR)) hp0 hp1 hR

theorem integrable_piMix_mul_psiMix {p R : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 1 ≤ R) :
    Integrable (fun v : ℝ ↦ piMix p R v * psiMix p R v) volume :=
  integrable_mul_psiMix (integrable_piMix p (zero_lt_one.trans_le hR)) hp0 hp1 hR

private theorem integrable_kacProd_slice {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁ volume)
    (hg₂ : Integrable g₂ volume) (θ : ℝ) :
    Integrable (fun q : ℝ × ℝ ↦ |g₁ (kacVel' q.1 q.2 θ) * g₂ (kacVelStar' q.1 q.2 θ)|)
      (volume.prod volume) ∧
      ∫ q : ℝ × ℝ, |g₁ (kacVel' q.1 q.2 θ) * g₂ (kacVelStar' q.1 q.2 θ)| ∂(volume.prod volume) =
        (∫ v : ℝ, |g₁ v|) * ∫ v : ℝ, |g₂ v| := by
  have hp : Integrable (fun q : ℝ × ℝ ↦ |g₁ q.1 * g₂ q.2|) volume :=
    (hg₁.norm.mul_prod hg₂.norm).congr (ae_of_all _ fun q ↦ by
      simp only [Real.norm_eq_abs, ← abs_mul])
  have hcomp : Integrable (fun q : ℝ × ℝ ↦
      |g₁ (kacVel' q.1 q.2 θ) * g₂ (kacVelStar' q.1 q.2 θ)|) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (((measurePreserving_kacRot θ).integrable_comp_emb (kacRotEquiv_measEmb θ)).mpr
      hp).congr (ae_of_all _ fun q ↦ by simp only [Function.comp_def, kacRotEquiv_apply])
  refine ⟨hcomp, ?_⟩
  rw [← Measure.volume_eq_prod]
  calc (∫ q : ℝ × ℝ, |g₁ (kacVel' q.1 q.2 θ) * g₂ (kacVelStar' q.1 q.2 θ)|)
      = ∫ q : ℝ × ℝ, (fun q : ℝ × ℝ ↦ |g₁ q.1| * |g₂ q.2|) (kacRotEquiv θ q) := by
          congr 1; ext q; simp only [kacRotEquiv_apply, abs_mul]
    _ = ∫ q : ℝ × ℝ, |g₁ q.1| * |g₂ q.2| :=
          (measurePreserving_kacRot θ).integral_comp (kacRotEquiv_measEmb θ)
            (fun q : ℝ × ℝ ↦ |g₁ q.1| * |g₂ q.2|)
    _ = (∫ v : ℝ, |g₁ v|) * ∫ v : ℝ, |g₂ v| := by
          rw [Measure.volume_eq_prod, integral_prod_mul (fun v ↦ |g₁ v|) (fun vStar ↦ |g₂ vStar|)]

private theorem integral_kacGain_mul_eq {g₁ g₂ φ : ℝ → ℝ} {C : ℝ}
    (hg₁_c : Continuous g₁) (hg₁_i : Integrable g₁ volume)
    (hg₂_c : Continuous g₂) (hg₂_i : Integrable g₂ volume)
    (hφ_c : Continuous φ) (hφ_b : ∀ v : ℝ, |φ v| ≤ C) :
    ∫ v : ℝ, kacGain g₁ g₂ v * φ v = angularAvg fun θ ↦
      ∫ q : ℝ × ℝ, g₁ (kacVel' q.1 q.2 θ) * g₂ (kacVelStar' q.1 q.2 θ) * φ q.1 := by
  have : IsFiniteMeasure μθ := finite_μθ
  let Φ (θ : ℝ) (q : ℝ × ℝ) : ℝ :=
    g₁ (kacVel' q.1 q.2 θ) * g₂ (kacVelStar' q.1 q.2 θ) * φ q.1
  let B (z : ℝ × ℝ × ℝ) : ℝ :=
    C * |g₁ (kacVel' z.2.1 z.2.2 z.1) * g₂ (kacVelStar' z.2.1 z.2.2 z.1)|
  have hc_vel' : Continuous (fun z : ℝ × ℝ × ℝ ↦ kacVel' z.2.1 z.2.2 z.1) := by
    simp_rw [kacVel'_apply]; fun_prop
  have hc_velStar' : Continuous (fun z : ℝ × ℝ × ℝ ↦ kacVelStar' z.2.1 z.2.2 z.1) := by
    simp_rw [kacVelStar'_apply]; fun_prop
  have hΦ_cont : Continuous (fun z : ℝ × ℝ × ℝ ↦ Φ z.1 z.2) :=
    ((hg₁_c.comp hc_vel').mul (hg₂_c.comp hc_velStar')).mul
      (hφ_c.comp (continuous_fst.comp continuous_snd))
  have hB_cont : Continuous B :=
    continuous_const.mul ((hg₁_c.comp hc_vel').mul (hg₂_c.comp hc_velStar')).abs
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ_b 0)
  have hB_int : Integrable B (μθ.prod (volume.prod volume)) := by
    refine (integrable_prod_iff hB_cont.aestronglyMeasurable).mpr ?_
    refine ⟨ae_of_all _ fun θ ↦ (integrable_kacProd_slice hg₁_i hg₂_i θ).1.const_mul C, ?_⟩
    refine (integrable_const (C * ((∫ v : ℝ, |g₁ v|) * ∫ v : ℝ, |g₂ v|))).congr
      (ae_of_all _ fun θ ↦ ?_)
    simp_rw [B, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (abs_nonneg _)),
      integral_const_mul]
    rw [(integrable_kacProd_slice hg₁_i hg₂_i θ).2]
  have hΦ_int : Integrable (fun z : ℝ × ℝ × ℝ ↦ Φ z.1 z.2) (μθ.prod (volume.prod volume)) :=
    hB_int.mono' hΦ_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; dsimp only [Φ, B]
      rw [abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hφ_b z.2.1) (abs_nonneg _))
  have hΦ_assoc := ((measurePreserving_prodAssoc μθ volume volume).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hΦ_int
  let F (θ v : ℝ) : ℝ := ∫ vStar : ℝ, Φ θ (v, vStar)
  have hF_int : Integrable (Function.uncurry F) (μθ.prod volume) := hΦ_assoc.integral_prod_left
  have hrew (v : ℝ) : kacGain g₁ g₂ v * φ v = angularAvg fun θ ↦ F θ v := by
    rw [kacGain_apply, mul_comm, ← angularAvg_const_mul]
    exact angularAvg_congr fun θ _ ↦ by
      simp_rw [F, Φ, mul_comm (φ v), ← integral_mul_const]
  simp_rw [hrew]
  rw [(integral_angularAvg_swap hF_int).2]
  refine angularAvg_congr fun θ _ ↦ ?_
  have hslice_int : Integrable (Φ θ) (volume.prod volume) :=
    ((integrable_kacProd_slice hg₁_i hg₂_i θ).1.const_mul C).mono'
      (hΦ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Φ]; rw [abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hφ_b q.1) (abs_nonneg _))
  rw [Measure.volume_eq_prod, integral_prod _ hslice_int]

private theorem collisionProfile_mul_kacLOp_integrable_and_eq {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ R) :
    Integrable (fun v : ℝ ↦ collisionProfile R v * kacLOp (twoTempMixture p R) v) volume ∧
      ∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v =
        (∫ v : ℝ, collisionProfile R v * psiMix p R v) - ∫ v : ℝ, piMix p R v * psiMix p R v := by
  have : IsFiniteMeasure μθ := finite_μθ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let A := collisionProfile R; let f := twoTempMixture p R; let ψ := psiMix p R
  let C : ℝ := Real.log (1 + mixRatio p * Real.sqrt R)
  have hA_c := continuous_collisionProfile hR0
  have hf_c := (contDiff_twoTempMixture p R (k := 0)).continuous
  have hA_int := integrable_collisionProfile hR0; have hf_int := integrable_twoTempMixture p R
  have hψ_c := continuous_psiMix hp0 hp1.le R
  have hψ_b : ∀ v, |ψ v| ≤ C := abs_psiMix_le hp0 hp1.le hR
  let H₁ (z : (ℝ × ℝ) × ℝ) := A z.1.2 * f z.2 * ψ z.1.2
  let H₂ (z : (ℝ × ℝ) × ℝ) := A z.1.2 * f z.2 * ψ z.2
  let H₃ (z : (ℝ × ℝ) × ℝ) := A z.1.2 * f z.2 * ψ (kacVel' z.1.2 z.2 z.1.1)
  let H₄ (z : (ℝ × ℝ) × ℝ) := A z.1.2 * f z.2 * ψ (kacVelStar' z.1.2 z.2 z.1.1)
  have hprod_bd : Integrable (fun z : (ℝ × ℝ) × ℝ ↦ (C * |A z.1.2|) * |f z.2|)
      ((μθ.prod volume).prod volume) :=
    ((hA_int.norm.const_mul C).comp_snd μθ).mul_prod hf_int.norm
  have hH_int {φ : (ℝ × ℝ) × ℝ → ℝ} (hc : Continuous φ) (hb : ∀ z, |φ z| ≤ C) :
      Integrable (fun z ↦ A z.1.2 * f z.2 * φ z) ((μθ.prod volume).prod volume) :=
    hprod_bd.mono'
      (((hA_c.comp (continuous_snd.comp continuous_fst)).mul (hf_c.comp continuous_snd)).mul
        hc).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |A z.1.2| * |f z.2| * |φ z| ≤ |A z.1.2| * |f z.2| * C :=
              mul_le_mul_of_nonneg_left (hb z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = C * |A z.1.2| * |f z.2| := by ring)
  have hc_vel' : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ kacVel' z.1.2 z.2 z.1.1) := by
    simp_rw [kacVel'_apply]; fun_prop
  have hc_velStar' : Continuous (fun z : (ℝ × ℝ) × ℝ ↦ kacVelStar' z.1.2 z.2 z.1.1) := by
    simp_rw [kacVelStar'_apply]; fun_prop
  have hH₁ := hH_int (hψ_c.comp (continuous_snd.comp continuous_fst)) fun z ↦ hψ_b z.1.2
  have hH₂ := hH_int (hψ_c.comp continuous_snd) fun z ↦ hψ_b z.2
  have hH₃ := hH_int (hψ_c.comp hc_vel') fun z ↦ hψ_b _
  have hH₄ := hH_int (hψ_c.comp hc_velStar') fun z ↦ hψ_b _
  let K (z : (ℝ × ℝ) × ℝ) := H₁ z + H₂ z - H₃ z - H₄ z
  have hK : Integrable K ((μθ.prod volume).prod volume) := ((hH₁.add hH₂).sub hH₃).sub hH₄
  let F (θ v : ℝ) := ∫ vStar : ℝ, K ((θ, v), vStar)
  have hF_rew (v : ℝ) : A v * kacLOp f v = angularAvg fun θ ↦ F θ v := by
    rw [kacLOp_twoTempMixture_eq hp0 hp1 hR0 v, ← angularAvg_const_mul]
    refine angularAvg_congr fun θ _ ↦ ?_
    rw [← integral_const_mul]; congr 1; ext vStar
    dsimp only [K, H₁, H₂, H₃, H₄]; ring
  have hF_int : Integrable (Function.uncurry F) (μθ.prod volume) := hK.integral_prod_left
  have hswap := integral_angularAvg_swap hF_int
  refine ⟨hswap.1.congr (ae_of_all _ fun v ↦ (hF_rew v).symm), ?_⟩
  change (∫ v : ℝ, A v * kacLOp f v) = _; simp_rw [hF_rew]; rw [hswap.2]
  have hS_int (θ : ℝ) {φ : ℝ × ℝ → ℝ} (hc : Continuous φ) (hb : ∀ p, |φ p| ≤ C) :
      Integrable (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * φ p) (volume.prod volume) :=
    (((hA_int.norm.const_mul C).mul_prod hf_int.norm)).mono'
      (((hA_c.comp continuous_fst).mul (hf_c.comp continuous_snd)).mul hc).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |A p.1| * |f p.2| * |φ p| ≤ |A p.1| * |f p.2| * C :=
              mul_le_mul_of_nonneg_left (hb p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = C * |A p.1| * |f p.2| := by ring)
  have hS₁ : Integrable (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * ψ p.1) (volume.prod volume) :=
    hS_int 0 (hψ_c.comp continuous_fst) fun p ↦ hψ_b p.1
  have hS₂ : Integrable (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * ψ p.2) (volume.prod volume) :=
    hS_int 0 (hψ_c.comp continuous_snd) fun p ↦ hψ_b p.2
  have hS₃ (θ : ℝ) :
      Integrable (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ)) (volume.prod volume) :=
    hS_int θ (hψ_c.comp (by simp_rw [kacVel'_apply]; fun_prop :
      Continuous (fun p : ℝ × ℝ ↦ kacVel' p.1 p.2 θ))) fun p ↦ hψ_b _
  have hS₄ (θ : ℝ) : Integrable (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ))
      (volume.prod volume) :=
    hS_int θ (hψ_c.comp (by simp_rw [kacVelStar'_apply]; fun_prop :
      Continuous (fun p : ℝ × ℝ ↦ kacVelStar' p.1 p.2 θ))) fun p ↦ hψ_b _
  have hsplit (θ : ℝ) : (∫ v : ℝ, F θ v) = (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ p.1) +
      (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ p.2) -
      (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ)) -
      (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ)) := by
    have hS₁₂ : Integrable (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * ψ p.1 + A p.1 * f p.2 * ψ p.2)
        (volume.prod volume) := hS₁.add hS₂
    have hS₁₂₃ : Integrable (fun p : ℝ × ℝ ↦
        A p.1 * f p.2 * ψ p.1 + A p.1 * f p.2 * ψ p.2 - A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ))
        (volume.prod volume) := hS₁₂.sub (hS₃ θ)
    have hKθ : Integrable (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * ψ p.1 + A p.1 * f p.2 * ψ p.2 -
        A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ) - A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ))
        (volume.prod volume) := hS₁₂₃.sub (hS₄ θ)
    have hFθ : (∫ v : ℝ, F θ v) = ∫ p : ℝ × ℝ,
        (A p.1 * f p.2 * ψ p.1 + A p.1 * f p.2 * ψ p.2 -
          A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ) - A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ)) := by
      rw [Measure.volume_eq_prod, ← integral_prod _ hKθ]
    rw [hFθ, Measure.volume_eq_prod, integral_sub hS₁₂₃ (hS₄ θ), integral_sub hS₁₂ (hS₃ θ),
      integral_add hS₁ hS₂, ← Measure.volume_eq_prod]
  have hI₁ : (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ p.1) = ∫ v : ℝ, A v * ψ v := by
    simp_rw [show ∀ p : ℝ × ℝ, A p.1 * f p.2 * ψ p.1 = (A p.1 * ψ p.1) * f p.2 from
      fun p ↦ by ring]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun v ↦ A v * ψ v) f,
      integral_twoTempMixture p R hR0, mul_one]
  have hI₂ : (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ p.2) = 0 := by
    simp_rw [show ∀ p : ℝ × ℝ, A p.1 * f p.2 * ψ p.2 = A p.1 * (f p.2 * ψ p.2) from
      fun p ↦ by ring]
    rw [Measure.volume_eq_prod, integral_prod_mul A (fun vStar ↦ f vStar * ψ vStar),
      integral_collisionProfile hR0, zero_mul]
  have hS₃_cont : Continuous (fun θ ↦ ∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ)) :=
    continuous_of_dominated (fun θ ↦ (hS₃ θ).aestronglyMeasurable)
      (fun θ ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |A p.1| * |f p.2| * |ψ (kacVel' p.1 p.2 θ)| ≤ |A p.1| * |f p.2| * C :=
              mul_le_mul_of_nonneg_left (hψ_b _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = C * |A p.1| * |f p.2| := by ring)
      ((hA_int.norm.const_mul C).mul_prod hf_int.norm)
      (ae_of_all _ fun p ↦ by
        simp_rw [kacVel'_apply]
        exact continuous_const.mul (hψ_c.comp ((continuous_const.mul Real.continuous_cos).sub
          (continuous_const.mul Real.continuous_sin))))
  have hS₄_cont : Continuous
      (fun θ ↦ ∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ)) :=
    continuous_of_dominated (fun θ ↦ (hS₄ θ).aestronglyMeasurable)
      (fun θ ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |A p.1| * |f p.2| * |ψ (kacVelStar' p.1 p.2 θ)| ≤ |A p.1| * |f p.2| * C :=
              mul_le_mul_of_nonneg_left (hψ_b _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = C * |A p.1| * |f p.2| := by ring)
      ((hA_int.norm.const_mul C).mul_prod hf_int.norm)
      (ae_of_all _ fun p ↦ by
        simp_rw [kacVelStar'_apply]
        exact continuous_const.mul (hψ_c.comp ((continuous_const.mul Real.continuous_sin).add
          (continuous_const.mul Real.continuous_cos))))
  have hI₃ : angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ)) =
      ∫ v : ℝ, kacGain A f v * ψ v := by
    have hrot (θ : ℝ) : (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ)) =
        ∫ q : ℝ × ℝ, A (kacVel' q.1 q.2 (-θ)) * f (kacVelStar' q.1 q.2 (-θ)) * ψ q.1 := by
      have hmp := (measurePreserving_kacRot (-θ)).integral_comp (kacRotEquiv_measEmb (-θ))
        (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * ψ (kacVel' p.1 p.2 θ))
      rw [← hmp]
      congr 1; ext q
      have hinv := kacVel'_inv_comp q.1 q.2 (-θ)
      rw [neg_neg] at hinv
      rw [kacRotEquiv_apply, hinv]
    simp_rw [hrot]
    have hper : Function.Periodic (fun θ : ℝ ↦
        ∫ q : ℝ × ℝ, A (kacVel' q.1 q.2 θ) * f (kacVelStar' q.1 q.2 θ) * ψ q.1) (2 * π) :=
      fun θ ↦ by dsimp only; congr 1; ext q; rw [kacVel'_periodic, kacVelStar'_periodic]
    rw [angularAvg_neg_theta hper, ← integral_kacGain_mul_eq hA_c hA_int hf_c hf_int hψ_c hψ_b]
  have hI₄ : angularAvg (fun θ ↦ ∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ)) =
      ∫ v : ℝ, kacGain f A v * ψ v := by
    have hrot (θ : ℝ) : (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ)) =
        ∫ q : ℝ × ℝ, f (kacVel' q.1 q.2 θ) * A (kacVelStar' q.1 q.2 θ) * ψ q.1 := by
      have h1 : (∫ p : ℝ × ℝ, A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ)) =
          ∫ q : ℝ × ℝ, A (kacVel' q.1 q.2 (-θ)) * f (kacVelStar' q.1 q.2 (-θ)) * ψ q.2 := by
        have hmp := (measurePreserving_kacRot (-θ)).integral_comp (kacRotEquiv_measEmb (-θ))
          (fun p : ℝ × ℝ ↦ A p.1 * f p.2 * ψ (kacVelStar' p.1 p.2 θ))
        rw [← hmp]
        congr 1; ext q
        have hinv := kacVelStar'_inv_comp q.1 q.2 (-θ)
        rw [neg_neg] at hinv
        rw [kacRotEquiv_apply, hinv]
      have h2 := (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding
        (fun q : ℝ × ℝ ↦ A (kacVel' q.1 q.2 (-θ)) * f (kacVelStar' q.1 q.2 (-θ)) * ψ q.2)
      rw [← Measure.volume_eq_prod] at h2
      rw [h1, ← h2]
      congr 1; ext q
      have hk1 : kacVel' q.2 q.1 (-θ) = kacVelStar' q.1 q.2 θ := by
        simp only [kacVel'_apply, kacVelStar'_apply, Real.cos_neg, Real.sin_neg]; ring
      have hk2 : kacVelStar' q.2 q.1 (-θ) = kacVel' q.1 q.2 θ := by
        simp only [kacVel'_apply, kacVelStar'_apply, Real.cos_neg, Real.sin_neg]; ring
      change A (kacVel' q.2 q.1 (-θ)) * f (kacVelStar' q.2 q.1 (-θ)) * ψ q.1 = _
      rw [hk1, hk2, mul_comm (A (kacVelStar' q.1 q.2 θ))]
    simp_rw [hrot]
    rw [← integral_kacGain_mul_eq hf_c hf_int hA_c hA_int hψ_c hψ_b]
  simp_rw [hsplit]
  rw [angularAvg_sub ((intervalIntegrable_const.add intervalIntegrable_const).sub
      (hS₃_cont.intervalIntegrable 0 (2 * π))) (hS₄_cont.intervalIntegrable 0 (2 * π)),
    angularAvg_sub (intervalIntegrable_const.add intervalIntegrable_const)
      (hS₃_cont.intervalIntegrable 0 (2 * π)),
    angularAvg_add intervalIntegrable_const intervalIntegrable_const,
    angularAvg_const, angularAvg_const, hI₁, hI₂, hI₃, hI₄]
  have hint_Af : Integrable (fun v : ℝ ↦ kacGain A f v * ψ v) volume :=
    integrable_mul_psiMix (integrable_kacGain hA_int hf_int) hp0 hp1.le hR
  have hint_fA : Integrable (fun v : ℝ ↦ kacGain f A v * ψ v) volume :=
    integrable_mul_psiMix (integrable_kacGain hf_int hA_int) hp0 hp1.le hR
  have hpi_eq : (fun v : ℝ ↦ piMix p R v * ψ v) =
      fun v ↦ kacGain A f v * ψ v + kacGain f A v * ψ v := funext fun v ↦ by
    rw [piMix_apply]; ring
  rw [hpi_eq, integral_add hint_Af hint_fA]
  dsimp only [A, f, ψ]
  ring

theorem integrable_collisionProfile_mul_kacLOp {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ R) :
    Integrable (fun v : ℝ ↦ collisionProfile R v * kacLOp (twoTempMixture p R) v) volume :=
  (collisionProfile_mul_kacLOp_integrable_and_eq hp0 hp1 hR).1

/-- Linear reduction identity (`lem:linear-reduction`, `eq:AL`):
$\int_{\mathbb{R}} A_R L_R\,dv =
\int_{\mathbb{R}} A_R \psi_R\,dv - \int_{\mathbb{R}} \Pi_R \psi_R\,dv$. -/
theorem integral_collisionProfile_mul_kacLOp {p R : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 1 ≤ R) :
    ∫ v : ℝ, collisionProfile R v * kacLOp (twoTempMixture p R) v =
      (∫ v : ℝ, collisionProfile R v * psiMix p R v) -
        ∫ v : ℝ, piMix p R v * psiMix p R v :=
  (collisionProfile_mul_kacLOp_integrable_and_eq hp0 hp1 hR).2

end Papers.arxiv_2609_06290
