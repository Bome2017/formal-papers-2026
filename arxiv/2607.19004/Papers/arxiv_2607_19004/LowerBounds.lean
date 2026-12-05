module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anming Gu, Kevin Tian, Hubert Yang, Yusong
   Zhu, "The Tractability Landscape of Sampling with Inexact Scores", arXiv:2607.19004 (v1),
   https://arxiv.org/abs/2607.19004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2607_19004.ScoreConstruction

import PaperLib.Probability.GaussianTail.TaylorBounds
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Lower Bounds for Sampling with Inexact Score Oracles

This module formalizes Section 2 (*Lower Bounds*, `\label{sec:proof}`) of
*The Tractability Landscape of Sampling with Inexact Scores* (`arXiv:2607.19004v1`):

1. **Gaussian tail upper bound $Q(1) < 1 / 6$ and total variation separation $> 2 / 3$**:
   - `gaussianQ_one_lt_one_div_six`: $Q(1) < 1 / 6$, proved via the degree-$7$ even Taylor lower
     bound $\int_0^1 e^{-u^2 / 2}\,\mathrm{d}u \ge 479 / 560$ and
     $(\sqrt{2\pi})^{-1} > 0.3989422804$.
   - `two_div_three_lt_totalVariation_gaussianReal_one` and
     `two_div_three_lt_totalVariation_multivariateGaussian_one`: for every $R \ge 2$,
     $\mathsf{TV}(\mathcal{N}(0, 1), \mathcal{N}(R, 1)) > 2 / 3$ and
     $\mathsf{TV}(\mathcal{N}(\mathbf{0}, I_d), \mathcal{N}(R \mathbf{e}_0, I_d)) > 2 / 3$.
2. **Radius choice (`\label{eq:bound_eps}`) and simultaneous MGF error bounds**:
   - `exists_radius_bound_eps`: constructive existence of $R > 2$ satisfying equation (1)
     (`\label{eq:bound_eps}`) whenever either $\beta \in (0, 2)$ and $r > 0$, or $\beta = 2$ and
     $0 < r < 1 / 18$.
   - `satisfiesMGFError_approxScore1D_zero`, `satisfiesMGFError_approxScore1D_shift`,
     `satisfiesMGFError_approxScore_zero`, `satisfiesMGFError_approxScore_shift`: proof via
     Gordon's Gaussian tail inequality $Q(R / 3) \le \frac{3}{R \sqrt{2\pi}} e^{-R^2 / 18}$ that
     $(s_R, \pi_{1,\varepsilon})$ and $(s_R, \pi_{2,\varepsilon})$ both satisfy
     $\varepsilon$-$(\beta, r)$-MGF error.
3. **Main results of the paper**:
   - **Proposition 1 (`\label{prop:main_full}`)**: `prop_main_full_1d` and `prop_main_full`,
   - **Corollary 1 (`\label{cor:small_r}`)**: `cor_small_r_1d` and `cor_small_r`,
   - **Theorem 2 (`\label{thm:main_full}`)** & **Theorem 1 (`\label{thm:main}`)**:
     `thm_main_full_mgf`, `thm_main_full_lp`, `thm_main_full`, and `thm_main`,
   - **Remark 1 (Section 2, lines 405–411)**: `remark_radius_sqrt_log`,
     `remark_pointwise_sq_sum_ge`, `remark_l2_error_sum_ge`,
     `remark_one_sub_totalVariation_pos`, and `remark_no_fixed_radius_vanishing_l2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19004

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-! ### Gaussian tail inequalities and total variation separation $> 2 / 3$ -/

section GaussianTailAndTV

/-- Standard normal upper tail bound $Q(1) < 1 / 6$: since
$\int_0^1 e^{-u^2 / 2}\,\mathrm{d}u \ge \mathrm{gaussianTailTaylorPoly}_4(1) = 479 / 560$ and
$(\sqrt{2\pi})^{-1} > 0.3989422804$, we have
$Q(1) = \frac{1}{2} - (\sqrt{2\pi})^{-1} \int_0^1 e^{-u^2 / 2}\,\mathrm{d}u < \frac{1}{2} -
\frac{1}{3} = \frac{1}{6}$. -/
theorem gaussianQ_one_lt_one_div_six : gaussianQ 1 < 1 / 6 := by
  have htaylor : Real.gaussianTailTaylorPoly (2 * 2) 1 ≤
      ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) :=
    Real.gaussianTailTaylorPoly_even_le_integral 2 zero_le_one
  have hpoly : Real.gaussianTailTaylorPoly (2 * 2) 1 = 479 / 560 := by
    rw [show (2 * 2 : ℕ) = 4 by rfl, Real.gaussianTailTaylorPoly_succ,
      Real.gaussianTailTaylorPoly_succ, Real.gaussianTailTaylorPoly_succ,
      Real.gaussianTailTaylorPoly_succ, Real.gaussianTailTaylorPoly_zero]
    have hf0 : (0 : ℕ).factorial = 1 := rfl
    have hf1 : (1 : ℕ).factorial = 1 := rfl
    have hf2 : (2 : ℕ).factorial = 2 := rfl
    have hf3 : (3 : ℕ).factorial = 6 := rfl
    norm_num [hf0, hf1, hf2, hf3]
  rw [hpoly] at htaylor
  have hmul : (1 / 3 : ℝ) <
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) := by
    calc (1 / 3 : ℝ) < 0.3989422804 * (479 / 560) := by norm_num
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..1, Real.exp (-u ^ 2 / 2) :=
        mul_le_mul Real.inv_sqrt_two_pi_gt.le htaylor (by norm_num) (by positivity)
  rw [gaussianQ_eq_half_sub_intervalIntegral 1]; linarith

/-- For $x > 0$, the standard Gaussian tail satisfies the classical upper bound
$Q(x) \le \frac{1}{x \sqrt{2\pi}} e^{-x^2 / 2}$ (Proposition 2.1.2 of Vershynin, used in Section 2,
line 348). -/
theorem gaussianQ_le_inv_mul_inv_sqrt_two_pi_mul_exp {x : ℝ} (hx : 0 < x) :
    gaussianQ x ≤ x⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  have hlt := mul_gaussianQ_lt_gaussianPDFReal x
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring] at hlt
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hx]; exact hlt.le

/-- Scaled form of the Gaussian tail bound at $x = R / 3$ for $R > 0$:
$Q(R / 3) \le \frac{3}{R \sqrt{2\pi}} \exp(-R^2 / 18)$ (Section 2, line 347). -/
theorem gaussianQ_div_three_le {R : ℝ} (hR : 0 < R) :
    gaussianQ (R / 3) ≤ 3 / (R * Real.sqrt (2 * Real.pi)) * Real.exp (-R ^ 2 / 18) := by
  have h := gaussianQ_le_inv_mul_inv_sqrt_two_pi_mul_exp (div_pos hR (by norm_num : (0 : ℝ) < 3))
  exact h.trans_eq (by rw [inv_div, show -(R / 3) ^ 2 / 2 = -R ^ 2 / 18 by ring]; ring)

/-- Under $\mathcal{N}(R, 1)$, the lower tail probability of $(-\infty, 2R / 3)$ is at most
$Q(R / 3)$. -/
theorem measureReal_Iio_two_mul_div_three_gaussianReal_le {R : ℝ} :
    (gaussianReal R 1).real (Set.Iio (2 * R / 3)) ≤ gaussianQ (R / 3) := by
  calc (gaussianReal R 1).real (Set.Iio (2 * R / 3))
      ≤ (gaussianReal R 1).real (Set.Iic (2 * R / 3)) := measureReal_mono Set.Iio_subset_Iic_self
    _ = cdf (gaussianReal R 1) (2 * R / 3) := (cdf_eq_real (gaussianReal R 1) (2 * R / 3)).symm
    _ = cdf (gaussianReal 0 1) (-(R / 3)) := by
        rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one R one_ne_zero (2 * R / 3)]
        simp only [NNReal.coe_one, Real.sqrt_one, div_one]; congr 1; ring
    _ = gaussianQ (R / 3) := (gaussianQ_eq_cdf_neg (R / 3)).symm

/-- For every $R \ge 2$, the total variation distance between $\mathcal{N}(0, 1)$ and
$\mathcal{N}(R, 1)$ on $\mathbb{R}$ is strictly greater than $2 / 3$ (Proposition 1, Section 2,
line 309 & line 326). -/
theorem two_div_three_lt_totalVariation_gaussianReal_one {R : ℝ} (hR : 2 ≤ R) :
    2 / 3 < totalVariation (gaussianReal 0 1) (gaussianReal R 1) := by
  have h1 : (gaussianReal 0 1).real (Set.Iic (R / 2)) = 1 - gaussianQ (R / 2) := by
    rw [← cdf_eq_real, gaussianQ_eq_one_sub_cdf]; ring
  have h2 : (gaussianReal R 1).real (Set.Iic (R / 2)) = gaussianQ (R / 2) := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one R one_ne_zero (R / 2),
      gaussianQ_eq_cdf_neg]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one]; congr 1; ring
  have hQ_le : gaussianQ (R / 2) ≤ gaussianQ 1 := antitone_gaussianQ (by linarith)
  have hQ_lt : gaussianQ 1 < 1 / 6 := gaussianQ_one_lt_one_div_six
  have htv := measureReal_sub_le_totalVariation (gaussianReal 0 1) (gaussianReal R 1)
    (s := Set.Iic (R / 2)) measurableSet_Iic
  linarith

/-- First-coordinate projection `(fun x ↦ x 0)` is measure-preserving from
`multivariateGaussian m 1` on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) to `gaussianReal (m 0) 1`.
-/
theorem measurePreserving_eval_zero_multivariateGaussian_one {d : ℕ} [NeZero d]
    (m : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x 0)
      (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) (gaussianReal (m 0) 1) := by
  simpa using measurePreserving_eval_multivariateGaussian
    (μ := m) (S := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosDef.one.posSemidef (i := (0 : Fin d))

/-- For every $d \ge 1$ (`[NeZero d]`) and $R \ge 2$, the total variation distance between
$\mathcal{N}(\mathbf{0}, I_d)$ and $\mathcal{N}(R \mathbf{e}_0, I_d)$ on
`EuclideanSpace ℝ (Fin d)` is strictly greater than $2 / 3$ (Proposition 1, Section 2, line 309). -/
theorem two_div_three_lt_totalVariation_multivariateGaussian_one {d : ℕ} [NeZero d]
    {R : ℝ} (hR : 2 ≤ R) :
    2 / 3 < totalVariation
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
      (multivariateGaussian (shiftMean R) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let p0 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x 0
  have hp0 : Measurable p0 := (EuclideanSpace.proj (0 : Fin d)).continuous.measurable
  have hmp0 := measurePreserving_eval_zero_multivariateGaussian_one (d := d) 0
  have hmpR := measurePreserving_eval_zero_multivariateGaussian_one (d := d) (shiftMean R)
  simp only [PiLp.zero_apply, shiftMean_apply_zero] at hmp0 hmpR
  let S : Set (EuclideanSpace ℝ (Fin d)) := p0 ⁻¹' Set.Iic (R / 2)
  have hS : MeasurableSet S := measurableSet_Iic.preimage hp0
  have hm0 : (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).real S =
      (gaussianReal 0 1).real (Set.Iic (R / 2)) := by
    rw [Measure.real, Measure.real, hmp0.measure_preimage measurableSet_Iic.nullMeasurableSet]
  have hmR : (multivariateGaussian (shiftMean R) (1 : Matrix (Fin d) (Fin d) ℝ)).real S =
      (gaussianReal R 1).real (Set.Iic (R / 2)) := by
    rw [Measure.real, Measure.real, hmpR.measure_preimage measurableSet_Iic.nullMeasurableSet]
  have h1 : (gaussianReal 0 1).real (Set.Iic (R / 2)) = 1 - gaussianQ (R / 2) := by
    rw [← cdf_eq_real, gaussianQ_eq_one_sub_cdf]; ring
  have h2 : (gaussianReal R 1).real (Set.Iic (R / 2)) = gaussianQ (R / 2) := by
    rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one R one_ne_zero (R / 2),
      gaussianQ_eq_cdf_neg]
    simp only [NNReal.coe_one, Real.sqrt_one, div_one]
    congr 1; ring
  have hQ_le : gaussianQ (R / 2) ≤ gaussianQ 1 := antitone_gaussianQ (by linarith)
  have hQ_lt : gaussianQ 1 < 1 / 6 := gaussianQ_one_lt_one_div_six
  have htv := measureReal_sub_le_totalVariation
    (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))
    (multivariateGaussian (shiftMean R) (1 : Matrix (Fin d) (Fin d) ℝ)) hS
  linarith

end GaussianTailAndTV

/-! ### Constructive radius choice for equation (1) (`\label{eq:bound_eps}`) and MGF error bounds -/

section RadiusAndMGFBound

/-- The left-hand side of equation (1) (`\label{eq:bound_eps}`, Section 2, line 324):
$\left(\frac{1}{r} \log\left(1 + \frac{3}{R \sqrt{2\pi}} \exp\left(-\frac{R^2}{18} +
r R^\beta\right)\right)\right)^{1 / \beta}$. -/
def mgfErrorUpperBound (β r R : ℝ) : ℝ :=
  ((1 / r) * Real.log (1 + 3 / (R * Real.sqrt (2 * Real.pi)) *
    Real.exp (-R ^ 2 / 18 + r * R ^ β))) ^ (1 / β)

/-- Definitional expansion of `mgfErrorUpperBound`. -/
theorem mgfErrorUpperBound_def (β r R : ℝ) :
    mgfErrorUpperBound β r R =
      ((1 / r) * Real.log (1 + 3 / (R * Real.sqrt (2 * Real.pi)) *
        Real.exp (-R ^ 2 / 18 + r * R ^ β))) ^ (1 / β) := by rfl

/-- If $R \ge 3$, $\beta > 0$, $r > 0$, $\varepsilon > 0$, and
$-R^2 / 18 + r R^\beta \le \log(r \varepsilon^\beta)$, then `mgfErrorUpperBound β r R ≤ ε`
(equation (1), `\label{eq:bound_eps}`). -/
theorem mgfErrorUpperBound_le_of_exponent_le {β r R ε : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hR : 3 ≤ R) (hε : 0 < ε) (hexp : -R ^ 2 / 18 + r * R ^ β ≤ Real.log (r * ε ^ β)) :
    mgfErrorUpperBound β r R ≤ ε := by
  have hre_pos : 0 < r * ε ^ β := mul_pos hr (Real.rpow_pos_of_pos hε β)
  have hexp_le : Real.exp (-R ^ 2 / 18 + r * R ^ β) ≤ r * ε ^ β := by
    rw [← Real.exp_log hre_pos]
    exact Real.exp_le_exp.mpr hexp
  have hsqrt : 1 < Real.sqrt (2 * Real.pi) := by linarith [Real.sqrt_two_pi_gt]
  have hRsqrt : 3 ≤ R * Real.sqrt (2 * Real.pi) := by nlinarith
  have hcoef_pos : 0 < 3 / (R * Real.sqrt (2 * Real.pi)) := by positivity
  have hcoef_le : 3 / (R * Real.sqrt (2 * Real.pi)) ≤ 1 :=
    (div_le_one (by positivity)).mpr hRsqrt
  set u : ℝ := 3 / (R * Real.sqrt (2 * Real.pi)) * Real.exp (-R ^ 2 / 18 + r * R ^ β)
  have hu_pos : 0 < u := mul_pos hcoef_pos (Real.exp_pos _)
  have hu_le : u ≤ r * ε ^ β := by
    calc u ≤ 1 * Real.exp (-R ^ 2 / 18 + r * R ^ β) :=
          mul_le_mul_of_nonneg_right hcoef_le (Real.exp_nonneg _)
      _ = Real.exp (-R ^ 2 / 18 + r * R ^ β) := one_mul _
      _ ≤ r * ε ^ β := hexp_le
  have hlog_le : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith
  have hdiv_le : (1 / r) * Real.log (1 + u) ≤ ε ^ β := by
    rw [one_div_mul_eq_div, div_le_iff₀ hr]
    linarith
  have hdiv_nn : 0 ≤ (1 / r) * Real.log (1 + u) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  calc mgfErrorUpperBound β r R
      ≤ (ε ^ β) ^ (1 / β) :=
        Real.rpow_le_rpow hdiv_nn hdiv_le (one_div_nonneg.mpr hβ.le)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hβ.ne', Real.rpow_one]

/-- **Constructive existence of $R > 2$ satisfying equation (1) (`\label{eq:bound_eps}`)**:
whenever either $\beta \in (0, 2)$ and $r > 0$ (Proposition 1), or $\beta = 2$ and
$0 < r < 1 / 18$ (Corollary 1), for every $\varepsilon > 0$ there exists $R \ge 3$ (in particular
$R > 2$) such that `mgfErrorUpperBound β r R ≤ ε`. -/
theorem exists_radius_bound_eps {β r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hβr : β ∈ Set.Ioo (0 : ℝ) 2 ∨ (β = 2 ∧ r < 1 / 18)) :
    ∃ R : ℝ, 3 ≤ R ∧ mgfErrorUpperBound β r R ≤ ε := by
  rcases hβr with ⟨hβ0, hβ2⟩ | ⟨rfl, hr18⟩
  · set δ : ℝ := 2 - β
    have hδ : 0 < δ := sub_pos.mpr hβ2
    set R₁ : ℝ := (18 * (r + 1)) ^ (1 / δ)
    set R₂ : ℝ := (|Real.log (r * ε ^ β)| + 1) ^ (1 / β)
    set R : ℝ := max 3 (max R₁ R₂)
    have hR3 : 3 ≤ R := le_max_left _ _
    have hR0 : 0 < R := by linarith
    have hR₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hR₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hpow₁ : 18 * (r + 1) ≤ R ^ δ := by
      calc 18 * (r + 1)
          = R₁ ^ δ := by
            dsimp [R₁]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ R ^ δ := Real.rpow_le_rpow (by positivity) hR₁ hδ.le
    have hpow₂ : |Real.log (r * ε ^ β)| + 1 ≤ R ^ β := by
      calc |Real.log (r * ε ^ β)| + 1
          = R₂ ^ β := by
            dsimp [R₂]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one]
        _ ≤ R ^ β := Real.rpow_le_rpow (by positivity) hR₂ hβ0.le
    have hR_sq : R ^ 2 = R ^ β * R ^ δ := by
      rw [← Real.rpow_add hR0, show β + δ = 2 by dsimp [δ]; ring, Real.rpow_two]
    have hexp : -R ^ 2 / 18 + r * R ^ β ≤ Real.log (r * ε ^ β) := by
      have hfactor : -R ^ 2 / 18 + r * R ^ β = R ^ β * (r - R ^ δ / 18) := by
        rw [hR_sq]; ring
      have hsub_le : r - R ^ δ / 18 ≤ -1 := by linarith
      have hRβ_nn : 0 ≤ R ^ β := Real.rpow_nonneg hR0.le β
      have hprod : R ^ β * (r - R ^ δ / 18) ≤ -R ^ β := by
        nlinarith [mul_le_mul_of_nonneg_left hsub_le hRβ_nn]
      have habs : -|Real.log (r * ε ^ β)| ≤ Real.log (r * ε ^ β) := neg_abs_le _
      linarith
    exact ⟨R, hR3, mgfErrorUpperBound_le_of_exponent_le hβ0 hr hR3 hε hexp⟩
  · set c : ℝ := 1 / 18 - r
    have hc : 0 < c := sub_pos.mpr hr18
    set R : ℝ := max 3 (|Real.log (r * ε ^ (2 : ℝ))| / c + 1)
    have hR3 : 3 ≤ R := le_max_left _ _
    have hRc : |Real.log (r * ε ^ (2 : ℝ))| / c + 1 ≤ R := le_max_right _ _
    have hR_le_sq : R ≤ R ^ 2 := by nlinarith
    have hexp : -R ^ 2 / 18 + r * R ^ (2 : ℝ) ≤ Real.log (r * ε ^ (2 : ℝ)) := by
      have hfactor : -R ^ 2 / 18 + r * R ^ (2 : ℝ) = -(c * R ^ 2) := by
        rw [Real.rpow_two]; dsimp [c]; ring
      have hdiv : |Real.log (r * ε ^ (2 : ℝ))| ≤ c * R := by
        have h1 : |Real.log (r * ε ^ (2 : ℝ))| / c ≤ R := by linarith
        rw [div_le_iff₀ hc] at h1
        linarith
      have hmul_sq : c * R ≤ c * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_sq hc.le
      have habs : -|Real.log (r * ε ^ (2 : ℝ))| ≤ Real.log (r * ε ^ (2 : ℝ)) := neg_abs_le _
      linarith
    exact ⟨R, hR3, mgfErrorUpperBound_le_of_exponent_le two_pos hr hR3 hε hexp⟩

/-- General MGF error bound from a bounded score discrepancy supported on a small-mass event $A$
(formalizing the display on lines 344–348 of Section 2):
if $\|\mathbf{s}(\mathbf{x}) - \mathbf{s}_\pi(\mathbf{x})\| \le R$ everywhere, vanishes outside a
measurable set $A$ with $\pi(A) \le \frac{3}{R \sqrt{2\pi}} e^{-R^2 / 18}$, and
`mgfErrorUpperBound β r R ≤ ε`, then $(\mathbf{s}, \pi)$ satisfies an $\varepsilon$-$(\beta, r)$-MGF
error. -/
theorem satisfiesMGFError_of_support_measureReal_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasureSpace E] {s : E → E} {π : Measure E} [IsProbabilityMeasure π]
    {A : Set E} (hA : MeasurableSet A) {R β r ε : ℝ}
    (hβ : 0 < β) (hr : 0 < r)
    (hmeas : AEStronglyMeasurable (fun x ↦ ‖s x - trueScore π x‖) π)
    (hbound : ∀ x : E, ‖s x - trueScore π x‖ ≤ R)
    (hzero : ∀ x ∉ A, ‖s x - trueScore π x‖ = 0)
    (hprob : π.real A ≤ 3 / (R * Real.sqrt (2 * Real.pi)) * Real.exp (-R ^ 2 / 18))
    (hmgf : mgfErrorUpperBound β r R ≤ ε) :
    SatisfiesMGFError s π ε β r := by
  have hmeas_exp : AEStronglyMeasurable
      (fun x ↦ Real.exp (r * ‖s x - trueScore π x‖ ^ β)) π :=
    ((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (r * u ^ β)).comp_aemeasurable
      hmeas.aemeasurable).aestronglyMeasurable
  have hpt_dom : ∀ x : E,
      Real.exp (r * ‖s x - trueScore π x‖ ^ β) ≤ Real.exp (r * R ^ β) := fun x ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hbound x) hβ.le) hr.le)
  have hint : Integrable (fun x ↦ Real.exp (r * ‖s x - trueScore π x‖ ^ β)) π := by
    refine (integrable_const (Real.exp (r * R ^ β))).mono' hmeas_exp (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt_dom x
  rw [satisfiesMGFError_iff]
  refine ⟨hint, ?_⟩
  have hpt_ind : ∀ x : E,
      Real.exp (r * ‖s x - trueScore π x‖ ^ β) ≤
        1 + A.indicator (fun _ ↦ Real.exp (r * R ^ β)) x := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]; linarith [hpt_dom x]
    · rw [Set.indicator_of_notMem hx, hzero x hx, Real.zero_rpow hβ.ne', mul_zero,
        Real.exp_zero, add_zero]
  have hint_ind : Integrable (A.indicator (fun _ ↦ Real.exp (r * R ^ β))) π :=
    (integrable_const (Real.exp (r * R ^ β))).indicator hA
  have hint_le : ∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π ≤
      1 + 3 / (R * Real.sqrt (2 * Real.pi)) * Real.exp (-R ^ 2 / 18 + r * R ^ β) := by
    calc ∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π
        ≤ ∫ x, 1 + A.indicator (fun _ ↦ Real.exp (r * R ^ β)) x ∂π :=
          integral_mono hint ((integrable_const 1).add hint_ind) hpt_ind
      _ = (∫ _ : E, (1 : ℝ) ∂π) + ∫ x, A.indicator (fun _ ↦ Real.exp (r * R ^ β)) x ∂π :=
          integral_add (integrable_const 1) hint_ind
      _ = 1 + π.real A * Real.exp (r * R ^ β) := by simp [integral_indicator hA]
      _ ≤ 1 + (3 / (R * Real.sqrt (2 * Real.pi)) * Real.exp (-R ^ 2 / 18)) *
            Real.exp (r * R ^ β) := by gcongr
      _ = 1 + 3 / (R * Real.sqrt (2 * Real.pi)) * Real.exp (-R ^ 2 / 18 + r * R ^ β) := by
          rw [mul_assoc, ← Real.exp_add]
  have h1le : 1 ≤ ∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π := by
    calc (1 : ℝ) = ∫ _ : E, (1 : ℝ) ∂π := by simp
      _ ≤ ∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π :=
        integral_mono (integrable_const 1) hint fun x ↦
          Real.one_le_exp (mul_nonneg hr.le (Real.rpow_nonneg (norm_nonneg _) β))
  have hlog_le : (1 / r) * Real.log (∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π) ≤
      (1 / r) * Real.log (1 + 3 / (R * Real.sqrt (2 * Real.pi)) *
        Real.exp (-R ^ 2 / 18 + r * R ^ β)) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le h1le) hint_le)
      (by positivity)
  have hnn : 0 ≤ (1 / r) * Real.log (∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π) :=
    mul_nonneg (by positivity) (Real.log_nonneg h1le)
  exact (Real.rpow_le_rpow hnn hlog_le (one_div_nonneg.mpr hβ.le)).trans hmgf

/-- For $R > 0$ satisfying equation (1) (`mgfErrorUpperBound β r R ≤ ε`), the pair
$(s_R, \mathcal{N}(0, 1))$ on $\mathbb{R}$ satisfies an $\varepsilon$-$(\beta, r)$-MGF error
(Section 2, lines 341–349). -/
theorem satisfiesMGFError_approxScore1D_zero {R β r ε : ℝ} (hR : 0 < R) (hβ : 0 < β) (hr : 0 < r)
    (hmgf : mgfErrorUpperBound β r R ≤ ε) :
    SatisfiesMGFError (approxScore1D R) (gaussianReal 0 1) ε β r := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ‖approxScore1D R x - trueScore (gaussianReal 0 1) x‖) (gaussianReal 0 1) := by
    have hcont : Continuous (fun x : ℝ ↦ ‖approxScore1D R x - (-x)‖) :=
      ((contDiff_approxScore1D R (n := 1)).continuous.sub continuous_id.neg).norm
    simpa [trueScore_gaussianReal_zero_one] using hcont.aestronglyMeasurable
  refine satisfiesMGFError_of_support_measureReal_le (A := Set.Ioi (R / 3)) measurableSet_Ioi
    hβ hr hmeas (fun x ↦ ?_) (fun x hx ↦ ?_) ?_ hmgf
  · rw [Real.norm_eq_abs]; exact abs_approxScore1D_sub_trueScore_zero_le hR.le x
  · rw [Real.norm_eq_abs,
      approxScore1D_sub_trueScore_zero_eq_zero_of_le hR (not_lt.mp hx), abs_zero]
  · rw [← gaussianQ_eq_measureReal_Ioi]; exact gaussianQ_div_three_le hR

/-- For $R > 0$ satisfying equation (1) (`mgfErrorUpperBound β r R ≤ ε`), the pair
$(s_R, \mathcal{N}(R, 1))$ on $\mathbb{R}$ satisfies an $\varepsilon$-$(\beta, r)$-MGF error
(Section 2, line 341). -/
theorem satisfiesMGFError_approxScore1D_shift {R β r ε : ℝ} (hR : 0 < R) (hβ : 0 < β) (hr : 0 < r)
    (hmgf : mgfErrorUpperBound β r R ≤ ε) :
    SatisfiesMGFError (approxScore1D R) (gaussianReal R 1) ε β r := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ‖approxScore1D R x - trueScore (gaussianReal R 1) x‖) (gaussianReal R 1) := by
    have hcont : Continuous (fun x : ℝ ↦ ‖approxScore1D R x - -(x - R)‖) :=
      ((contDiff_approxScore1D R (n := 1)).continuous.sub
        (continuous_id.sub continuous_const).neg).norm
    simpa [trueScore_gaussianReal_one] using hcont.aestronglyMeasurable
  refine satisfiesMGFError_of_support_measureReal_le (A := Set.Iio (2 * R / 3)) measurableSet_Iio
    hβ hr hmeas (fun x ↦ ?_) (fun x hx ↦ ?_) ?_ hmgf
  · rw [Real.norm_eq_abs]; exact abs_approxScore1D_sub_trueScore_shift_le hR.le x
  · rw [Real.norm_eq_abs,
      approxScore1D_sub_trueScore_shift_eq_zero_of_ge hR (not_lt.mp hx), abs_zero]
  · exact measureReal_Iio_two_mul_div_three_gaussianReal_le.trans (gaussianQ_div_three_le hR)

/-- For $d \ge 1$ (`[NeZero d]`) and $R > 0$ satisfying equation (1)
(`mgfErrorUpperBound β r R ≤ ε`), the pair $(\mathbf{s}_R, \mathcal{N}(\mathbf{0}, I_d))$ on
`EuclideanSpace ℝ (Fin d)` satisfies an $\varepsilon$-$(\beta, r)$-MGF error. -/
theorem satisfiesMGFError_approxScore_zero {d : ℕ} [NeZero d] {R β r ε : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hr : 0 < r) (hmgf : mgfErrorUpperBound β r R ≤ ε) :
    SatisfiesMGFError (approxScore (d := d) R)
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) ε β r := by
  obtain ⟨hint1d, hbound1d⟩ :=
    satisfiesMGFError_iff.mp (satisfiesMGFError_approxScore1D_zero hR hβ hr hmgf)
  have hmp := measurePreserving_eval_zero_multivariateGaussian_one (d := d) 0
  simp only [PiLp.zero_apply] at hmp
  let g : ℝ → ℝ := fun t ↦
    Real.exp (r * ‖approxScore1D R t - trueScore (gaussianReal 0 1) t‖ ^ β)
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (r * ‖approxScore R x -
        trueScore (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) x‖ ^ β)) =
      fun x ↦ g (x 0) := by
    ext x; dsimp only [g]; rw [norm_approxScore_sub_trueScore_zero, Real.norm_eq_abs]
  rw [satisfiesMGFError_iff, hcomp]
  have hint_map : Integrable g
      ((multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map fun x ↦ x 0) := by
    rwa [hmp.map_eq]
  refine ⟨hint_map.comp_measurable hmp.measurable, ?_⟩
  rw [← integral_map hmp.measurable.aemeasurable hint_map.aestronglyMeasurable, hmp.map_eq]
  exact hbound1d

/-- For $d \ge 1$ (`[NeZero d]`) and $R > 0$ satisfying equation (1)
(`mgfErrorUpperBound β r R ≤ ε`), the pair $(\mathbf{s}_R, \mathcal{N}(R \mathbf{e}_0, I_d))$ on
`EuclideanSpace ℝ (Fin d)` satisfies an $\varepsilon$-$(\beta, r)$-MGF error. -/
theorem satisfiesMGFError_approxScore_shift {d : ℕ} [NeZero d] {R β r ε : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hr : 0 < r) (hmgf : mgfErrorUpperBound β r R ≤ ε) :
    SatisfiesMGFError (approxScore (d := d) R)
      (multivariateGaussian (shiftMean R) (1 : Matrix (Fin d) (Fin d) ℝ)) ε β r := by
  obtain ⟨hint1d, hbound1d⟩ :=
    satisfiesMGFError_iff.mp (satisfiesMGFError_approxScore1D_shift hR hβ hr hmgf)
  have hmp := measurePreserving_eval_zero_multivariateGaussian_one (d := d) (shiftMean R)
  simp only [shiftMean_apply_zero] at hmp
  let g : ℝ → ℝ := fun t ↦
    Real.exp (r * ‖approxScore1D R t - trueScore (gaussianReal R 1) t‖ ^ β)
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (r * ‖approxScore R x -
        trueScore (multivariateGaussian (shiftMean R) (1 : Matrix (Fin d) (Fin d) ℝ)) x‖ ^ β)) =
      fun x ↦ g (x 0) := by
    ext x; dsimp only [g]; rw [norm_approxScore_sub_trueScore_shift, Real.norm_eq_abs]
  rw [satisfiesMGFError_iff, hcomp]
  have hint_map : Integrable g
      ((multivariateGaussian (shiftMean R) (1 : Matrix (Fin d) (Fin d) ℝ)).map fun x ↦ x 0) := by
    rwa [hmp.map_eq]
  refine ⟨hint_map.comp_measurable hmp.measurable, ?_⟩
  rw [← integral_map hmp.measurable.aemeasurable hint_map.aestronglyMeasurable, hmp.map_eq]
  exact hbound1d

end RadiusAndMGFBound

/-! ### Proposition 1 (`\label{prop:main_full}`), Corollary 1 (`\label{cor:small_r}`), Theorem 2 -/

section MainResults

/-- **Proposition 1 in dimension $d = 1$ (`\label{prop:main_full}`, Section 2, line 307)**:
for any $\beta \in (0, 2)$, $r > 0$, and $\varepsilon > 0$, there exist two $1$-log-smooth,
$1$-strongly log-concave (and $1$-LSI) probability distributions $\pi_1, \pi_2$ on $\mathbb{R}$
and a $5$-Lipschitz approximate score $s : \mathbb{R} \to \mathbb{R}$ such that $(s, \pi_1)$ and
$(s, \pi_2)$ both satisfy an $\varepsilon$-$(\beta, r)$-MGF error and
$\mathsf{TV}(\pi_1, \pi_2) > 2 / 3$. -/
theorem prop_main_full_1d {β r ε : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 2) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (π₁ π₂ : Measure ℝ) (s : ℝ → ℝ),
      IsLogSmooth π₁ 1 ∧ IsStronglyLogConcave π₁ 1 ∧ π₁.LogSobolevInequality 1 ∧
      IsLogSmooth π₂ 1 ∧ IsStronglyLogConcave π₂ 1 ∧ π₂.LogSobolevInequality 1 ∧
      LipschitzWith 5 s ∧ SatisfiesMGFError s π₁ ε β r ∧ SatisfiesMGFError s π₂ ε β r ∧
      2 / 3 < totalVariation π₁ π₂ := by
  obtain ⟨R, hR3, hmgf⟩ := exists_radius_bound_eps hr hε (Or.inl hβ)
  have hR0 : 0 < R := by linarith
  refine ⟨gaussianReal 0 1, gaussianReal R 1, approxScore1D R,
    isLogSmooth_gaussianReal_one 0, isStronglyLogConcave_gaussianReal_one 0,
    logSobolevInequality_gaussianReal_one 0,
    isLogSmooth_gaussianReal_one R, isStronglyLogConcave_gaussianReal_one R,
    logSobolevInequality_gaussianReal_one R, lipschitzWith_approxScore1D hR0.ne',
    satisfiesMGFError_approxScore1D_zero hR0 hβ.1 hr hmgf,
    satisfiesMGFError_approxScore1D_shift hR0 hβ.1 hr hmgf,
    two_div_three_lt_totalVariation_gaussianReal_one (by linarith)⟩

/-- **Proposition 1 (`\label{prop:main_full}`, Section 2, line 307)** on $\mathbb{R}^d =
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ ($d \ge 1$):
for any $\beta \in (0, 2)$, $r > 0$, and $\varepsilon > 0$, there exist two $1$-log-smooth,
$1$-strongly log-concave (and $1$-LSI) probability distributions
$\pi_{1,\varepsilon}, \pi_{2,\varepsilon}$ on $\mathbb{R}^d$ and a $5$-Lipschitz score field
$\mathbf{s}_\varepsilon : \mathbb{R}^d \to \mathbb{R}^d$ such that
$(\mathbf{s}_\varepsilon, \pi_{1,\varepsilon})$ and $(\mathbf{s}_\varepsilon, \pi_{2,\varepsilon})$
both satisfy an $\varepsilon$-$(\beta, r)$-MGF error and
$\mathsf{TV}(\pi_{1,\varepsilon}, \pi_{2,\varepsilon}) > 2 / 3$. -/
theorem prop_main_full {d : ℕ} [NeZero d] {β r ε : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 2) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d)))
      (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsLogSmooth π₁ 1 ∧ IsStronglyLogConcave π₁ 1 ∧ π₁.LogSobolevInequality 1 ∧
      IsLogSmooth π₂ 1 ∧ IsStronglyLogConcave π₂ 1 ∧ π₂.LogSobolevInequality 1 ∧
      LipschitzWith 5 s ∧ SatisfiesMGFError s π₁ ε β r ∧ SatisfiesMGFError s π₂ ε β r ∧
      2 / 3 < totalVariation π₁ π₂ := by
  obtain ⟨R, hR3, hmgf⟩ := exists_radius_bound_eps hr hε (Or.inl hβ)
  have hR0 : 0 < R := by linarith
  refine ⟨multivariateGaussian 0 1, multivariateGaussian (shiftMean R) 1, approxScore R,
    isLogSmooth_multivariateGaussian_one 0, isStronglyLogConcave_multivariateGaussian_one 0,
    logSobolevInequality_multivariateGaussian_one 0,
    isLogSmooth_multivariateGaussian_one (shiftMean R),
    isStronglyLogConcave_multivariateGaussian_one (shiftMean R),
    logSobolevInequality_multivariateGaussian_one (shiftMean R),
    lipschitzWith_approxScore hR0.ne', satisfiesMGFError_approxScore_zero hR0 hβ.1 hr hmgf,
    satisfiesMGFError_approxScore_shift hR0 hβ.1 hr hmgf,
    two_div_three_lt_totalVariation_multivariateGaussian_one (by linarith)⟩

/-- **Corollary 1 in dimension $d = 1$ (`\label{cor:small_r}`, Section 2, line 385)**:
the conclusion of Proposition 1 also holds when $\beta = 2$ and $0 < r < 1 / 18$. -/
theorem cor_small_r_1d {r ε : ℝ} (hr0 : 0 < r) (hr18 : r < 1 / 18) (hε : 0 < ε) :
    ∃ (π₁ π₂ : Measure ℝ) (s : ℝ → ℝ),
      IsLogSmooth π₁ 1 ∧ IsStronglyLogConcave π₁ 1 ∧ π₁.LogSobolevInequality 1 ∧
      IsLogSmooth π₂ 1 ∧ IsStronglyLogConcave π₂ 1 ∧ π₂.LogSobolevInequality 1 ∧
      LipschitzWith 5 s ∧ SatisfiesMGFError s π₁ ε 2 r ∧ SatisfiesMGFError s π₂ ε 2 r ∧
      2 / 3 < totalVariation π₁ π₂ := by
  obtain ⟨R, hR3, hmgf⟩ := exists_radius_bound_eps hr0 hε (Or.inr ⟨rfl, hr18⟩)
  have hR0 : 0 < R := by linarith
  refine ⟨gaussianReal 0 1, gaussianReal R 1, approxScore1D R,
    isLogSmooth_gaussianReal_one 0, isStronglyLogConcave_gaussianReal_one 0,
    logSobolevInequality_gaussianReal_one 0,
    isLogSmooth_gaussianReal_one R, isStronglyLogConcave_gaussianReal_one R,
    logSobolevInequality_gaussianReal_one R, lipschitzWith_approxScore1D hR0.ne',
    satisfiesMGFError_approxScore1D_zero hR0 two_pos hr0 hmgf,
    satisfiesMGFError_approxScore1D_shift hR0 two_pos hr0 hmgf,
    two_div_three_lt_totalVariation_gaussianReal_one (by linarith)⟩

/-- **Corollary 1 (`\label{cor:small_r}`, Section 2, line 385)** on $\mathbb{R}^d =
\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$ ($d \ge 1$):
the conclusion of Proposition 1 also holds when $\beta = 2$ and $0 < r < 1 / 18$. -/
theorem cor_small_r {d : ℕ} [NeZero d] {r ε : ℝ} (hr0 : 0 < r) (hr18 : r < 1 / 18) (hε : 0 < ε) :
    ∃ (π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d)))
      (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsLogSmooth π₁ 1 ∧ IsStronglyLogConcave π₁ 1 ∧ π₁.LogSobolevInequality 1 ∧
      IsLogSmooth π₂ 1 ∧ IsStronglyLogConcave π₂ 1 ∧ π₂.LogSobolevInequality 1 ∧
      LipschitzWith 5 s ∧ SatisfiesMGFError s π₁ ε 2 r ∧ SatisfiesMGFError s π₂ ε 2 r ∧
      2 / 3 < totalVariation π₁ π₂ := by
  obtain ⟨R, hR3, hmgf⟩ := exists_radius_bound_eps hr0 hε (Or.inr ⟨rfl, hr18⟩)
  have hR0 : 0 < R := by linarith
  refine ⟨multivariateGaussian 0 1, multivariateGaussian (shiftMean R) 1, approxScore R,
    isLogSmooth_multivariateGaussian_one 0, isStronglyLogConcave_multivariateGaussian_one 0,
    logSobolevInequality_multivariateGaussian_one 0,
    isLogSmooth_multivariateGaussian_one (shiftMean R),
    isStronglyLogConcave_multivariateGaussian_one (shiftMean R),
    logSobolevInequality_multivariateGaussian_one (shiftMean R),
    lipschitzWith_approxScore hR0.ne', satisfiesMGFError_approxScore_zero hR0 two_pos hr0 hmgf,
    satisfiesMGFError_approxScore_shift hR0 two_pos hr0 hmgf,
    two_div_three_lt_totalVariation_multivariateGaussian_one (by linarith)⟩

/-- **Theorem 2, MGF branch (`\label{thm:main_full}`, Section 2, lines 392–395)**:
for any $d \ge 1$, $\varepsilon > 0$, $r > 0$, and either $\beta \in (0, 2)$ or
($\beta = 2$ and $r < 1 / 18$), there does not exist a score-oracle sampling algorithm
$\mathcal{A} : (\mathbb{R}^d \to \mathbb{R}^d) \to \mathrm{Measure}\ \mathbb{R}^d$ (whose output law
$\mathcal{A}(\mathbf{s})$ depends only on the queried score oracle $\mathbf{s}$) such that for every
$1$-log-smooth distribution $\pi$ satisfying $1$-LSI and every $\mathbf{s} : \mathbb{R}^d \to
\mathbb{R}^d$ satisfying an $\varepsilon$-$(\beta, r)$-MGF error with respect to $\pi$,
$\mathcal{A}(\mathbf{s})$ is a finite (or probability) measure with
$\mathsf{TV}(\mathcal{A}(\mathbf{s}), \pi) \le 1 / 3$. -/
theorem thm_main_full_mgf {d : ℕ} [NeZero d] {ε β r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hβr : β ∈ Set.Ioo (0 : ℝ) 2 ∨ (β = 2 ∧ r < 1 / 18)) :
    ¬ ∃ A : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
        Measure (EuclideanSpace ℝ (Fin d)),
      ∀ (π : Measure (EuclideanSpace ℝ (Fin d)))
        (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsLogSmooth π 1 → π.LogSobolevInequality 1 →
        SatisfiesMGFError s π ε β r →
        IsFiniteMeasure (A s) ∧ totalVariation (A s) π ≤ 1 / 3 := by
  rintro ⟨A, hA⟩
  have hex : ∃ (π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d)))
      (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsLogSmooth π₁ 1 ∧ IsStronglyLogConcave π₁ 1 ∧ π₁.LogSobolevInequality 1 ∧
      IsLogSmooth π₂ 1 ∧ IsStronglyLogConcave π₂ 1 ∧ π₂.LogSobolevInequality 1 ∧
      LipschitzWith 5 s ∧ SatisfiesMGFError s π₁ ε β r ∧ SatisfiesMGFError s π₂ ε β r ∧
      2 / 3 < totalVariation π₁ π₂ := by
    rcases hβr with hβ | ⟨rfl, hr18⟩
    · exact prop_main_full hβ hr hε
    · exact cor_small_r hr hr18 hε
  obtain ⟨π₁, π₂, s, hsm₁, -, hlsi₁, hsm₂, -, hlsi₂, -, hmgf₁, hmgf₂, htv⟩ := hex
  obtain ⟨hfin, htv₁⟩ := hA π₁ s hsm₁ hlsi₁ hmgf₁
  obtain ⟨-, htv₂⟩ := hA π₂ s hsm₂ hlsi₂ hmgf₂
  have htri : totalVariation π₁ π₂ ≤ totalVariation π₁ (A s) + totalVariation (A s) π₂ :=
    @totalVariation_triangle _ _ π₁ (A s) π₂ hfin
  rw [totalVariation_comm π₁ (A s)] at htri
  linarith

/-- **Theorem 2, $L^p$ branch (`\label{thm:main_full}`, Section 2, lines 392–397)**:
for any $d \ge 1$, $\varepsilon > 0$, and $p > 0$, there does not exist a score-oracle sampling
algorithm $\mathcal{A} : (\mathbb{R}^d \to \mathbb{R}^d) \to \mathrm{Measure}\ \mathbb{R}^d$ such
that for every $1$-log-smooth distribution $\pi$ satisfying $1$-LSI and every
$\mathbf{s} : \mathbb{R}^d \to \mathbb{R}^d$ satisfying an $\varepsilon$-$L^p$ error with respect to
$\pi$, $\mathcal{A}(\mathbf{s})$ is a finite (or probability) measure with
$\mathsf{TV}(\mathcal{A}(\mathbf{s}), \pi) \le 1 / 3$. -/
theorem thm_main_full_lp {d : ℕ} [NeZero d] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ¬ ∃ A : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
        Measure (EuclideanSpace ℝ (Fin d)),
      ∀ (π : Measure (EuclideanSpace ℝ (Fin d)))
        (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsLogSmooth π 1 → π.LogSobolevInequality 1 →
        SatisfiesLpError s π ε p →
        IsFiniteMeasure (A s) ∧ totalVariation (A s) π ≤ 1 / 3 := by
  rintro ⟨A, hA⟩
  obtain ⟨β, hβ, r, hr, hmgf_to_lp⟩ :=
    lem_mgf_to_lp (E := EuclideanSpace ℝ (Fin d)) hε hp
  refine thm_main_full_mgf (d := d) hε hr (Or.inl hβ) ⟨A, fun π s hsm hlsi hmgf ↦ ?_⟩
  have : IsProbabilityMeasure π := hsm.isProbabilityMeasure
  exact hA π s hsm hlsi (hmgf_to_lp s π hmgf)

/-- **Combined Theorem 2 (`\label{thm:main_full}`) and Theorem 1 (`\label{thm:main}`)**:
bundled conjunction of both impossibility branches (sub-Weibull / small-rate sub-Gaussian MGF error
and $L^p$ moment error) for any score-oracle sampling algorithm on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem thm_main_full {d : ℕ} [NeZero d] :
    (∀ {ε β r : ℝ}, 0 < ε → 0 < r → (β ∈ Set.Ioo (0 : ℝ) 2 ∨ (β = 2 ∧ r < 1 / 18)) →
      ¬ ∃ A : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
          Measure (EuclideanSpace ℝ (Fin d)),
        ∀ (π : Measure (EuclideanSpace ℝ (Fin d)))
          (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsLogSmooth π 1 → π.LogSobolevInequality 1 →
          SatisfiesMGFError s π ε β r →
          IsFiniteMeasure (A s) ∧ totalVariation (A s) π ≤ 1 / 3) ∧
    (∀ {ε p : ℝ}, 0 < ε → 0 < p →
      ¬ ∃ A : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
          Measure (EuclideanSpace ℝ (Fin d)),
        ∀ (π : Measure (EuclideanSpace ℝ (Fin d)))
          (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsLogSmooth π 1 → π.LogSobolevInequality 1 →
          SatisfiesLpError s π ε p →
          IsFiniteMeasure (A s) ∧ totalVariation (A s) π ≤ 1 / 3) :=
  ⟨fun hε hr hβr ↦ thm_main_full_mgf hε hr hβr, fun hε hp ↦ thm_main_full_lp hε hp⟩

/-- **Theorem 1 (`\label{thm:main}`, Section 1, line 46)**: alias for `thm_main_full` formalizing
the paper's headline impossibility theorem in Section 1. -/
theorem thm_main {d : ℕ} [NeZero d] :
    (∀ {ε β r : ℝ}, 0 < ε → 0 < r → (β ∈ Set.Ioo (0 : ℝ) 2 ∨ (β = 2 ∧ r < 1 / 18)) →
      ¬ ∃ A : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
          Measure (EuclideanSpace ℝ (Fin d)),
        ∀ (π : Measure (EuclideanSpace ℝ (Fin d)))
          (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsLogSmooth π 1 → π.LogSobolevInequality 1 →
          SatisfiesMGFError s π ε β r →
          IsFiniteMeasure (A s) ∧ totalVariation (A s) π ≤ 1 / 3) ∧
    (∀ {ε p : ℝ}, 0 < ε → 0 < p →
      ¬ ∃ A : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
          Measure (EuclideanSpace ℝ (Fin d)),
        ∀ (π : Measure (EuclideanSpace ℝ (Fin d)))
          (s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          IsLogSmooth π 1 → π.LogSobolevInequality 1 →
          SatisfiesLpError s π ε p →
          IsFiniteMeasure (A s) ∧ totalVariation (A s) π ≤ 1 / 3) :=
  thm_main_full

/-! ### Remark 1 (Section 2, lines 405–411): $\sqrt{\log(1 / \varepsilon)}$ radius and fixed-radius
$L^2$ lower bound -/

/-- **Remark 1, $R \approx \sqrt{\log(1 / \varepsilon)}$ radius scaling (Section 2, lines
406–407)**: for fixed $r > 0$ and either $\beta \in (0, 2)$ or ($\beta = 2$ and $r < 1 / 18$),
there exist constants $C > 0$ and $\varepsilon_0 \in (0, 1)$ such that for all
$\varepsilon \in (0, \varepsilon_0]$, setting $R = C \sqrt{\log(1 / \varepsilon)}$ satisfies
$R \ge 3$ (hence $R > 2$) and equation (1) (`mgfErrorUpperBound β r R ≤ ε`). -/
theorem remark_radius_sqrt_log {β r : ℝ} (hr : 0 < r)
    (hβr : β ∈ Set.Ioo (0 : ℝ) 2 ∨ (β = 2 ∧ r < 1 / 18)) :
    ∃ C > 0, ∃ ε₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) ε₀ →
      let R : ℝ := C * Real.sqrt (Real.log (1 / ε))
      3 ≤ R ∧ mgfErrorUpperBound β r R ≤ ε := by
  rcases hβr with ⟨hβ0, hβ2⟩ | ⟨rfl, hr18⟩
  · set δ : ℝ := 2 - β
    have hδ : 0 < δ := sub_pos.mpr hβ2
    set C : ℝ := 6 * Real.sqrt (2 * β)
    have hC : 0 < C := by positivity
    have hC_sq : C ^ 2 = 72 * β := by
      dsimp [C]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    set R₀ : ℝ := (36 * r) ^ (1 / δ)
    set L₀ : ℝ := max 1 (max ((3 / C) ^ 2) (max ((R₀ / C) ^ 2) (|Real.log r| / β)))
    have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC, Real.exp (-L₀), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, ?_⟩
    intro ε ⟨hε0, hεle⟩
    dsimp only
    set L : ℝ := Real.log (1 / ε)
    have hL_ge : L₀ ≤ L := by
      have h1 : Real.log ε ≤ -L₀ := by
        simpa [Real.log_exp] using Real.log_le_log hε0 hεle
      have hL_eq : L = -Real.log ε := by simp [L]
      linarith
    have hL_nn : 0 ≤ L := le_trans hL₀_pos.le hL_ge
    set R : ℝ := C * Real.sqrt L
    have hR_sq : R ^ 2 = 72 * β * L := by
      dsimp [R]
      rw [mul_pow, Real.sq_sqrt hL_nn, hC_sq]
    have hR3 : 3 ≤ R := by
      have hsq : (3 / C) ^ 2 ≤ L :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
      have hdiv : 3 / C ≤ Real.sqrt L := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      have hmul := mul_le_mul_of_nonneg_left hdiv hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at hmul
    have hR0 : 0 < R := by linarith
    have hRR₀ : R₀ ≤ R := by
      have hsq : (R₀ / C) ^ 2 ≤ L :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
      have hdiv : R₀ / C ≤ Real.sqrt L := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      have hmul := mul_le_mul_of_nonneg_left hdiv hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at hmul
    have hpow : 36 * r ≤ R ^ δ := by
      calc 36 * r = R₀ ^ δ := by
            dsimp [R₀]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ R ^ δ := Real.rpow_le_rpow (by positivity) hRR₀ hδ.le
    have hR_split : R ^ 2 = R ^ β * R ^ δ := by
      rw [← Real.rpow_add hR0, show β + δ = 2 by dsimp [δ]; ring, Real.rpow_two]
    have hrRβ : r * R ^ β ≤ R ^ 2 / 36 := by
      have hRβ_nn : 0 ≤ R ^ β := Real.rpow_nonneg hR0.le β
      have h1 : 36 * r * R ^ β ≤ R ^ δ * R ^ β := mul_le_mul_of_nonneg_right hpow hRβ_nn
      linarith [hR_split]
    have hlog_r : |Real.log r| / β ≤ L :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL_ge
    have hlog_r' : |Real.log r| ≤ β * L := by
      rwa [div_le_iff₀ hβ0, mul_comm] at hlog_r
    have hlog_prod : Real.log (r * ε ^ β) = Real.log r - β * L := by
      rw [Real.log_mul hr.ne' (Real.rpow_pos_of_pos hε0 β).ne', Real.log_rpow hε0]
      have hL_eq : L = -Real.log ε := by simp [L]
      rw [hL_eq]; ring
    have hexp : -R ^ 2 / 18 + r * R ^ β ≤ Real.log (r * ε ^ β) := by
      have habs : -|Real.log r| ≤ Real.log r := neg_abs_le _
      linarith
    exact ⟨hR3, mgfErrorUpperBound_le_of_exponent_le hβ0 hr hR3 hε0 hexp⟩
  · set c : ℝ := 1 / 18 - r
    have hc : 0 < c := sub_pos.mpr hr18
    set C : ℝ := 2 / Real.sqrt c
    have hC : 0 < C := by positivity
    have hC_sq : c * C ^ 2 = 4 := by
      dsimp [C]
      rw [div_pow, Real.sq_sqrt hc.le]
      field_simp [hc.ne']
      norm_num
    set L₀ : ℝ := max 1 (max ((3 / C) ^ 2) (|Real.log r| / 2))
    have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC, Real.exp (-L₀), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, ?_⟩
    intro ε ⟨hε0, hεle⟩
    dsimp only
    set L : ℝ := Real.log (1 / ε)
    have hL_ge : L₀ ≤ L := by
      have h1 : Real.log ε ≤ -L₀ := by
        simpa [Real.log_exp] using Real.log_le_log hε0 hεle
      have hL_eq : L = -Real.log ε := by simp [L]
      linarith
    have hL_nn : 0 ≤ L := le_trans hL₀_pos.le hL_ge
    set R : ℝ := C * Real.sqrt L
    have hR3 : 3 ≤ R := by
      have hsq : (3 / C) ^ 2 ≤ L :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
      have hdiv : 3 / C ≤ Real.sqrt L := by
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      have hmul := mul_le_mul_of_nonneg_left hdiv hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at hmul
    have hcR_sq : c * R ^ 2 = 4 * L := by
      dsimp [R]
      rw [mul_pow, Real.sq_sqrt hL_nn, ← mul_assoc, hC_sq]
    have hlog_r : |Real.log r| / 2 ≤ L :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
    have hlog_prod : Real.log (r * ε ^ (2 : ℝ)) = Real.log r - 2 * L := by
      rw [Real.log_mul hr.ne' (Real.rpow_pos_of_pos hε0 2).ne', Real.log_rpow hε0]
      have hL_eq : L = -Real.log ε := by simp [L]
      linarith
    have hexp : -R ^ 2 / 18 + r * R ^ (2 : ℝ) ≤ Real.log (r * ε ^ (2 : ℝ)) := by
      have hfactor : -R ^ 2 / 18 + r * R ^ (2 : ℝ) = -(c * R ^ 2) := by
        rw [Real.rpow_two]; dsimp [c]; ring
      have habs : -|Real.log r| ≤ Real.log r := neg_abs_le _
      linarith
    exact ⟨hR3, mgfErrorUpperBound_le_of_exponent_le two_pos hr hR3 hε0 hexp⟩

/-- **Remark 1, pointwise quadratic lower bound (Section 2, line 410)**:
for any real numbers $s, x, R \in \mathbb{R}$,
$|s + x|^2 + |s + x - R|^2 \ge R^2 / 2$. -/
theorem remark_pointwise_sq_sum_ge (s x R : ℝ) :
    R ^ 2 / 2 ≤ |s + x| ^ 2 + |s + x - R| ^ 2 := by
  rw [sq_abs, sq_abs]
  have hid : (s + x) ^ 2 + (s + x - R) ^ 2 = R ^ 2 / 2 + 2 * (s + x - R / 2) ^ 2 := by ring
  nlinarith [sq_nonneg (s + x - R / 2)]

/-- **Remark 1, combined $L^2$ score-error lower bound (Section 2, lines 408–409)**:
for any separation $R \in \mathbb{R}$ and any score function $s : \mathbb{R} \to \mathbb{R}$ whose
squared errors $|s(x) + x|^2$ and $|s(x) + x - R|^2$ are integrable under $\mathcal{N}(0, 1)$ and
$\mathcal{N}(R, 1)$ respectively,
$$\mathbb{E}_{x \sim \mathcal{N}(0, 1)}[|s(x) + x|^2] +
  \mathbb{E}_{x \sim \mathcal{N}(R, 1)}[|s(x) + x - R|^2] \ge
  \left(1 - \mathsf{TV}(\mathcal{N}(0, 1), \mathcal{N}(R, 1))\right) \cdot \frac{R^2}{2}.$$ -/
theorem remark_l2_error_sum_ge (R : ℝ) {s : ℝ → ℝ}
    (h1 : Integrable (fun x ↦ |s x + x| ^ 2) (gaussianReal 0 1))
    (h2 : Integrable (fun x ↦ |s x + x - R| ^ 2) (gaussianReal R 1)) :
    (1 - totalVariation (gaussianReal 0 1) (gaussianReal R 1)) * (R ^ 2 / 2) ≤
      (∫ x, |s x + x| ^ 2 ∂(gaussianReal 0 1)) +
        ∫ x, |s x + x - R| ^ 2 ∂(gaussianReal R 1) := by
  set φ₀ : ℝ → ℝ := gaussianPDFReal 0 1
  set φR : ℝ → ℝ := gaussianPDFReal R 1
  have hφ₀_nn : ∀ x, 0 ≤ φ₀ x := gaussianPDFReal_nonneg 0 1
  have hφR_nn : ∀ x, 0 ≤ φR x := gaussianPDFReal_nonneg R 1
  have hφ₀_int : Integrable φ₀ := integrable_gaussianPDFReal 0 1
  have hφR_int : Integrable φR := integrable_gaussianPDFReal R 1
  have hφ₀_one : ∫ x, φ₀ x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hφR_one : ∫ x, φR x = 1 := integral_gaussianPDFReal_eq_one R one_ne_zero
  have hg₀ : gaussianReal 0 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (φ₀ x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hgR : gaussianReal R 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (φR x)) := by
    rw [gaussianReal_of_var_ne_zero R one_ne_zero, gaussianPDF_def]
  have h1' : Integrable (fun x ↦ φ₀ x * |s x + x| ^ 2) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 1).aemeasurable
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h1
    simpa only [φ₀, toReal_gaussianPDF, smul_eq_mul] using h1
  have h2' : Integrable (fun x ↦ φR x * |s x + x - R| ^ 2) := by
    rw [gaussianReal_of_var_ne_zero R one_ne_zero,
      integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF R 1).aemeasurable
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at h2
    simpa only [φR, toReal_gaussianPDF, smul_eq_mul] using h2
  have hint₁ : (∫ x, |s x + x| ^ 2 ∂(gaussianReal 0 1)) = ∫ x, φ₀ x * |s x + x| ^ 2 := by
    simpa only [φ₀, smul_eq_mul] using
      integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
        (f := fun x ↦ |s x + x| ^ 2) one_ne_zero
  have hint₂ : (∫ x, |s x + x - R| ^ 2 ∂(gaussianReal R 1)) = ∫ x, φR x * |s x + x - R| ^ 2 := by
    simpa only [φR, smul_eq_mul] using
      integral_gaussianReal_eq_integral_smul (μ := R) (v := 1)
        (f := fun x ↦ |s x + x - R| ^ 2) one_ne_zero
  have hmin_int : Integrable (fun x ↦ min (φ₀ x) (φR x)) := hφ₀_int.inf hφR_int
  have hmin_eq : ∫ x, min (φ₀ x) (φR x) =
      1 - totalVariation (gaussianReal 0 1) (gaussianReal R 1) := by
    have h := integral_min_withDensity_eq_one_sub_totalVariation hφ₀_int hφR_int
      hφ₀_nn hφR_nn hφ₀_one hφR_one
    rwa [← hg₀, ← hgR] at h
  have hpt : ∀ x : ℝ,
      min (φ₀ x) (φR x) * (R ^ 2 / 2) ≤
        φ₀ x * |s x + x| ^ 2 + φR x * |s x + x - R| ^ 2 := fun x ↦ by
    have hmin_nn : 0 ≤ min (φ₀ x) (φR x) := le_min (hφ₀_nn x) (hφR_nn x)
    have hle1 : min (φ₀ x) (φR x) * |s x + x| ^ 2 ≤ φ₀ x * |s x + x| ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hle2 : min (φ₀ x) (φR x) * |s x + x - R| ^ 2 ≤ φR x * |s x + x - R| ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hsq := mul_le_mul_of_nonneg_left (remark_pointwise_sq_sum_ge (s x) x R) hmin_nn
    linarith
  calc (1 - totalVariation (gaussianReal 0 1) (gaussianReal R 1)) * (R ^ 2 / 2)
      = (∫ x, min (φ₀ x) (φR x)) * (R ^ 2 / 2) := by rw [hmin_eq]
    _ = ∫ x, min (φ₀ x) (φR x) * (R ^ 2 / 2) := (integral_mul_const _ _).symm
    _ ≤ ∫ x, φ₀ x * |s x + x| ^ 2 + φR x * |s x + x - R| ^ 2 :=
        integral_mono (hmin_int.mul_const _) (h1'.add h2') hpt
    _ = (∫ x, φ₀ x * |s x + x| ^ 2) + ∫ x, φR x * |s x + x - R| ^ 2 :=
        integral_add h1' h2'
    _ = (∫ x, |s x + x| ^ 2 ∂(gaussianReal 0 1)) +
          ∫ x, |s x + x - R| ^ 2 ∂(gaussianReal R 1) := by rw [hint₁, hint₂]

/-- For every fixed $R \in \mathbb{R}$, $1 - \mathsf{TV}(\mathcal{N}(0, 1), \mathcal{N}(R, 1)) > 0$,
because the minimum of the two strictly positive continuous Gaussian densities integrates to a
strictly positive value. -/
theorem remark_one_sub_totalVariation_pos (R : ℝ) :
    0 < 1 - totalVariation (gaussianReal 0 1) (gaussianReal R 1) := by
  set φ₀ : ℝ → ℝ := gaussianPDFReal 0 1
  set φR : ℝ → ℝ := gaussianPDFReal R 1
  have hφ₀_nn : ∀ x, 0 ≤ φ₀ x := gaussianPDFReal_nonneg 0 1
  have hφR_nn : ∀ x, 0 ≤ φR x := gaussianPDFReal_nonneg R 1
  have hφ₀_int : Integrable φ₀ := integrable_gaussianPDFReal 0 1
  have hφR_int : Integrable φR := integrable_gaussianPDFReal R 1
  have hφ₀_one : ∫ x, φ₀ x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hφR_one : ∫ x, φR x = 1 := integral_gaussianPDFReal_eq_one R one_ne_zero
  have hg₀ : gaussianReal 0 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (φ₀ x)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hgR : gaussianReal R 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (φR x)) := by
    rw [gaussianReal_of_var_ne_zero R one_ne_zero, gaussianPDF_def]
  have hmin_eq : ∫ x, min (φ₀ x) (φR x) =
      1 - totalVariation (gaussianReal 0 1) (gaussianReal R 1) := by
    have h := integral_min_withDensity_eq_one_sub_totalVariation hφ₀_int hφR_int
      hφ₀_nn hφR_nn hφ₀_one hφR_one
    rwa [← hg₀, ← hgR] at h
  rw [← hmin_eq]
  have hcont : Continuous (fun x ↦ min (φ₀ x) (φR x)) :=
    ((TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 1)).continuous).min
      ((TauCeti.Probability.contDiff_gaussianPDFReal R 1 (n := 1)).continuous)
  have hpos0 : 0 < min (φ₀ 0) (φR 0) :=
    lt_min (gaussianPDFReal_pos 0 1 0 one_ne_zero) (gaussianPDFReal_pos R 1 0 one_ne_zero)
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, min (φ₀ x) (φR x) :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun x _ ↦ le_min (hφ₀_nn x) (hφR_nn x)) ⟨0, Set.left_mem_Icc.mpr zero_le_one, hpos0⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at hint_pos
  exact hint_pos.trans_le (setIntegral_le_integral (hφ₀_int.inf hφR_int)
    (.of_forall fun x ↦ le_min (hφ₀_nn x) (hφR_nn x)))

/-- **Remark 1, impossibility of vanishing $L^2$ score error at fixed separation $R \ne 0$
(Section 2, lines 406–410)**:
for any fixed nonzero separation $R \ne 0$, there exists a threshold $\varepsilon_0 > 0$ such that
for all $0 < \varepsilon < \varepsilon_0$, no score function $s : \mathbb{R} \to \mathbb{R}$ can
simultaneously satisfy an $\varepsilon$-$L^2$ error with respect to both $\mathcal{N}(0, 1)$ and
$\mathcal{N}(R, 1)$. -/
theorem remark_no_fixed_radius_vanishing_l2 {R : ℝ} (hR : R ≠ 0) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ¬ ∃ s : ℝ → ℝ,
        SatisfiesLpError s (gaussianReal 0 1) ε 2 ∧
        SatisfiesLpError s (gaussianReal R 1) ε 2 := by
  set c : ℝ := (1 - totalVariation (gaussianReal 0 1) (gaussianReal R 1)) * (R ^ 2 / 2)
  have hc : 0 < c := mul_pos (remark_one_sub_totalVariation_pos R) (by positivity)
  refine ⟨Real.sqrt (c / 2), Real.sqrt_pos.mpr (half_pos hc), fun {ε} hε hεlt ⟨s, hs0, hsR⟩ ↦ ?_⟩
  have hε_sq : ε ^ 2 < c / 2 := (Real.lt_sqrt hε.le).mp hεlt
  have hfn0 : (fun x : ℝ ↦ ‖s x - trueScore (gaussianReal 0 1) x‖ ^ (2 : ℝ)) =
      fun x : ℝ ↦ |s x + x| ^ 2 := by
    ext x; rw [trueScore_gaussianReal_zero_one, sub_neg_eq_add, Real.norm_eq_abs, Real.rpow_two]
  have hfnR : (fun x : ℝ ↦ ‖s x - trueScore (gaussianReal R 1) x‖ ^ (2 : ℝ)) =
      fun x : ℝ ↦ |s x + x - R| ^ 2 := by
    ext x; rw [trueScore_gaussianReal_one, Real.norm_eq_abs, Real.rpow_two,
      show s x - -(x - R) = s x + x - R by ring]
  obtain ⟨hint0, hbound0⟩ := satisfiesLpError_iff.mp hs0
  obtain ⟨hintR, hboundR⟩ := satisfiesLpError_iff.mp hsR
  rw [hfn0] at hint0 hbound0
  rw [hfnR] at hintR hboundR
  have hsq0 : ∫ x, |s x + x| ^ 2 ∂(gaussianReal 0 1) ≤ ε ^ 2 := by
    have hnn : 0 ≤ ∫ x, |s x + x| ^ 2 ∂(gaussianReal 0 1) := integral_nonneg fun _ ↦ sq_nonneg _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / 2)) hbound0 zero_le_two
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel two_ne_zero, Real.rpow_one,
      Real.rpow_two] at hpow
  have hsqR : ∫ x, |s x + x - R| ^ 2 ∂(gaussianReal R 1) ≤ ε ^ 2 := by
    have hnn : 0 ≤ ∫ x, |s x + x - R| ^ 2 ∂(gaussianReal R 1) := integral_nonneg fun _ ↦ sq_nonneg _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn (1 / 2)) hboundR zero_le_two
    rwa [← Real.rpow_mul hnn, one_div_mul_cancel two_ne_zero, Real.rpow_one,
      Real.rpow_two] at hpow
  have hsum : c ≤ (∫ x, |s x + x| ^ 2 ∂(gaussianReal 0 1)) +
      ∫ x, |s x + x - R| ^ 2 ∂(gaussianReal R 1) := remark_l2_error_sum_ge R hint0 hintR
  linarith

end MainResults

end Papers.arxiv_2607_19004
