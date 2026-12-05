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

public import Papers.arxiv_2607_14073.LargeDeviationAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Vacuum Limit and Ensemble-Independent Gumbel Extreme-Value Scaling

Vacuum specialization $\bar{\rho}_+ = 0$, exact tail identity and Mills-ratio asymptotics for
`erfcHalfTail`, exact asymptotic equivalence between annealed and quenched vacuum large-deviation
functions, and ensemble-independent convergence to the Gumbel distribution (`arXiv:2607.14073v1`,
`letter.tex`, lines 303--307, Eq. (E.18)).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real
open scoped Interval

private lemma tendsto_exp_neg_sq_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2 / c)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hc)).congr fun u ↦ by dsimp; ring)

/-! ## Vacuum Limit $\bar{\rho}_+ = 0$ & Ensemble-Independent Gumbel Convergence -/

/-- Exact vacuum specialization ($\bar{r}_+ = 0$) of `chiAnnealed` (`letter.tex`, line 303). -/
theorem chiAnnealed_vacuum (rMinus ξ B : ℝ) :
    chiAnnealed rMinus 0 ξ B = rMinus * (Real.exp B - 1) * erfcHalfTail ξ := by
  rw [chiAnnealed_def]; ring

/-- Vacuum specialization ($\bar{r}_+ = 0$) of `tracerAnnealedLDF` (`letter.tex`, line 303). -/
theorem tracerAnnealedLDF_vacuum {rMinus : ℝ} (hm : 0 ≤ rMinus) (ξ : ℝ) :
    tracerAnnealedLDF rMinus 0 ξ = rMinus * erfcHalfTail ξ := by
  rw [tracerAnnealedLDF_def]; simp [Real.sq_sqrt (mul_nonneg hm (erfcHalfTail_pos ξ).le)]

/-- Vacuum specialization ($\bar{r}_+ = 0$) of `chiQuenched` (`letter.tex`, line 303). -/
theorem chiQuenched_vacuum (rMinus ξ B : ℝ) :
    chiQuenched rMinus 0 ξ B = rMinus * (∫ u in Ioi ξ, chiQuenchedIntegrand B u) := by
  rw [chiQuenched_def]; ring

/-- Gumbel location $\langle z_t\rangle \simeq \sqrt{2t\ln t}$ (`letter.tex`, Eq. (E.18)). -/
def gumbelLocation (t : ℝ) : ℝ := √(2 * t * Real.log t)

theorem gumbelLocation_def (t : ℝ) : gumbelLocation t = √(2 * t * Real.log t) := by
  rw [gumbelLocation]

/-- Gumbel scale parameter $\beta_t = \sqrt{2t / \ln t}$ (`letter.tex`, Eq. (E.18)). -/
def gumbelScale (t : ℝ) : ℝ := √(2 * t / Real.log t)

theorem gumbelScale_def (t : ℝ) : gumbelScale t = √(2 * t / Real.log t) := by rw [gumbelScale]

theorem gumbelLocation_pos {t : ℝ} (ht : 1 < t) : 0 < gumbelLocation t := by
  rw [gumbelLocation_def]; exact Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos ht))

theorem gumbelScale_pos {t : ℝ} (ht : 1 < t) : 0 < gumbelScale t := by
  rw [gumbelScale_def]; exact Real.sqrt_pos.mpr (div_pos (by linarith) (Real.log_pos ht))

/-- Exact Gumbel variance $\frac{\pi^2}{6}\beta_t^2 = \frac{\pi^2 t}{3\ln t}$ for $t > 1$
(`letter.tex`, Eq. (E.18)). -/
theorem gumbel_variance_eq {t : ℝ} (ht : 1 < t) :
    (π ^ 2 / 6) * (gumbelScale t) ^ 2 = π ^ 2 * t / (3 * Real.log t) := by
  have hlog : 0 < Real.log t := Real.log_pos ht
  rw [gumbelScale_def, Real.sq_sqrt (div_nonneg (by linarith) hlog.le)]
  field_simp [hlog.ne']; ring

/-- Exact integration-by-parts identity for the Gaussian tail integral:
$\int_\xi^\infty H(u)\,\mathrm{d}u = \frac{1}{\sqrt{\pi}}\mathrm{e}^{-\xi^2/4} - \xi H(\xi)$. -/
theorem erfcHalfTail_eq_exp_sub_mul (ξ : ℝ) :
    erfcHalfTail ξ = (1 / √π) * Real.exp (-ξ ^ 2 / 4) - ξ * erfcHalf ξ := by
  have hd : ∀ u ∈ Ici ξ, HasDerivAt
      (fun t : ℝ ↦ -(1 / √π) * Real.exp (-t ^ 2 / 4) + t * erfcHalf t) (erfcHalf u) u :=
    fun u _ ↦ by
      have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 4) (-u / 2) u :=
        ((hasDerivAt_pow 2 u).neg.div_const 4).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_exp _).comp u hq).const_mul (-(1 / √π))).add
        ((hasDerivAt_id u).mul (hasDerivAt_erfcHalf u))).congr_deriv (by dsimp only [id_eq]; ring)
  have hlim : Tendsto (fun t : ℝ ↦ -(1 / √π) * Real.exp (-t ^ 2 / 4) + t * erfcHalf t)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(1 / √π) * Real.exp (-t ^ 2 / 4)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_sq_div (by norm_num : (0 : ℝ) < 4)).const_mul (-(1 / √π))
    have h2 : Tendsto (fun t : ℝ ↦ t * erfcHalf t) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
        (tendsto_exp_neg_sq_div (by norm_num : (0 : ℝ) < 8))
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            exact mul_nonneg ht (erfcHalf_nonneg t))
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            have ha := mul_le_mul_of_nonneg_left (erfcHalf_le_half_exp_neg_sq ht) ht
            have hb : t / 2 ≤ Real.exp (t ^ 2 / 8) :=
              (by nlinarith [sq_nonneg (t - 2)] : t / 2 ≤ t ^ 2 / 8 + 1).trans
                (Real.add_one_le_exp (t ^ 2 / 8))
            have hc := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-t ^ 2 / 4)).le
            rw [← Real.exp_add, show t ^ 2 / 8 + -t ^ 2 / 4 = -t ^ 2 / 8 by ring] at hc
            linarith [show t * ((1 / 2 : ℝ) * Real.exp (-t ^ 2 / 4)) =
              (t / 2) * Real.exp (-t ^ 2 / 4) by ring])
    simpa using h1.add h2
  rw [erfcHalfTail_def]
  linarith [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun u _ ↦ erfcHalf_nonneg u) hlim]

/-- Sharp Mills-ratio asymptotic $\xi^2 \mathrm{e}^{\xi^2/4}\int_\xi^\infty H(u)\,\mathrm{d}u
\to 2/\sqrt{\pi}$ as $\xi \to +\infty$ (`letter.tex`, line 305). -/
theorem tendsto_sq_mul_exp_mul_erfcHalfTail :
    Tendsto (fun ξ : ℝ ↦ ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * erfcHalfTail ξ) atTop (𝓝 (2 / √π)) := by
  let h₁ : ℝ → ℝ := fun u ↦ (1 / √π) * Real.exp (-u ^ 2 / 4) * (1 / u - 2 / u ^ 3)
  let h₂ : ℝ → ℝ := fun u ↦ (1 / √π) * Real.exp (-u ^ 2 / 4) * (1 / u - 2 / u ^ 3 + 12 / u ^ 5)
  have hhe : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / √π) * Real.exp (-t ^ 2 / 4))
      ((1 / √π) * (Real.exp (-u ^ 2 / 4) * (-u / 2))) u := fun u ↦
    ((Real.hasDerivAt_exp _).comp u
      (((hasDerivAt_pow 2 u).neg.div_const 4).congr_deriv (by ring))).const_mul (1 / √π)
  have hd_inv3 : ∀ {u : ℝ}, u ≠ 0 → HasDerivAt (fun t : ℝ ↦ 2 / t ^ 3) (-6 / u ^ 4) u :=
    fun {u} hu ↦ by
      have h1 := ((hasDerivAt_pow 3 u).inv (pow_ne_zero 3 hu)).const_mul 2
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp; rw [div_eq_mul_inv])).congr_deriv ?_
      field_simp [hu]; ring
  have hd_inv5 : ∀ {u : ℝ}, u ≠ 0 → HasDerivAt (fun t : ℝ ↦ 12 / t ^ 5) (-60 / u ^ 6) u :=
    fun {u} hu ↦ by
      have h1 := ((hasDerivAt_pow 5 u).inv (pow_ne_zero 5 hu)).const_mul 12
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp; rw [div_eq_mul_inv])).congr_deriv ?_
      field_simp [hu]; ring
  have hhd₁ : ∀ u > (0 : ℝ), HasDerivAt (fun x ↦ h₁ x - erfcHalf x)
      ((6 / (√π * u ^ 4)) * Real.exp (-u ^ 2 / 4)) u := fun u hu ↦ by
    have hr : HasDerivAt (fun t : ℝ ↦ 1 / t - 2 / t ^ 3) (-1 / u ^ 2 + 6 / u ^ 4) u := by
      have d1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / u ^ 2) u := by
        simpa [one_div] using (hasDerivAt_inv hu.ne').congr_deriv (by ring)
      exact (d1.sub (hd_inv3 hu.ne')).congr_deriv (by ring)
    exact (((hhe u).mul hr).sub (hasDerivAt_erfcHalf u)).congr_deriv (by field_simp [hu.ne']; ring)
  have hhd₂ : ∀ u > (0 : ℝ), HasDerivAt (fun x ↦ h₂ x - erfcHalf x)
      (-(60 / (√π * u ^ 6)) * Real.exp (-u ^ 2 / 4)) u := fun u hu ↦ by
    have hadd := (hhd₁ u hu).add ((hhe u).mul (hd_inv5 hu.ne'))
    exact (hadd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp [h₁, h₂]; ring)).congr_deriv (by field_simp [hu.ne']; ring)
  have hlim_c : ∀ (c : ℝ) (k : ℕ), k ≠ 0 → Tendsto (fun u : ℝ ↦ c / u ^ k) atTop (𝓝 0) :=
    fun c k hk ↦ (tendsto_const_nhds (x := c)).div_atTop (tendsto_pow_atTop hk)
  have hlim₁ : Tendsto (fun u ↦ h₁ u - erfcHalf u) atTop (𝓝 0) := by
    have hr : Tendsto (fun u : ℝ ↦ 1 / u - 2 / u ^ 3) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).sub
        (hlim_c 2 3 (by norm_num))
    simpa [h₁] using (((tendsto_exp_neg_sq_div (by norm_num : (0 : ℝ) < 4)).const_mul
      (1 / √π)).mul hr).sub tendsto_erfcHalf_atTop
  have hlim₂ : Tendsto (fun u ↦ h₂ u - erfcHalf u) atTop (𝓝 0) := by
    have hr : Tendsto (fun u : ℝ ↦ 1 / u - 2 / u ^ 3 + 12 / u ^ 5) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).sub
        (hlim_c 2 3 (by norm_num))).add (hlim_c 12 5 (by norm_num))
    simpa [h₂] using (((tendsto_exp_neg_sq_div (by norm_num : (0 : ℝ) < 4)).const_mul
      (1 / √π)).mul hr).sub tendsto_erfcHalf_atTop
  have hmono₁ : MonotoneOn (fun x ↦ h₁ x - erfcHalf x) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
      (fun x hx ↦ (hhd₁ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hhd₁ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hhd₁ x (interior_subset hx)).deriv]
                     have : 0 < x := interior_subset hx; positivity)
  have hanti₂ : AntitoneOn (fun x ↦ h₂ x - erfcHalf x) (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
      (fun x hx ↦ (hhd₂ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hhd₂ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hhd₂ x (interior_subset hx)).deriv]; have : 0 < x := interior_subset hx
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le)
  have hL : Tendsto (fun ξ : ℝ ↦ 2 / √π - 12 / (√π * ξ ^ 2)) atTop (𝓝 (2 / √π)) := by
    have h0 : Tendsto (fun ξ : ℝ ↦ (12 / √π) / ξ ^ 2) atTop (𝓝 0) :=
      hlim_c (12 / √π) 2 (by norm_num)
    simpa only [sub_zero] using (tendsto_const_nhds (x := 2 / √π)).sub
      (h0.congr fun ξ ↦ by rw [div_div])
  have hexp_cancel : ∀ ξ : ℝ, Real.exp (ξ ^ 2 / 4) * Real.exp (-ξ ^ 2 / 4) = 1 := fun ξ ↦ by
    rw [← Real.exp_add, show ξ ^ 2 / 4 + -ξ ^ 2 / 4 = 0 by ring, Real.exp_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL (tendsto_const_nhds (x := 2 / √π)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    have hle : erfcHalf ξ ≤ h₂ ξ := by
      have : 0 ≤ h₂ ξ - erfcHalf ξ := le_of_tendsto hlim₂ (by
        filter_upwards [eventually_ge_atTop ξ] with u hu; exact hanti₂ hξ (lt_of_lt_of_le hξ hu) hu)
      linarith
    rw [erfcHalfTail_eq_exp_sub_mul]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hξ.le)
      (by positivity : 0 ≤ ξ ^ 2 * Real.exp (ξ ^ 2 / 4))
    have hπ : √π ≠ 0 := by positivity
    have h2 : ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) - ξ * h₂ ξ) =
        2 / √π - 12 / (√π * ξ ^ 2) := by
      dsimp [h₂]; rw [show ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) -
        ξ * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) * (1 / ξ - 2 / ξ ^ 3 + 12 / ξ ^ 5))) =
        (Real.exp (ξ ^ 2 / 4) * Real.exp (-ξ ^ 2 / 4)) *
          (ξ ^ 2 * (1 / √π) * (1 - ξ * (1 / ξ - 2 / ξ ^ 3 + 12 / ξ ^ 5))) by ring,
        hexp_cancel, one_mul]; field_simp [hξ.ne', hπ]; ring
    linarith [show ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) -
      ξ * erfcHalf ξ) =
      ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4)) -
        ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * (ξ * erfcHalf ξ) by ring,
      show ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) - ξ * h₂ ξ) =
        ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4)) -
          ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * (ξ * h₂ ξ) by ring]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    have hge : h₁ ξ ≤ erfcHalf ξ := by
      have : h₁ ξ - erfcHalf ξ ≤ 0 := ge_of_tendsto hlim₁ (by
        filter_upwards [eventually_ge_atTop ξ] with u hu; exact hmono₁ hξ (lt_of_lt_of_le hξ hu) hu)
      linarith
    rw [erfcHalfTail_eq_exp_sub_mul]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge hξ.le)
      (by positivity : 0 ≤ ξ ^ 2 * Real.exp (ξ ^ 2 / 4))
    have hπ : √π ≠ 0 := by positivity
    have h2 : ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) - ξ * h₁ ξ) =
        2 / √π := by
      dsimp [h₁]; rw [show ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) -
        ξ * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) * (1 / ξ - 2 / ξ ^ 3))) =
        (Real.exp (ξ ^ 2 / 4) * Real.exp (-ξ ^ 2 / 4)) *
          (ξ ^ 2 * (1 / √π) * (1 - ξ * (1 / ξ - 2 / ξ ^ 3))) by ring,
        hexp_cancel, one_mul]; field_simp [hξ.ne', hπ]; ring
    linarith [show ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) -
      ξ * erfcHalf ξ) =
      ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4)) -
        ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * (ξ * erfcHalf ξ) by ring,
      show ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4) - ξ * h₁ ξ) =
        ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * ((1 / √π) * Real.exp (-ξ ^ 2 / 4)) -
          ξ ^ 2 * Real.exp (ξ ^ 2 / 4) * (ξ * h₁ ξ) by ring]

/-- Refined Gumbel centering sequence $m_t(\bar{r}_-) = \sqrt{2t\ln t - 4t\ln\ln t +
4t\ln(\bar{r}_- / \sqrt{\pi})}$ (`letter.tex`, Eq. (E.18)). -/
def gumbelCentering (rMinus t : ℝ) : ℝ :=
  √(2 * t * Real.log t - 4 * t * Real.log (Real.log t) + 4 * t * Real.log (rMinus / √π))

theorem gumbelCentering_def (rMinus t : ℝ) :
    gumbelCentering rMinus t =
      √(2 * t * Real.log t - 4 * t * Real.log (Real.log t) + 4 * t * Real.log (rMinus / √π)) := by
  rw [gumbelCentering]

private lemma tendsto_log_div_self : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1 : Real.log x = 2 * Real.log (√x) := by rw [Real.log_sqrt (by linarith)]; ring
    have h2 : Real.log (√x) ≤ √x := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x))]
    rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ x), Real.sqrt_nonneg x]

private lemma tendsto_gumbelQ_div (rMinus : ℝ) :
    Tendsto (fun t : ℝ ↦
      (2 * Real.log t - 4 * Real.log (Real.log t) + 4 * Real.log (rMinus / √π)) /
        (2 * Real.log t)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ 2 * (Real.log (Real.log t) / Real.log t)) atTop (𝓝 0) := by
    simpa using (tendsto_log_div_self.comp Real.tendsto_log_atTop).const_mul 2
  have h2 : Tendsto (fun t : ℝ ↦ 2 * Real.log (rMinus / √π) / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 : Tendsto (fun t : ℝ ↦ (1 : ℝ) - 2 * (Real.log (Real.log t) / Real.log t) +
      2 * Real.log (rMinus / √π) / Real.log t) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).add h2
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hl : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  field_simp [hl]; ring

/-- Asymptotic equivalence `gumbelCentering rMinus t / gumbelLocation t → 1` as $t \to +\infty$. -/
theorem tendsto_gumbelCentering_div_gumbelLocation (rMinus : ℝ) :
    Tendsto (fun t : ℝ ↦ gumbelCentering rMinus t / gumbelLocation t) atTop (𝓝 1) := by
  have hq := tendsto_gumbelQ_div rMinus
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hq
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_order.mp hq).1 0 zero_lt_one] with t ht hqpos
  dsimp only [Function.comp_apply]
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hnum : 0 ≤ 2 * Real.log t - 4 * Real.log (Real.log t) + 4 * Real.log (rMinus / √π) := by
    have := (div_pos_iff_of_pos_right (by positivity : 0 < 2 * Real.log t)).mp hqpos; linarith
  rw [gumbelCentering_def, gumbelLocation_def, ← Real.sqrt_div (by nlinarith)]
  congr 1; field_simp [ht0.ne', hl.ne']

private lemma tendsto_gumbelArg_atTop (rMinus y : ℝ) :
    Tendsto (fun t : ℝ ↦ (gumbelCentering rMinus t + gumbelScale t * y) / √t) atTop atTop := by
  have hq := tendsto_gumbelQ_div rMinus
  have h1 : Tendsto (fun t : ℝ ↦ √(Real.log t) - 2 * |y| / √(Real.log t)) atTop atTop := by
    have h0 : Tendsto (fun t : ℝ ↦ 2 * |y| / √(Real.log t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    exact ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).atTop_add h0.neg).congr fun t ↦ by
      dsimp; ring
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    (tendsto_order.mp hq).1 (1 / 2) (by norm_num)] with t ht hqhalf
  have ht1 : 1 < t := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) ht
  have ht0 : 0 < t := by linarith
  have hl : 1 < Real.log t := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) ht
  have hqge : Real.log t ≤ 2 * Real.log t - 4 * Real.log (Real.log t) +
      4 * Real.log (rMinus / √π) := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * Real.log t)).mp hqhalf.le; linarith
  rw [gumbelCentering_def, gumbelScale_def, add_div]
  have hA : √(Real.log t) ≤
      √(2 * t * Real.log t - 4 * t * Real.log (Real.log t) +
        4 * t * Real.log (rMinus / √π)) / √t := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr ht0), ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hB : -(2 * |y| / √(Real.log t)) ≤ √(2 * t / Real.log t) * y / √t := by
    have heq : √(2 * t / Real.log t) * y / √t = √(2 / Real.log t) * y := by
      rw [show 2 * t / Real.log t = t * (2 / Real.log t) by ring, Real.sqrt_mul ht0.le]
      field_simp [(Real.sqrt_pos.mpr ht0).ne']
    rw [heq]
    have hle : √(2 / Real.log t) ≤ 2 / √(Real.log t) := by
      rw [Real.sqrt_div (by norm_num)]
      exact div_le_div_of_nonneg_right (by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num))
        (Real.sqrt_nonneg _)
    have h3 := neg_abs_le (√(2 / Real.log t) * y)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    have h4 := mul_le_mul_of_nonneg_right hle (abs_nonneg y)
    linarith [show 2 / √(Real.log t) * |y| = 2 * |y| / √(Real.log t) by ring]
  linarith

private lemma gumbelArg_sq_eq {rMinus y t : ℝ} (ht : 1 < t)
    (hq : 0 ≤ 2 * Real.log t - 4 * Real.log (Real.log t) + 4 * Real.log (rMinus / √π)) :
    let q := 2 * Real.log t - 4 * Real.log (Real.log t) + 4 * Real.log (rMinus / √π)
    ((gumbelCentering rMinus t + gumbelScale t * y) / √t) ^ 2 =
      q + 4 * y * √(q / (2 * Real.log t)) + 2 * y ^ 2 / Real.log t := by
  intro q
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hξ : (gumbelCentering rMinus t + gumbelScale t * y) / √t = √q + y * √(2 / Real.log t) := by
    rw [gumbelCentering_def, gumbelScale_def, add_div,
      show 2 * t * Real.log t - 4 * t * Real.log (Real.log t) + 4 * t * Real.log (rMinus / √π) =
        t * q by dsimp [q]; ring,
      show 2 * t / Real.log t = t * (2 / Real.log t) by ring,
      Real.sqrt_mul ht0.le, Real.sqrt_mul ht0.le]
    field_simp [(Real.sqrt_pos.mpr ht0).ne']
  rw [hξ, add_sq, Real.sq_sqrt hq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.log t)]
  have hprod : √q * √(2 / Real.log t) = 2 * √(q / (2 * Real.log t)) := by
    rw [← Real.sqrt_mul hq, show q * (2 / Real.log t) = 4 * (q / (2 * Real.log t)) by
      field_simp [hl.ne']; ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show 2 * √q * (y * √(2 / Real.log t)) = 2 * y * (√q * √(2 / Real.log t)) by ring, hprod]
  ring

private lemma tendsto_vacuum_annealed_rate {rMinus : ℝ} (hm : 0 < rMinus) (y : ℝ) :
    Tendsto (fun t : ℝ ↦ √t * tracerAnnealedLDF rMinus 0
      ((gumbelCentering rMinus t + gumbelScale t * y) / √t)) atTop (𝓝 (Real.exp (-y))) := by
  let q : ℝ → ℝ := fun t ↦ 2 * Real.log t - 4 * Real.log (Real.log t) + 4 * Real.log (rMinus / √π)
  let ξ : ℝ → ℝ := fun t ↦ (gumbelCentering rMinus t + gumbelScale t * y) / √t
  have hq := tendsto_gumbelQ_div rMinus
  have hξ_top : Tendsto ξ atTop atTop := tendsto_gumbelArg_atTop rMinus y
  have hrat_sq : Tendsto (fun t ↦ 2 * Real.log t / ξ t ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t ↦ ξ t ^ 2 / (2 * Real.log t)) atTop (𝓝 1) := by
      have hcross : Tendsto (fun t ↦ 2 * y * √(q t / (2 * Real.log t)) / Real.log t)
          atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 1).comp hq |>.const_mul (2 * y)).div_atTop
          Real.tendsto_log_atTop
      have hrem : Tendsto (fun t ↦ y ^ 2 / (Real.log t) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          Real.tendsto_log_atTop)
      have hsum : Tendsto (fun t ↦ q t / (2 * Real.log t) +
          2 * y * √(q t / (2 * Real.log t)) / Real.log t + y ^ 2 / (Real.log t) ^ 2)
          atTop (𝓝 1) := by simpa using (hq.add hcross).add hrem
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        (tendsto_order.mp hq).1 0 zero_lt_one] with t ht hqp
      have hl : 0 < Real.log t := Real.log_pos ht
      have hqnn : 0 ≤ q t := by
        have := (div_pos_iff_of_pos_right (by positivity : 0 < 2 * Real.log t)).mp hqp; linarith
      rw [gumbelArg_sq_eq ht hqnn]; field_simp [hl.ne']; ring
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div hinv one_ne_zero).congr' (by
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        hξ_top.eventually (eventually_gt_atTop (1 : ℝ))] with t ht hξ1
      dsimp only [Pi.div_apply]
      have : ξ t ≠ 0 := by linarith
      have : Real.log t ≠ 0 := (Real.log_pos ht).ne'
      field_simp)
  have hexp_rem : Tendsto (fun t ↦ Real.exp (-y * √(q t / (2 * Real.log t)) -
      y ^ 2 / (2 * Real.log t))) atTop (𝓝 (Real.exp (-y))) := by
    have h1 : Tendsto (fun t ↦ -y * √(q t / (2 * Real.log t))) atTop (𝓝 (-y)) := by
      simpa using ((Real.continuous_sqrt.tendsto 1).comp hq).const_mul (-y)
    have h2 : Tendsto (fun t ↦ y ^ 2 / (2 * Real.log t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
    exact (Real.continuous_exp.tendsto _).comp (by simpa using h1.sub h2)
  have hprod : Tendsto (fun t ↦ (ξ t ^ 2 * Real.exp (ξ t ^ 2 / 4) * erfcHalfTail (ξ t)) *
      ((√π / 2) * (2 * Real.log t / ξ t ^ 2) *
        Real.exp (-y * √(q t / (2 * Real.log t)) - y ^ 2 / (2 * Real.log t))))
      atTop (𝓝 (Real.exp (-y))) := by
    have hL : (2 / √π) * ((√π / 2) * 1 * Real.exp (-y)) = Real.exp (-y) := by
      have hπ : √π ≠ 0 := by positivity
      field_simp [hπ]
    rw [← hL]
    exact (tendsto_sq_mul_exp_mul_erfcHalfTail.comp hξ_top).mul
      ((hrat_sq.const_mul (√π / 2)).mul hexp_rem)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_order.mp hq).1 0 zero_lt_one,
    hξ_top.eventually (eventually_gt_atTop (1 : ℝ))] with t ht hqp hξ1
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hqnn : 0 ≤ q t := by
    have := (div_pos_iff_of_pos_right (by positivity : 0 < 2 * Real.log t)).mp hqp; linarith
  have hexp_eval : Real.exp (ξ t ^ 2 / 4) *
      Real.exp (-y * √(q t / (2 * Real.log t)) - y ^ 2 / (2 * Real.log t)) =
      √t / Real.log t * (rMinus / √π) := by
    rw [← Real.exp_add, gumbelArg_sq_eq ht hqnn, show (q t + 4 * y * √(q t / (2 * Real.log t)) +
      2 * y ^ 2 / Real.log t) / 4 + (-y * √(q t / (2 * Real.log t)) - y ^ 2 / (2 * Real.log t)) =
      Real.log (√t) - Real.log (Real.log t) + Real.log (rMinus / √π) by
        dsimp [q]; rw [Real.log_sqrt ht0.le]; ring,
      Real.exp_add, Real.exp_sub, Real.exp_log (Real.sqrt_pos.mpr ht0), Real.exp_log hl,
      Real.exp_log (by positivity : 0 < rMinus / √π)]
  rw [tracerAnnealedLDF_vacuum hm.le]
  have hπ : √π ≠ 0 := by positivity
  have hξne : ξ t ≠ 0 := by linarith
  calc (ξ t ^ 2 * Real.exp (ξ t ^ 2 / 4) * erfcHalfTail (ξ t)) *
        ((√π / 2) * (2 * Real.log t / ξ t ^ 2) *
          Real.exp (-y * √(q t / (2 * Real.log t)) - y ^ 2 / (2 * Real.log t)))
      = (Real.exp (ξ t ^ 2 / 4) *
          Real.exp (-y * √(q t / (2 * Real.log t)) - y ^ 2 / (2 * Real.log t))) *
        (ξ t ^ 2 * (√π / 2) * (2 * Real.log t / ξ t ^ 2) * erfcHalfTail (ξ t)) := by ring
    _ = √t * (rMinus * erfcHalfTail (ξ t)) := by
        rw [hexp_eval]; field_simp [hπ, hξne, hl.ne']

/-- Vacuum annealed Gumbel extreme-value convergence (`letter.tex`, lines 305--307, Eq. (E.18)):
for every $\bar{r}_- > 0$ and $y \in \mathbb{R}$,
$\exp(-\sqrt{t}\,\phi_{\mathcal{A}}^{\mathrm{tp}}(\bar{r}_-, 0, (m_t + \beta_t y)/\sqrt{t}))
\to \exp(-\mathrm{e}^{-y})$ as $t \to +\infty$. -/
theorem tendsto_vacuum_annealed_cdf_gumbel {rMinus : ℝ} (hm : 0 < rMinus) (y : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-√t * tracerAnnealedLDF rMinus 0
      ((gumbelCentering rMinus t + gumbelScale t * y) / √t)))
      atTop (𝓝 (Real.exp (-Real.exp (-y)))) :=
  ((Real.continuous_exp.tendsto _).comp (tendsto_vacuum_annealed_rate hm y).neg).congr fun t ↦ by
    dsimp only [Function.comp_apply, Pi.neg_apply]; rw [neg_mul]

/-- Vacuum quenched tracer LDF $\phi_{\mathcal{Q}}^{\mathrm{tp}}(\bar{r}_-, 0, \xi) =
-\inf_{B \in \mathbb{R}} \chi_{\mathcal{Q}}(\bar{r}_-, 0, \xi, B)$ (`letter.tex`, line 303). -/
def tracerQuenchedLDFVacuum (rMinus ξ : ℝ) : ℝ :=
  -sInf (Set.range fun B : ℝ ↦ chiQuenched rMinus 0 ξ B)

theorem tracerQuenchedLDFVacuum_def (rMinus ξ : ℝ) :
    tracerQuenchedLDFVacuum rMinus ξ =
      -sInf (Set.range fun B : ℝ ↦ chiQuenched rMinus 0 ξ B) := by
  rw [tracerQuenchedLDFVacuum]

private lemma neg_log_one_sub_erfcHalf_le {ξ u : ℝ} (hu : ξ < u) :
    -Real.log (1 - erfcHalf u) ≤ (1 - erfcHalf ξ)⁻¹ * erfcHalf u := by
  have h1m : 0 < 1 - erfcHalf ξ := sub_pos.mpr (erfcHalf_lt_one ξ)
  have hpos : 0 < 1 - erfcHalf u := sub_pos.mpr (erfcHalf_lt_one u)
  have hle : 1 - erfcHalf ξ ≤ 1 - erfcHalf u := sub_le_sub_left (strictAnti_erfcHalf hu).le 1
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hdiv : (1 - erfcHalf u)⁻¹ - 1 = erfcHalf u / (1 - erfcHalf u) := by
    field_simp [hpos.ne']; ring
  have hbd : erfcHalf u / (1 - erfcHalf u) ≤ (1 - erfcHalf ξ)⁻¹ * erfcHalf u := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h1m hle) (erfcHalf_nonneg u)
  linarith

private lemma integrableOn_neg_log_one_sub_erfcHalf (ξ : ℝ) :
    IntegrableOn (fun u : ℝ ↦ -Real.log (1 - erfcHalf u)) (Ioi ξ) := by
  refine ((integrableOn_erfcHalf_Ioi ξ).const_mul (1 - erfcHalf ξ)⁻¹).mono' ?_ ?_
  · exact ((continuous_const.sub continuous_erfcHalf).log
      fun u ↦ (sub_pos.mpr (erfcHalf_lt_one u)).ne').neg.aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
    have hnn : 0 ≤ -Real.log (1 - erfcHalf u) :=
      neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr (erfcHalf_lt_one u)).le
        (by linarith [erfcHalf_nonneg u]))
    rw [Real.norm_of_nonneg hnn]
    exact neg_log_one_sub_erfcHalf_le (mem_Ioi.mp hu)

/-- Closed-form integral evaluation of the vacuum quenched tracer LDF
$\phi_{\mathcal{Q}}^{\mathrm{tp}}(\bar{r}_-, 0, \xi) =
\bar{r}_- \int_\xi^\infty -\ln(1 - H(u))\,\mathrm{d}u$ for $\bar{r}_- \ge 0$. -/
theorem tracerQuenchedLDFVacuum_eq {rMinus : ℝ} (hm : 0 ≤ rMinus) (ξ : ℝ) :
    tracerQuenchedLDFVacuum rMinus ξ = rMinus * ∫ u in Ioi ξ, -Real.log (1 - erfcHalf u) := by
  rw [tracerQuenchedLDFVacuum_def, neg_eq_iff_eq_neg]
  have hint : IntegrableOn (fun u : ℝ ↦ Real.log (1 - erfcHalf u)) (Ioi ξ) :=
    (integrableOn_neg_log_one_sub_erfcHalf ξ).neg.congr_fun
      (fun u _ ↦ by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioi
  have h1m : 0 < 1 - erfcHalf ξ := sub_pos.mpr (erfcHalf_lt_one ξ)
  have hlow : ∀ B : ℝ, -(rMinus * ∫ u in Ioi ξ, -Real.log (1 - erfcHalf u)) ≤
      chiQuenched rMinus 0 ξ B := fun B ↦ by
    rw [chiQuenched_vacuum, ← mul_neg, ← integral_neg]
    simp_rw [neg_neg]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint
      (integrableOn_chiQuenchedIntegrand B ξ) measurableSet_Ioi fun u _ ↦ ?_) hm
    rw [chiQuenchedIntegrand_def]
    exact Real.log_le_log (sub_pos.mpr (erfcHalf_lt_one u))
      (by nlinarith [Real.exp_pos B, erfcHalf_nonneg u])
  have hbdd : BddBelow (Set.range fun B : ℝ ↦ chiQuenched rMinus 0 ξ B) :=
    ⟨_, by rintro _ ⟨b, rfl⟩; exact hlow b⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) (by rintro _ ⟨B, rfl⟩; exact hlow B))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hupp : ∀ B : ℝ, chiQuenched rMinus 0 ξ B ≤
      -(rMinus * ∫ u in Ioi ξ, -Real.log (1 - erfcHalf u)) +
        rMinus * (Real.exp B / (1 - erfcHalf ξ)) * erfcHalfTail ξ := fun B ↦ by
    rw [chiQuenched_vacuum, erfcHalfTail_def]
    have hmono := setIntegral_mono_on (integrableOn_chiQuenchedIntegrand B ξ)
      (hint.add ((integrableOn_erfcHalf_Ioi ξ).const_mul (Real.exp B / (1 - erfcHalf ξ))))
      measurableSet_Ioi fun u hu ↦ by
        rw [chiQuenchedIntegrand_def]
        have hpos : 0 < 1 - erfcHalf u := sub_pos.mpr (erfcHalf_lt_one u)
        have hle : 1 - erfcHalf ξ ≤ 1 - erfcHalf u :=
          sub_le_sub_left (strictAnti_erfcHalf (mem_Ioi.mp hu)).le 1
        have hprod : 1 + (Real.exp B - 1) * erfcHalf u =
            (1 - erfcHalf u) * (1 + Real.exp B * erfcHalf u / (1 - erfcHalf u)) := by
          field_simp [hpos.ne']; ring
        have harg_pos : 0 < 1 + Real.exp B * erfcHalf u / (1 - erfcHalf u) :=
          add_pos_of_pos_of_nonneg zero_lt_one
            (div_nonneg (mul_nonneg (Real.exp_pos B).le (erfcHalf_nonneg u)) hpos.le)
        rw [hprod, Real.log_mul hpos.ne' harg_pos.ne']
        have hlog := Real.log_le_sub_one_of_pos harg_pos
        have hdiv : Real.exp B * erfcHalf u / (1 - erfcHalf u) ≤
            Real.exp B / (1 - erfcHalf ξ) * erfcHalf u := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (Real.exp_pos B).le h1m hle) (erfcHalf_nonneg u)
        dsimp only [Pi.add_apply]; linarith
    have hadd_int : (∫ u in Ioi ξ,
        (Real.log (1 - erfcHalf u) + Real.exp B / (1 - erfcHalf ξ) * erfcHalf u)) =
        -(∫ u in Ioi ξ, -Real.log (1 - erfcHalf u)) +
          Real.exp B / (1 - erfcHalf ξ) * ∫ u in Ioi ξ, erfcHalf u := by
      rw [integral_add hint ((integrableOn_erfcHalf_Ioi ξ).const_mul _), integral_const_mul,
        integral_neg, neg_neg]
    have hmono' : ∫ u in Ioi ξ, chiQuenchedIntegrand B u ≤
        -(∫ u in Ioi ξ, -Real.log (1 - erfcHalf u)) +
          Real.exp B / (1 - erfcHalf ξ) * ∫ u in Ioi ξ, erfcHalf u := hmono.trans_eq hadd_int
    have := mul_le_mul_of_nonneg_left hmono' hm; linarith
  have hlim : Tendsto (fun B : ℝ ↦ rMinus * (Real.exp B / (1 - erfcHalf ξ)) * erfcHalfTail ξ)
      atBot (𝓝 0) := by
    simpa [mul_div_assoc] using
      (((Real.tendsto_exp_atBot.div_const (1 - erfcHalf ξ)).const_mul rMinus).mul_const
        (erfcHalfTail ξ))
  obtain ⟨B, hB⟩ := ((tendsto_order.mp hlim).2 ε hε).exists
  exact ((csInf_le hbdd ⟨B, rfl⟩).trans (hupp B)).trans (by linarith)

/-- Ensemble-independence in the vacuum far right tail:
$\phi_{\mathcal{Q}}^{\mathrm{tp}}(\bar{r}_-, 0, \xi) /
\phi_{\mathcal{A}}^{\mathrm{tp}}(\bar{r}_-, 0, \xi) \to 1$ as $\xi \to +\infty$
(`letter.tex`, line 306). -/
theorem tendsto_tracerQuenchedLDFVacuum_div_annealed {rMinus : ℝ} (hm : 0 < rMinus) :
    Tendsto (fun ξ : ℝ ↦ tracerQuenchedLDFVacuum rMinus ξ / tracerAnnealedLDF rMinus 0 ξ)
      atTop (𝓝 1) := by
  have hupp_lim : Tendsto (fun ξ : ℝ ↦ (1 - erfcHalf ξ)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_erfcHalf_atTop).inv₀
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ))) hupp_lim
    (Eventually.of_forall fun ξ ↦ ?_) (Eventually.of_forall fun ξ ↦ ?_)
  · rw [tracerQuenchedLDFVacuum_eq hm.le, tracerAnnealedLDF_vacuum hm.le, erfcHalfTail_def,
      one_le_div (mul_pos hm (erfcHalfTail_def ξ ▸ erfcHalfTail_pos ξ))]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_erfcHalf_Ioi ξ)
      (integrableOn_neg_log_one_sub_erfcHalf ξ) measurableSet_Ioi fun u _ ↦ ?_) hm.le
    linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr (erfcHalf_lt_one u))]
  · rw [tracerQuenchedLDFVacuum_eq hm.le, tracerAnnealedLDF_vacuum hm.le, erfcHalfTail_def,
      div_le_iff₀ (mul_pos hm (erfcHalfTail_def ξ ▸ erfcHalfTail_pos ξ))]
    have hmono := setIntegral_mono_on (integrableOn_neg_log_one_sub_erfcHalf ξ)
      ((integrableOn_erfcHalf_Ioi ξ).const_mul (1 - erfcHalf ξ)⁻¹) measurableSet_Ioi
      fun _ hu ↦ neg_log_one_sub_erfcHalf_le (mem_Ioi.mp hu)
    rw [integral_const_mul] at hmono
    have := mul_le_mul_of_nonneg_left hmono hm.le; linarith

/-- Ensemble-independent vacuum quenched Gumbel extreme-value convergence (`letter.tex`,
lines 305--307, Eq. (E.18)):
$\exp(-\sqrt{t}\,\phi_{\mathcal{Q}}^{\mathrm{tp}}(\bar{r}_-, 0, (m_t + \beta_t y)/\sqrt{t}))
\to \exp(-\mathrm{e}^{-y})$ as $t \to +\infty$. -/
theorem tendsto_vacuum_quenched_cdf_gumbel {rMinus : ℝ} (hm : 0 < rMinus) (y : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-√t * tracerQuenchedLDFVacuum rMinus
      ((gumbelCentering rMinus t + gumbelScale t * y) / √t)))
      atTop (𝓝 (Real.exp (-Real.exp (-y)))) := by
  let ξ : ℝ → ℝ := fun t ↦ (gumbelCentering rMinus t + gumbelScale t * y) / √t
  have hrat := (tendsto_tracerQuenchedLDFVacuum_div_annealed hm).comp
    (tendsto_gumbelArg_atTop rMinus y)
  have hrate : Tendsto (fun t : ℝ ↦ √t * tracerQuenchedLDFVacuum rMinus (ξ t))
      atTop (𝓝 (Real.exp (-y))) := by
    have hmul : Tendsto (fun t ↦ (tracerQuenchedLDFVacuum rMinus (ξ t) /
        tracerAnnealedLDF rMinus 0 (ξ t)) * (√t * tracerAnnealedLDF rMinus 0 (ξ t)))
        atTop (𝓝 (Real.exp (-y))) := by
      simpa using hrat.mul (tendsto_vacuum_annealed_rate hm y)
    refine hmul.congr fun t ↦ ?_
    have hne : tracerAnnealedLDF rMinus 0 (ξ t) ≠ 0 := by
      rw [tracerAnnealedLDF_vacuum hm.le]; exact (mul_pos hm (erfcHalfTail_pos _)).ne'
    field_simp [hne]
  exact ((Real.continuous_exp.tendsto _).comp hrate.neg).congr fun t ↦ by
    dsimp only [Function.comp_apply, Pi.neg_apply]; rw [neg_mul]


/-- Joint non-degenerate domain witness verifying concrete physical parameters across annealed
minimax SCGFs, empty-vacuum sanity check, vacuum LDF evaluation, and Gumbel variance scaling
(`letter.tex`, lines 116--119, 303--307, Eq. (E.18)). -/
theorem largeDeviationAsymptotics_domain_witness :
    (∃ ξ B : ℝ, IsCriticalPoint2 (currentTrial (chiAnnealed (1 / 2) (1 / 4)) 1 2) ξ B ∧
        currentTrial (chiAnnealed (1 / 2) (1 / 4)) 1 2 ξ B =
          muAnnealedCurrent 1 (1 / 2) (1 / 4) 2) ∧
      muAnnealedCurrent 1 0 0 2 = 0 ∧
      tracerAnnealedLDF (renormDensity 1 (1 / 3)) (renormDensity 1 0) 0 = 1 / (2 * √π) ∧
      (π ^ 2 / 6) * (gumbelScale 2) ^ 2 = π ^ 2 * 2 / (3 * Real.log 2) := by
  refine ⟨exists_isCriticalPoint2_currentTrial_chiAnnealed
      (by norm_num) (by norm_num) (by norm_num) 2,
    muAnnealedCurrent_vacuum_zero 1 2, ?_, gumbel_variance_eq (by norm_num)⟩
  rw [renormDensity_zero_right, show renormDensity 1 (1 / 3) = 1 / 2 by
    rw [renormDensity_def]; norm_num, tracerAnnealedLDF_vacuum (by norm_num), erfcHalfTail_zero]
  ring

end Papers.arxiv_2607_14073
