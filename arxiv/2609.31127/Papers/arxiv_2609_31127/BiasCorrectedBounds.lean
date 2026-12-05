module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.Coupling
public import Papers.arxiv_2609_31127.SecondOrderRV

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2609_31127.GammaAndBinomial
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Bias-Corrected Hill Preparatory Bounds and Concentration Inequalities

Formalizes the preparatory bounds for the bias-corrected Hill estimator from Section 5.2 of
Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart, *Large and Moderate Deviations for
Conservative Tail-Index Estimation* (`arXiv:2609.31127`), under standard Lean axioms.

## Main declarations

* `qRho_nonneg`, `qRho_le_inv_abs`, `integral_qRho_expMeasure` (`\label{eq:qrho-bounds}`).
* `lem_signed_soc`, `lem_signed_soc_exists` (`\label{lem:signed-soc}`).
* `lem_ekn_concentration` (`\label{lem:ekn-concentration}`).
* `correctionTerm`, `correctionTerm_def`, `correctionTerm_apply`, `measurable_correctionTerm`,
  `lem_correction_concentration` (`\label{lem:correction-concentration}`).

## Source correspondence

Corresponds to `body.tex` lines 731–825.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Asymptotics

namespace Papers.arxiv_2609_31127

/-! ### 1. Bounds and Expectation of `qRho` (`\label{eq:qrho-bounds}`) -/

/-- Nonnegativity of $q_\rho(y)$ for $\rho < 0$ and $y \ge 0$ (`\label{eq:qrho-bounds}`). -/
lemma qRho_nonneg {ρ y : ℝ} (hρ : ρ < 0) (hy : 0 ≤ y) : 0 ≤ qRho ρ y := by
  rw [qRho_of_ne_zero hρ.ne]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg hρ.le hy))) hρ.le

/-- Uniform upper bound $q_\rho(y) \le |\rho|^{-1}$ for $\rho < 0$ (`\label{eq:qrho-bounds}`). -/
lemma qRho_le_inv_abs {ρ y : ℝ} (hρ : ρ < 0) : qRho ρ y ≤ |ρ|⁻¹ := by
  rw [qRho_of_ne_zero hρ.ne, abs_of_neg hρ]
  have h1 : (Real.exp (ρ * y) - 1) / ρ = (1 - Real.exp (ρ * y)) / (-ρ) := by
    field_simp [hρ.ne]; ring
  rw [h1, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (ρ * y)]) (neg_pos.mpr hρ).le

/-- Exact expectation $\mathbb{E}[q_\rho(\Delta)] = (1 - \rho)^{-1}$ for
$\Delta \sim \mathrm{Exp}(1)$ and $\rho < 0$ (`\label{eq:qrho-bounds}`). -/
theorem integral_qRho_expMeasure {ρ : ℝ} (hρ : ρ < 0) :
    ∫ y, qRho ρ y ∂(expMeasure 1) = (1 - ρ)⁻¹ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hint : Integrable (fun y : ℝ ↦ Real.exp (ρ * y)) (expMeasure 1) :=
    (integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith)
  have hmgf : ∫ y, Real.exp (ρ * y) ∂(expMeasure 1) = (1 - ρ)⁻¹ := by
    have h := mgf_id_expMeasure one_pos (show ρ < 1 by linarith)
    simpa [mgf, one_div] using h
  have hfn : qRho ρ = fun y ↦ (Real.exp (ρ * y) - 1) / ρ := funext (qRho_of_ne_zero hρ.ne)
  rw [hfn, integral_div, integral_sub hint (integrable_const (1 : ℝ)), hmgf, integral_const,
    probReal_univ, one_smul]
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  field_simp [hρ.ne, h1ρ]
  ring

/-! ### 2. Signed Second-Order Uniform Expansion (`\label{lem:signed-soc}`) -/

private lemma abs_log_one_add_sub_le_sq {v : ℝ} (hv : |v| ≤ 1 / 2) :
    |Real.log (1 + v) - v| ≤ v ^ 2 := by
  have hv_lo : -(1 / 2 : ℝ) ≤ v := (abs_le.mp hv).1
  have h1v_pos : 0 < 1 + v := by linarith
  have hup : Real.log (1 + v) - v ≤ v ^ 2 :=
    (sub_nonpos.mpr (by linarith [Real.log_le_sub_one_of_pos h1v_pos])).trans (sq_nonneg v)
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2
  have hg_deriv : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t →
      HasDerivAt g (t * (1 + 2 * t) / (1 + t)) t := fun t ht ↦ by
    have ht1 : (1 + t : ℝ) ≠ 0 := by linarith
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine ((hlog.sub (hasDerivAt_id t)).add hsq).congr_deriv ?_
    field_simp [ht1]; ring
  have hg_nn : 0 ≤ g v := by
    rcases le_total 0 v with hv0 | hv0
    · have hmono : MonotoneOn g (Set.Icc 0 v) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v)
          (fun t ht ↦ (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hg_deriv t (by rw [interior_Icc] at ht; linarith [ht.1])).hasDerivWithinAt)
          fun t ht ↦ by
            rw [interior_Icc] at ht
            exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.1])) (by linarith [ht.1])
      simpa [g] using hmono ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
    · have hanti : AntitoneOn g (Set.Icc v 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc v 0)
          (fun t ht ↦ (hg_deriv t (hv_lo.trans ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hg_deriv t (by rw [interior_Icc] at ht; linarith [ht.1])).hasDerivWithinAt)
          fun t ht ↦ by
            rw [interior_Icc] at ht
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg ht.2.le (by linarith [ht.1])) (by linarith [ht.1])
      simpa [g] using hanti ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
  rw [abs_le]
  exact ⟨by dsimp only [g] at hg_nn; linarith, hup⟩

/-- Signed second-order uniform expansion (`\label{lem:signed-soc}`): given any auxiliary rate
function `A₀` satisfying de Haan–Ferreira's uniform bound (`\label{eq:haan-soc}`) with `ρ < 0`,
`α * log (U (t * exp y) / U t) - y - α * A₀ t * qRho ρ y` is bounded uniformly in `y ≥ 0`. -/
theorem lem_signed_soc {U : ℝ → ℝ} {α ρ : ℝ} {A₀ : ℝ → ℝ} (hα : 0 < α) (hρ : ρ < 0)
    (hA₀_ne : ∀ᶠ t in atTop, A₀ t ≠ 0) (hA₀_zero : Tendsto A₀ atTop (𝓝 0))
    (h_haan : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, ∀ x > (0 : ℝ), t * x ≥ t₀ →
      |((U (t * x) / U t - x ^ (1 / α)) / A₀ t) - x ^ (1 / α) * secondOrderKernel ρ x| ≤
        ε * x ^ (1 / α + ρ) * max (x ^ δ) (x ^ (-δ)))
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, ∀ y ≥ (0 : ℝ),
      |α * Real.log (U (t * Real.exp y) / U t) - y - α * A₀ t * qRho ρ y| ≤
        α * ε * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 := by
  have hδ : 0 < -ρ / 2 := by linarith
  obtain ⟨t₁, ht₁, hbd⟩ := h_haan ε hε.1 (-ρ / 2) hδ
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp hA₀_ne
  have hc_pos : 0 < 1 + |ρ|⁻¹ := by positivity
  obtain ⟨t₃, ht₃⟩ := eventually_atTop.mp
    (hA₀_zero.eventually (Metric.ball_mem_nhds 0 (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hc_pos)))
  refine ⟨max t₁ (max t₂ t₃), ht₁.trans_le (le_max_left _ _), fun t ht y hy ↦ ?_⟩
  have htt₁ : t₁ ≤ t := (le_max_left _ _).trans ht
  have hAt_ne : A₀ t ≠ 0 := ht₂ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have hAt_small : (1 + |ρ|⁻¹) * |A₀ t| ≤ 1 / 2 := by
    have h := ht₃ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht))
    rw [Real.dist_eq, sub_zero] at h
    exact ((mul_lt_mul_of_pos_left h hc_pos).trans_eq (mul_div_cancel₀ _ hc_pos.ne')).le
  let x : ℝ := Real.exp y
  have hx1 : 1 ≤ x := Real.one_le_exp hy
  have hx_pos : 0 < x := Real.exp_pos y
  have htx : t₁ ≤ t * x := htt₁.trans (le_mul_of_one_le_right (by linarith) hx1)
  have hraw := hbd t htt₁ x hx_pos htx
  have hx_pow : x ^ (1 / α) = Real.exp (y / α) := by
    dsimp only [x]; rw [← Real.exp_mul, mul_one_div]
  have hx_pow_ρ : x ^ (1 / α + ρ) * max (x ^ (-ρ / 2)) (x ^ (-(-ρ / 2))) =
      Real.exp (y / α) * Real.exp ((ρ / 2) * y) := by
    rw [Asymptotics.max_rpow_eq_of_one_le hx1 hδ, ← Real.rpow_add hx_pos]
    dsimp only [x]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hmul : |U (t * x) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * qRho ρ y| ≤
      ε * |A₀ t| * Real.exp (y / α) := by
    have h1 := mul_le_mul_of_nonneg_right hraw (abs_nonneg (A₀ t))
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hAt_ne, hx_pow, ← qRho_def, mul_assoc ε,
      hx_pow_ρ] at h1
    have hexp_le : Real.exp ((ρ / 2) * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy)
    calc |U (t * x) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * qRho ρ y|
        = |U (t * x) / U t - Real.exp (y / α) - Real.exp (y / α) * qRho ρ y * A₀ t| := by
          congr 1; ring
      _ ≤ ε * (Real.exp (y / α) * Real.exp ((ρ / 2) * y)) * |A₀ t| := h1
      _ = ε * |A₀ t| * Real.exp (y / α) * Real.exp ((ρ / 2) * y) := by ring
      _ ≤ ε * |A₀ t| * Real.exp (y / α) * 1 := by
          gcongr; exact mul_nonneg (mul_nonneg hε.1.le (abs_nonneg _)) (Real.exp_pos _).le
      _ = ε * |A₀ t| * Real.exp (y / α) := mul_one _
  let v : ℝ := U (t * x) / U t / Real.exp (y / α) - 1
  have hv_err : |v - A₀ t * qRho ρ y| ≤ ε * |A₀ t| := by
    have he_pos : 0 < Real.exp (y / α) := Real.exp_pos _
    have hdiv := div_le_div_of_nonneg_right hmul he_pos.le
    rw [mul_div_cancel_right₀ _ he_pos.ne'] at hdiv
    refine le_trans (le_of_eq ?_) hdiv
    rw [eq_div_iff he_pos.ne']
    have hprod : |v - A₀ t * qRho ρ y| * |Real.exp (y / α)| =
        |U (t * x) / U t - Real.exp (y / α) - A₀ t * Real.exp (y / α) * qRho ρ y| := by
      rw [← abs_mul]; congr 1; dsimp only [v]; field_simp [he_pos.ne']
    rwa [abs_of_pos he_pos] at hprod
  have hv_abs : |v| ≤ (1 + |ρ|⁻¹) * |A₀ t| := by
    have hq_abs : |qRho ρ y| ≤ |ρ|⁻¹ := by
      rw [abs_of_nonneg (qRho_nonneg hρ hy)]; exact qRho_le_inv_abs hρ
    calc |v| = |(v - A₀ t * qRho ρ y) + A₀ t * qRho ρ y| := by ring_nf
      _ ≤ |v - A₀ t * qRho ρ y| + |A₀ t * qRho ρ y| := abs_add_le _ _
      _ ≤ ε * |A₀ t| + |A₀ t| * |ρ|⁻¹ := by
          rw [abs_mul]; exact add_le_add hv_err (mul_le_mul_of_nonneg_left hq_abs (abs_nonneg _))
      _ ≤ 1 * |A₀ t| + |A₀ t| * |ρ|⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_right hε.2 (abs_nonneg _)) le_rfl
      _ = (1 + |ρ|⁻¹) * |A₀ t| := by ring
  have hv_half : |v| ≤ 1 / 2 := hv_abs.trans hAt_small
  have h1v_pos : 0 < 1 + v := by linarith [(abs_le.mp hv_half).1]
  have hU_eq : U (t * x) / U t = Real.exp (y / α) * (1 + v) := by
    dsimp only [v]; field_simp [(Real.exp_pos (y / α)).ne']; ring
  have hlog_id : α * Real.log (U (t * x) / U t) - y = α * Real.log (1 + v) := by
    rw [hU_eq, Real.log_mul (Real.exp_pos _).ne' h1v_pos.ne', Real.log_exp]
    field_simp [hα.ne']; ring
  have hlog_v : |Real.log (1 + v) - v| ≤ (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 := by
    calc |Real.log (1 + v) - v| ≤ v ^ 2 := abs_log_one_add_sub_le_sq hv_half
      _ = |v| ^ 2 := (sq_abs v).symm
      _ ≤ ((1 + |ρ|⁻¹) * |A₀ t|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv_abs 2
      _ = (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 := by rw [mul_pow, sq_abs]
  rw [show U (t * Real.exp y) / U t = U (t * x) / U t from rfl, hlog_id]
  calc |α * Real.log (1 + v) - α * A₀ t * qRho ρ y|
      = |α * ((Real.log (1 + v) - v) + (v - A₀ t * qRho ρ y))| := by congr 1; ring
    _ = α * |(Real.log (1 + v) - v) + (v - A₀ t * qRho ρ y)| := by
        rw [abs_mul, abs_of_pos hα]
    _ ≤ α * (|Real.log (1 + v) - v| + |v - A₀ t * qRho ρ y|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hα.le
    _ ≤ α * ((1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 + ε * |A₀ t|) :=
        mul_le_mul_of_nonneg_left (add_le_add hlog_v hv_err) hα.le
    _ = α * ε * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 := by ring

/-- Existential form of `\label{lem:signed-soc}` combining `exists_secondOrderAux_haan` with
`lem_signed_soc`. -/
theorem lem_signed_soc_exists {U : ℝ → ℝ} {α ρ : ℝ} {A : ℝ → ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0) :
    ∃ A₀ : ℝ → ℝ, Measurable A₀ ∧ A₀ ~[atTop] A ∧ IsSignedRegularlyVarying A₀ ρ ∧
      Tendsto A₀ atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A₀ t) ∨ (∀ᶠ t in atTop, A₀ t < 0)) ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ |A₀ t|) ρ ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, ∀ y ≥ (0 : ℝ),
        |α * Real.log (U (t * Real.exp y) / U t) - y - α * A₀ t * qRho ρ y| ≤
          α * ε * |A₀ t| + α * (1 + |ρ|⁻¹) ^ 2 * (A₀ t) ^ 2 := by
  have hα : 0 < α := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).1
  obtain ⟨A₀, hmeas, heq, hsrv, hzero, hsign, hrv, hhaan⟩ := exists_secondOrderAux_haan hsoc
  exact ⟨A₀, hmeas, heq, hsrv, hzero, hsign, hrv, fun ε hε ↦
    lem_signed_soc hα hρ hsrv.eventually_ne_zero hzero hhaan hε⟩

/-! ### 3. Concentration of `E_{k,n}` (`\label{lem:ekn-concentration}`) -/

private lemma harmonic_sub_log_abs_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    |∑ j ∈ Finset.Icc k n, (j : ℝ)⁻¹ - Real.log ((n : ℝ) / (k : ℝ))| ≤ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans hkn)
  have hstep : ∀ j : ℕ, 1 ≤ j →
      ((j + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ∧
        Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ) ≤ (j : ℝ)⁻¹ := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div hj1_pos.ne' hj_pos.ne']
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
      rw [Real.log_div hj_pos.ne' hj1_pos.ne', ← neg_sub,
        ← Real.log_div hj1_pos.ne' hj_pos.ne'] at h1
      have h2 : 1 - (j : ℝ) / ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hj1_pos.ne']; ring
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hj1_pos hj_pos)
      have h2 : ((j + 1 : ℕ) : ℝ) / (j : ℝ) - 1 = (j : ℝ)⁻¹ := by
        push_cast; field_simp [hj_pos.ne']; ring
      linarith
  have htele : ∑ j ∈ Finset.Ico k n, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) =
      Real.log ((n : ℝ) / (k : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub (fun i : ℕ ↦ Real.log ((k + i : ℕ) : ℝ)) (n - k)
    have hcongr : ∑ x ∈ Finset.range (n - k),
          (Real.log (((k + x) + 1 : ℕ) : ℝ) - Real.log ((k + x : ℕ) : ℝ)) =
        Real.log ((k + (n - k) : ℕ) : ℝ) - Real.log ((k + 0 : ℕ) : ℝ) := by
      simpa only [add_assoc] using h
    rw [hcongr, Nat.add_sub_of_le hkn, add_zero, Real.log_div hn_pos.ne' hk_pos.ne']
  have hsum_hi : Real.log ((n : ℝ) / (k : ℝ)) ≤ ∑ j ∈ Finset.Icc k n, (j : ℝ)⁻¹ := by
    rw [← htele]
    calc ∑ j ∈ Finset.Ico k n, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ))
        ≤ ∑ j ∈ Finset.Ico k n, (j : ℝ)⁻¹ :=
          Finset.sum_le_sum fun j hj ↦ (hstep j (hk.trans (Finset.mem_Ico.mp hj).1)).2
      _ ≤ ∑ j ∈ Finset.Icc k n, (j : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦
            Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩)
            fun _ _ _ ↦ by positivity
  have hsum_lo : ∑ j ∈ Finset.Icc k n, (j : ℝ)⁻¹ - (k : ℝ)⁻¹ ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
    rw [← htele]
    have hsplit : ∑ j ∈ Finset.Icc k n, (j : ℝ)⁻¹ - (k : ℝ)⁻¹ =
        ∑ j ∈ Finset.Ico k n, ((j + 1 : ℕ) : ℝ)⁻¹ := by
      have hsub : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_sub_cancel_left]
      exact Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Ico.mp hj; omega,
          by have := Finset.mem_Ico.mp hj; omega⟩, by omega⟩)
        fun j hj ↦ by
          have := Finset.mem_Icc.mp hj; rw [Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    exact Finset.sum_le_sum fun j hj ↦ (hstep j (hk.trans (Finset.mem_Ico.mp hj).1)).1
  rw [abs_of_nonneg (sub_nonneg.mpr hsum_hi)]
  have h1k : (k : ℝ)⁻¹ ≤ 2 / (k : ℝ) := by rw [inv_eq_one_div]; gcongr; norm_num
  linarith

private lemma sum_inv_sq_le_two_div {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∑ j ∈ Finset.Icc k n, ((j : ℝ) ^ 2)⁻¹ ≤ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ j ∈ Finset.Icc k n,
      ((j : ℝ) ^ 2)⁻¹ ≤ ((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹ := fun j hj ↦ by
    have hj2 : 2 ≤ j := hk.trans (Finset.mem_Icc.mp hj).1
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub : ((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹ = (((j - 1 : ℕ) : ℝ) * (j : ℝ))⁻¹ := by
      rw [hcast]; field_simp [hj_pos.ne', (show (j : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [hsub]
    exact inv_anti₀ (mul_pos hjm1_pos hj_pos) (by rw [hcast]; nlinarith)
  have htele : ∑ j ∈ Finset.Icc k n, (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) =
      ((k - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    have hbi : ∑ j ∈ Finset.Icc k n, (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) =
        ∑ i ∈ Finset.range (n + 1 - k),
          (((k - 1 + i : ℕ) : ℝ)⁻¹ - ((k - 1 + (i + 1) : ℕ) : ℝ)⁻¹) :=
      Finset.sum_bij (fun j _ ↦ j - k)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 := Finset.mem_Icc.mp hj₁; have h2 := Finset.mem_Icc.mp hj₂; omega)
        (fun i hi ↦ ⟨k + i, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
        fun j hj ↦ by
          have := Finset.mem_Icc.mp hj
          congr 2 <;> [exact congrArg Nat.cast (by omega); exact congrArg Nat.cast (by omega)]
    rw [hbi, Finset.sum_range_sub' (fun i : ℕ ↦ ((k - 1 + i : ℕ) : ℝ)⁻¹) (n + 1 - k), add_zero]
    congr 2; exact congrArg Nat.cast (by omega)
  calc ∑ j ∈ Finset.Icc k n, ((j : ℝ) ^ 2)⁻¹
      ≤ ∑ j ∈ Finset.Icc k n, (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) := Finset.sum_le_sum hterm
    _ = ((k - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := htele
    _ ≤ ((k - 1 : ℕ) : ℝ)⁻¹ := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ 2 / (k : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hkm1_pos hk_pos, Nat.cast_sub (by omega), Nat.cast_one]
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith

private lemma rateFun_le_sq_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    rateFun u ≤ u ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 - rateFun t
  have hmono : MonotoneOn g (Set.Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht ↦ ((continuous_pow 2).continuousAt.sub
        (continuousOn_rateFun.continuousAt (Iio_mem_nhds (by linarith [ht.2])))).continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact (h1.sub (hasDerivAt_rateFun (by linarith [ht.2]))).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht1 : 0 < 1 - t := by linarith [ht.2]
        have hid : 2 * t - t / (1 - t) = t * (1 - 2 * t) / (1 - t) := by
          field_simp [ht1.ne']; ring
        rw [hid]; exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) ht1.le
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  dsimp only [g] at h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    rateFun_zero, sub_self] at h0
  linarith

private lemma rateFun_neg_le_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    rateFun (-u) ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - rateFun (-t)
  have hmono : MonotoneOn g (Set.Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht ↦ (((continuous_pow 2).div_const 2).continuousAt.sub
        ((continuousOn_rateFun.continuousAt (Iio_mem_nhds (by linarith [ht.1]))).comp
          continuous_neg.continuousAt)).continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
          simpa using (hasDerivAt_pow 2 t).div_const 2
        have h2 : HasDerivAt (fun x : ℝ ↦ rateFun (-x)) (t / (1 + t)) t :=
          ((hasDerivAt_rateFun (θ := -t) (by linarith [ht.1])).comp t
            (hasDerivAt_id t).neg).congr_deriv (by ring : -t / (1 - -t) * -1 = t / (1 + t))
        exact (h1.sub h2).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht1 : 0 < 1 + t := by linarith [ht.1]
        have hid : t - t / (1 + t) = t ^ 2 / (1 + t) := by field_simp [ht1.ne']; ring
        rw [hid]; positivity
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp only [g] at h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, neg_zero, rateFun_zero, sub_self] at h0
  linarith

private lemma mgf_centered_expMeasure_div {c t : ℝ} (hc : 0 < c) (ht : t / c < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (t * ((x - 1) / c))) (expMeasure 1) ∧
      mgf (fun x : ℝ ↦ (x - 1) / c) (expMeasure 1) t = Real.exp (rateFun (t / c)) := by
  have hint_id : Integrable (fun x : ℝ ↦ Real.exp ((t / c) * x)) (expMeasure 1) :=
    (integrable_exp_mul_expMeasure_iff one_pos).mpr ht
  have heq : (fun x : ℝ ↦ Real.exp (t * ((x - 1) / c))) =
      fun x ↦ Real.exp (-(t / c)) * Real.exp ((t / c) * x) := funext fun x ↦ by
    rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring
  refine ⟨heq ▸ hint_id.const_mul _, ?_⟩
  rw [mgf, heq, integral_const_mul]
  have hmgf : ∫ x, Real.exp ((t / c) * x) ∂(expMeasure 1) = (1 - t / c)⁻¹ := by
    simpa [mgf, one_div] using mgf_id_expMeasure one_pos ht
  have h1u : 0 < 1 - t / c := sub_pos.mpr ht
  rw [hmgf, rateFun_def, Real.exp_sub, Real.exp_log h1u, ← div_eq_mul_inv]

/-- Exponential concentration of `E_{k,n}` around `log(n / k)` at fine scales `r ∈ [4/k, 1)`
(`\label{lem:ekn-concentration}`). -/
theorem lem_ekn_concentration :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ n ≥ k, ∀ r ∈ Set.Ico (4 / (k : ℝ)) 1,
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
          {δ : Fin n → ℝ | r < |renyiOrderDec n δ k - Real.log ((n : ℝ) / (k : ℝ))|} ≤
        2 * Real.exp (-(k : ℝ) * r ^ 2 / 32) := by
  refine ⟨2, fun k hk n hkn r hr ↦ ?_⟩
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := (div_pos (by norm_num) hk_pos).trans_le hr.1
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ j.1 + 1
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j δ ↦ (δ j - 1) / ((j.1 : ℝ) + 1)
  let W : (Fin n → ℝ) → ℝ := fun δ ↦ ∑ j ∈ S, X j δ
  have hW_fn : (∑ j ∈ S, X j) = W := funext fun δ ↦ by simp [W]
  have hmean_eq : ∑ j ∈ S, ((j.1 : ℝ) + 1)⁻¹ = ∑ j ∈ Finset.Icc k n, (j : ℝ)⁻¹ :=
    Finset.sum_bij (fun j _ ↦ j.1 + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_Icc.mp hj; dsimp only; omega⟩,
        by have := Finset.mem_Icc.mp hj; dsimp only; omega⟩)
      fun j _ ↦ by push_cast; rfl
  have hW_eq : ∀ δ : Fin n → ℝ,
      W δ = renyiOrderDec n δ k - ∑ j ∈ Finset.Icc k n, (j : ℝ)⁻¹ := fun δ ↦ by
    rw [renyiOrderDec_def, ← Finset.sum_filter, ← hmean_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [X]; ring
  have hvar_eq : ∑ j ∈ S, (((j.1 : ℝ) + 1) ^ 2)⁻¹ = ∑ j ∈ Finset.Icc k n, ((j : ℝ) ^ 2)⁻¹ :=
    Finset.sum_bij (fun j _ ↦ j.1 + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_Icc.mp hj; dsimp only; omega⟩,
        by have := Finset.mem_Icc.mp hj; dsimp only; omega⟩)
      fun j _ ↦ by push_cast; rfl
  have hvar_le : ∑ j ∈ S, (((j.1 : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / (k : ℝ) :=
    hvar_eq.trans_le (sum_inv_sq_le_two_div hk hkn)
  have hind : iIndepFun X μE :=
    iIndepFun_pi (X := fun (j : Fin n) (x : ℝ) ↦ (x - 1) / ((j.1 : ℝ) + 1)) fun j ↦
      ((measurable_id.sub measurable_const).div_const _).aemeasurable
  have hX_meas : ∀ j : Fin n, Measurable (X j) := fun j ↦
    ((measurable_pi_apply j).sub measurable_const).div_const _
  have hmgf_W : ∀ t : ℝ, (∀ j ∈ S, t / ((j.1 : ℝ) + 1) < 1) →
      Integrable (fun δ ↦ Real.exp (t * W δ)) μE ∧
        mgf W μE t = ∏ j ∈ S, Real.exp (rateFun (t / ((j.1 : ℝ) + 1))) := fun t ht ↦ by
    have hcomp : ∀ j ∈ S,
        Integrable (fun δ ↦ Real.exp (t * X j δ)) μE ∧
          mgf (X j) μE t = Real.exp (rateFun (t / ((j.1 : ℝ) + 1))) := fun j hj ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j
      obtain ⟨hint1, hmgf1⟩ := mgf_centered_expMeasure_div
        (by positivity : (0 : ℝ) < (j.1 : ℝ) + 1) (ht j hj)
      refine ⟨hmp.integrable_comp_of_integrable hint1, ?_⟩
      have hgm : Measurable (fun x : ℝ ↦ Real.exp (t * ((x - 1) / ((j.1 : ℝ) + 1)))) :=
        Real.measurable_exp.comp (measurable_const.mul
          ((measurable_id.sub measurable_const).div_const _))
      have hint_eq : ∫ δ, Real.exp (t * X j δ) ∂μE =
          ∫ x, Real.exp (t * ((x - 1) / ((j.1 : ℝ) + 1))) ∂(expMeasure 1) := by
        rw [← hmp.map_eq,
          integral_map (measurable_pi_apply j).aemeasurable hgm.aestronglyMeasurable]
      exact hint_eq.trans hmgf1
    refine ⟨?_, ?_⟩
    · rw [← hW_fn]; exact hind.integrable_exp_mul_sum hX_meas (fun j hj ↦ (hcomp j hj).1)
    · have hsum := hind.mgf_sum hX_meas S (t := t)
      rw [hW_fn] at hsum
      rw [hsum]
      exact Finset.prod_congr rfl fun j hj ↦ (hcomp j hj).2
  let lam : ℝ := (k : ℝ) * r / 8
  have hlam_pos : 0 < lam := by positivity
  have hlam_div_le : ∀ j ∈ S, lam / ((j.1 : ℝ) + 1) ≤ 1 / 2 := fun j hj ↦ by
    have hkj : (k : ℝ) ≤ (j.1 : ℝ) + 1 := by exact_mod_cast (Finset.mem_filter.mp hj).2
    calc lam / ((j.1 : ℝ) + 1) ≤ lam / (k : ℝ) :=
          div_le_div_of_nonneg_left hlam_pos.le hk_pos hkj
      _ = r / 8 := by dsimp only [lam]; field_simp [hk_pos.ne']
      _ ≤ 1 / 2 := by linarith [hr.2]
  have hup : μE.real {δ | r / 2 < W δ} ≤ Real.exp (-(k : ℝ) * r ^ 2 / 32) := by
    obtain ⟨hint, hmgf⟩ := hmgf_W lam fun j hj ↦ (hlam_div_le j hj).trans_lt (by norm_num)
    have hch := measure_ge_le_exp_mul_mgf (r / 2) hlam_pos.le hint
    have hmgf_le : mgf W μE lam ≤ Real.exp (2 * lam ^ 2 / (k : ℝ)) := by
      rw [hmgf, ← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      calc ∑ j ∈ S, rateFun (lam / ((j.1 : ℝ) + 1))
          ≤ ∑ j ∈ S, (lam / ((j.1 : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun j hj ↦
            rateFun_le_sq_of_mem_Icc (by positivity) (hlam_div_le j hj)
        _ = lam ^ 2 * ∑ j ∈ S, (((j.1 : ℝ) + 1) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, div_eq_mul_inv]
        _ ≤ lam ^ 2 * (2 / (k : ℝ)) := mul_le_mul_of_nonneg_left hvar_le (sq_nonneg _)
        _ = 2 * lam ^ 2 / (k : ℝ) := by ring
    calc μE.real {δ | r / 2 < W δ}
        ≤ μE.real {δ | r / 2 ≤ W δ} := measureReal_mono fun _ h ↦
          Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
      _ ≤ Real.exp (-lam * (r / 2)) * mgf W μE lam := hch
      _ ≤ Real.exp (-lam * (r / 2)) * Real.exp (2 * lam ^ 2 / (k : ℝ)) := by gcongr
      _ = Real.exp (-lam * (r / 2) + 2 * lam ^ 2 / (k : ℝ)) := (Real.exp_add _ _).symm
      _ = Real.exp (-(k : ℝ) * r ^ 2 / 32) := by
          congr 1; dsimp only [lam]; field_simp [hk_pos.ne']; ring
  have hlo : μE.real {δ | W δ < -(r / 2)} ≤ Real.exp (-(k : ℝ) * r ^ 2 / 32) := by
    obtain ⟨hint, hmgf⟩ := hmgf_W (-lam) fun j _ ↦
      (div_neg_of_neg_of_pos (neg_neg_of_pos hlam_pos) (by positivity)).trans one_pos
    have hch := measure_le_le_exp_mul_mgf (-(r / 2)) (neg_nonpos.mpr hlam_pos.le) hint
    have hmgf_le : mgf W μE (-lam) ≤ Real.exp (lam ^ 2 / (k : ℝ)) := by
      rw [hmgf, ← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      calc ∑ j ∈ S, rateFun (-lam / ((j.1 : ℝ) + 1))
          ≤ ∑ j ∈ S, (lam / ((j.1 : ℝ) + 1)) ^ 2 / 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [neg_div]; exact rateFun_neg_le_sq_div_two (by positivity)
        _ = (lam ^ 2 / 2) * ∑ j ∈ S, (((j.1 : ℝ) + 1) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, div_eq_mul_inv]; ring
        _ ≤ (lam ^ 2 / 2) * (2 / (k : ℝ)) := mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = lam ^ 2 / (k : ℝ) := by ring
    calc μE.real {δ | W δ < -(r / 2)}
        ≤ μE.real {δ | W δ ≤ -(r / 2)} := measureReal_mono fun _ h ↦
          Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h))
      _ ≤ Real.exp (-(-lam) * -(r / 2)) * mgf W μE (-lam) := hch
      _ ≤ Real.exp (-lam * (r / 2)) * Real.exp (lam ^ 2 / (k : ℝ)) := by
          rw [neg_neg, mul_neg, ← neg_mul]; gcongr
      _ = Real.exp (-lam * (r / 2) + lam ^ 2 / (k : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(k : ℝ) * r ^ 2 / 32) := Real.exp_le_exp.mpr (by
          have hid : -lam * (r / 2) + lam ^ 2 / (k : ℝ) = -3 * (k : ℝ) * r ^ 2 / 64 := by
            dsimp only [lam]; field_simp [hk_pos.ne']; ring
          rw [hid]; nlinarith [sq_nonneg r])
  have hsub : {δ : Fin n → ℝ | r < |renyiOrderDec n δ k - Real.log ((n : ℝ) / (k : ℝ))|} ⊆
      {δ | r / 2 < W δ} ∪ {δ | W δ < -(r / 2)} := fun δ hδ ↦ by
    simp only [Set.mem_ofPred_eq] at hδ
    have hmean := harmonic_sub_log_abs_le (by omega) hkn
    have htri : |renyiOrderDec n δ k - Real.log ((n : ℝ) / (k : ℝ))| ≤ |W δ| + 2 / (k : ℝ) := by
      have hid : renyiOrderDec n δ k - Real.log ((n : ℝ) / (k : ℝ)) =
          W δ + (∑ j ∈ Finset.Icc k n, (j : ℝ)⁻¹ - Real.log ((n : ℝ) / (k : ℝ))) := by
        rw [hW_eq δ]; ring
      rw [hid]; exact (abs_add_le _ _).trans (add_le_add_right hmean _)
    have h2k : 2 / (k : ℝ) ≤ r / 2 := by
      have h4 : (2 : ℝ) / (k : ℝ) = (4 / (k : ℝ)) / 2 := by ring
      linarith [hr.1]
    have hW_gt : r / 2 < |W δ| := by linarith [h2k, hδ]
    rcases lt_or_ge (W δ) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hW_gt
      exact Or.inr (Set.mem_ofPred_eq.mpr (by linarith))
    · rw [abs_of_nonneg hnn] at hW_gt
      exact Or.inl (Set.mem_ofPred_eq.mpr hW_gt)
  calc μE.real {δ : Fin n → ℝ | r < |renyiOrderDec n δ k - Real.log ((n : ℝ) / (k : ℝ))|}
      ≤ μE.real ({δ | r / 2 < W δ} ∪ {δ | W δ < -(r / 2)}) := measureReal_mono hsub
    _ ≤ μE.real {δ | r / 2 < W δ} + μE.real {δ | W δ < -(r / 2)} := measureReal_union_le _ _
    _ ≤ Real.exp (-(k : ℝ) * r ^ 2 / 32) + Real.exp (-(k : ℝ) * r ^ 2 / 32) := add_le_add hup hlo
    _ = 2 * Real.exp (-(k : ℝ) * r ^ 2 / 32) := by ring

/-! ### 4. Correction Term and Hoeffding Concentration (`\label{lem:correction-concentration}`) -/

/-- Second-order bias-correction average
$Q_k := \frac{1}{k}\sum_{i=1}^{k-1} q_\rho(E_{i,n} - E_{k,n})$
(`\label{lem:correction-concentration}`). -/
def correctionTerm (ρ : ℝ) (n k : ℕ) (δ : Fin n → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (k - 1),
    qRho ρ (renyiOrderDec n δ i - renyiOrderDec n δ k)

lemma correctionTerm_def (ρ : ℝ) (n k : ℕ) :
    correctionTerm ρ n k = fun δ ↦ (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (k - 1),
      qRho ρ (renyiOrderDec n δ i - renyiOrderDec n δ k) := (rfl)

@[simp]
lemma correctionTerm_apply (ρ : ℝ) (n k : ℕ) (δ : Fin n → ℝ) :
    correctionTerm ρ n k δ = (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (k - 1),
      qRho ρ (renyiOrderDec n δ i - renyiOrderDec n δ k) := (rfl)

private lemma measurable_qRho (ρ : ℝ) : Measurable (qRho ρ) := by
  by_cases hρ : ρ = 0
  · subst hρ
    rw [show qRho 0 = id from funext fun y ↦ by simp [qRho_def]]
    exact measurable_id
  · rw [show qRho ρ = fun y ↦ (Real.exp (ρ * y) - 1) / ρ from funext (qRho_of_ne_zero hρ)]
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub
      measurable_const).div_const ρ

lemma measurable_correctionTerm (ρ : ℝ) (n k : ℕ) : Measurable (correctionTerm ρ n k) := by
  rw [correctionTerm_def]
  exact measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 (k - 1)) fun i _ ↦
    (measurable_qRho ρ).comp ((measurable_renyiOrderDec n i).sub (measurable_renyiOrderDec n k)))

/-- Hoeffding concentration of `correctionTerm` around `(1 - ρ)⁻¹`
(`\label{lem:correction-concentration}`). -/
theorem lem_correction_concentration {ρ τ : ℝ} (hρ : ρ < 0) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (hkτ : 2 * (1 - ρ)⁻¹ / τ ≤ (k : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {δ : Fin n → ℝ | τ < |correctionTerm ρ n k δ - (1 - ρ)⁻¹|} ≤
      2 * Real.exp (-ρ ^ 2 * τ ^ 2 * (k : ℝ) / 4) := by
  let m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by
    dsimp only [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let g : (Fin m → ℝ) → ℝ := fun z ↦ (k : ℝ)⁻¹ * ∑ i : Fin m, qRho ρ (z i)
  have hg_meas : Measurable g :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_qRho ρ).comp (measurable_pi_apply i))
  have hdiff_meas : Measurable
      (fun δ : Fin n → ℝ ↦ fun i : Fin m ↦ renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_renyiOrderDec n (i.1 + 1)).sub (measurable_renyiOrderDec n k)
  have hQ_comp : correctionTerm ρ n k =
      g ∘ fun δ (i : Fin m) ↦ renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ k := by
    funext δ; simp only [Function.comp_apply, correctionTerm_apply, g]
    congr 1
    exact Finset.sum_bij (fun i hi ↦ (⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := Finset.mem_Icc.mp hi₁; have h2 := Finset.mem_Icc.mp hi₂
        have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (fun j _ ↦ ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
      fun i hi ↦ by have h1 := Finset.mem_Icc.mp hi; dsimp only; rw [Nat.sub_add_cancel h1.1]
  have hg_perm : ∀ y : Fin m → ℝ,
      g (fun i : Fin m ↦ decOrderStatFin y (i.1 + 1)) = g y := fun y ↦ by
    dsimp only [g]; congr 1
    have hfn : ∀ i : Fin m,
        qRho ρ (decOrderStatFin y (i.1 + 1)) = qRho ρ (y ((Fin.revPerm.trans (Tuple.sort y)) i)) :=
      fun i ↦ by
        rw [decOrderStatFin_of_mem y (by omega) i.2, TauCeti.orderStatistic_def]
        congr 2
    simp_rw [hfn]
    exact Equiv.sum_comp (Fin.revPerm.trans (Tuple.sort y)) (fun j : Fin m ↦ qRho ρ (y j))
  have hlaw_Q : μn.map (correctionTerm ρ n k) = μm.map g := by
    have hdiff := (hasLaw_renyiDiff_sub_orderStats n k (by omega) hkn).map_eq
    have hdec_meas : Measurable (fun y (i : Fin m) ↦ decOrderStatFin y (i.1 + 1)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin m (i.1 + 1)
    rw [hQ_comp, ← Measure.map_map hg_meas hdiff_meas, hdiff, Measure.map_map hg_meas hdec_meas]
    congr 1; funext y; exact hg_perm y
  let E : Set ℝ := {x : ℝ | τ < |x - (1 - ρ)⁻¹|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
  have hprob_eq : μn.real {δ : Fin n → ℝ | τ < |correctionTerm ρ n k δ - (1 - ρ)⁻¹|} =
      μm.real {y : Fin m → ℝ | τ < |g y - (1 - ρ)⁻¹|} := by
    change μn.real (correctionTerm ρ n k ⁻¹' E) = μm.real (g ⁻¹' E)
    rw [← map_measureReal_apply (measurable_correctionTerm ρ n k) hE_meas,
      ← map_measureReal_apply hg_meas hE_meas, hlaw_Q]
  rw [hprob_eq]
  let μρ : ℝ := (1 - ρ)⁻¹
  have hμρ_pos : 0 < μρ := inv_pos.mpr (by linarith)
  let Z : Fin m → (Fin m → ℝ) → ℝ := fun i y ↦ qRho ρ (y i) - μρ
  have hZ_mean : ∀ i : Fin m, ∫ y, qRho ρ (y i) ∂μm = μρ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) i
    have hint_eq : ∫ y, qRho ρ (y i) ∂μm = ∫ x, qRho ρ x ∂(expMeasure 1) := by
      rw [← hmp.map_eq,
        integral_map (measurable_pi_apply i).aemeasurable (measurable_qRho ρ).aestronglyMeasurable]
    exact hint_eq.trans (integral_qRho_expMeasure hρ)
  let c : ℝ≥0 := (‖|ρ|⁻¹ - (0 : ℝ)‖₊ / 2) ^ 2
  have hc_val : (c : ℝ) = (4 * ρ ^ 2)⁻¹ := by
    have hρ_ne : ρ ≠ 0 := hρ.ne
    simp only [c, sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, abs_inv, abs_abs, div_pow, inv_pow, sq_abs]
    field_simp [hρ_ne]; ring
  have hZ_subG : ∀ i : Fin m, HasSubgaussianMGF (Z i) c μm := fun i ↦ by
    have hbd : ∀ᵐ y ∂μm, qRho ρ (y i) ∈ Set.Icc (0 : ℝ) |ρ|⁻¹ := by
      filter_upwards [(Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_pos_expMeasure 1)] with
        y hy
      exact ⟨qRho_nonneg hρ hy.le, qRho_le_inv_abs hρ⟩
    have hm_i : AEMeasurable (fun y : Fin m → ℝ ↦ qRho ρ (y i)) μm :=
      ((measurable_qRho ρ).comp (measurable_pi_apply i)).aemeasurable
    have hsg := hasSubgaussianMGF_of_mem_Icc hm_i hbd
    simpa only [Z, hZ_mean i] using hsg
  have hZ_ind : iIndepFun Z μm :=
    iIndepFun_pi (X := fun (_ : Fin m) (x : ℝ) ↦ qRho ρ x - μρ) fun _ ↦
      ((measurable_qRho ρ).sub measurable_const).aemeasurable
  have hZ_neg_ind : iIndepFun (fun i ↦ -Z i) μm :=
    iIndepFun_pi (X := fun (_ : Fin m) (x : ℝ) ↦ -(qRho ρ x - μρ)) fun _ ↦
      (((measurable_qRho ρ).sub measurable_const).neg).aemeasurable
  have hexp_bound : -((m : ℝ) * (τ / 2)) ^ 2 / (2 * ∑ _ : Fin m, (c : ℝ)) ≤
      -ρ ^ 2 * τ ^ 2 * (k : ℝ) / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_val]
    have h1 : -((m : ℝ) * (τ / 2)) ^ 2 / (2 * ((m : ℝ) * (4 * ρ ^ 2)⁻¹)) =
        -(m : ℝ) * ρ ^ 2 * τ ^ 2 / 2 := by
      field_simp [hm_pos.ne', hρ.ne]; ring
    rw [h1, hm_cast]
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hcoef : 0 ≤ ρ ^ 2 * τ ^ 2 := by positivity
    nlinarith
  have hmτ_nn : 0 ≤ (m : ℝ) * (τ / 2) := mul_nonneg hm_pos.le (half_pos hτ.1).le
  have hup : μm.real {y | (m : ℝ) * (τ / 2) ≤ ∑ i : Fin m, Z i y} ≤
      Real.exp (-ρ ^ 2 * τ ^ 2 * (k : ℝ) / 4) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
      hZ_ind (fun i _ ↦ hZ_subG i) hmτ_nn
    simp only [NNReal.coe_sum] at h
    exact h.trans (Real.exp_le_exp.mpr hexp_bound)
  have hlo : μm.real {y | (m : ℝ) * (τ / 2) ≤ ∑ i : Fin m, -Z i y} ≤
      Real.exp (-ρ ^ 2 * τ ^ 2 * (k : ℝ) / 4) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
      hZ_neg_ind (fun i _ ↦ (hZ_subG i).neg) hmτ_nn
    simp only [NNReal.coe_sum, Pi.neg_apply] at h
    exact h.trans (Real.exp_le_exp.mpr hexp_bound)
  have hsub : {y : Fin m → ℝ | τ < |g y - μρ|} ⊆
      {y | (m : ℝ) * (τ / 2) ≤ ∑ i : Fin m, Z i y} ∪
        {y | (m : ℝ) * (τ / 2) ≤ ∑ i : Fin m, -Z i y} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq] at hy
    have hmean_sum : ∑ i : Fin m, Z i y = (∑ i : Fin m, qRho ρ (y i)) - (m : ℝ) * μρ := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hdecomp : g y - μρ = (k : ℝ)⁻¹ * (∑ i : Fin m, Z i y) - μρ / (k : ℝ) := by
      dsimp only [g]; rw [hmean_sum, hm_cast]; field_simp [hk_pos.ne']; ring
    have hμk : μρ / (k : ℝ) ≤ τ / 2 := by
      have h1 : 2 * μρ ≤ (k : ℝ) * τ := (div_le_iff₀ hτ.1).mp hkτ
      rw [div_le_div_iff₀ hk_pos two_pos]; linarith
    have hmk : (m : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by rw [hm_cast]; linarith)
    have htri : |g y - μρ| ≤ |((m : ℝ)⁻¹ * ∑ i : Fin m, Z i y)| + μρ / (k : ℝ) := by
      rw [hdecomp]
      calc |(k : ℝ)⁻¹ * (∑ i : Fin m, Z i y) - μρ / (k : ℝ)|
          ≤ |(k : ℝ)⁻¹ * (∑ i : Fin m, Z i y)| + |μρ / (k : ℝ)| := abs_sub _ _
        _ = (m : ℝ) / (k : ℝ) * |(m : ℝ)⁻¹ * ∑ i : Fin m, Z i y| + μρ / (k : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hk_pos), abs_of_pos (inv_pos.mpr hm_pos),
              abs_of_pos (div_pos hμρ_pos hk_pos)]
            field_simp [hm_pos.ne', hk_pos.ne']
        _ ≤ 1 * |(m : ℝ)⁻¹ * ∑ i : Fin m, Z i y| + μρ / (k : ℝ) := by gcongr
        _ = |(m : ℝ)⁻¹ * ∑ i : Fin m, Z i y| + μρ / (k : ℝ) := by ring
    have hgt : τ / 2 < |(m : ℝ)⁻¹ * ∑ i : Fin m, Z i y| := by linarith
    rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_eq_div, lt_div_iff₀' hm_pos] at hgt
    rcases le_or_gt 0 (∑ i : Fin m, Z i y) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hgt
      exact Or.inl (Set.mem_ofPred_eq.mpr hgt.le)
    · rw [abs_of_neg hneg] at hgt
      exact Or.inr (Set.mem_ofPred_eq.mpr (by rw [Finset.sum_neg_distrib]; linarith))
  calc μm.real {y : Fin m → ℝ | τ < |g y - μρ|}
      ≤ μm.real ({y | (m : ℝ) * (τ / 2) ≤ ∑ i : Fin m, Z i y} ∪
          {y | (m : ℝ) * (τ / 2) ≤ ∑ i : Fin m, -Z i y}) := measureReal_mono hsub
    _ ≤ μm.real {y | (m : ℝ) * (τ / 2) ≤ ∑ i : Fin m, Z i y} +
          μm.real {y | (m : ℝ) * (τ / 2) ≤ ∑ i : Fin m, -Z i y} := measureReal_union_le _ _
    _ ≤ Real.exp (-ρ ^ 2 * τ ^ 2 * (k : ℝ) / 4) + Real.exp (-ρ ^ 2 * τ ^ 2 * (k : ℝ) / 4) :=
        add_le_add hup hlo
    _ = 2 * Real.exp (-ρ ^ 2 * τ ^ 2 * (k : ℝ) / 4) := by ring

end Papers.arxiv_2609_31127
