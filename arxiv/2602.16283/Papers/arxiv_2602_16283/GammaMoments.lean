module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Huet, Ilaria Prosdocimi, "Orthogonal
   parametrisations of Extreme-Value distributions", arXiv:2602.16283,
   https://arxiv.org/abs/2602.16283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Gamma Integrals and Derivative Evaluations for Extreme-Value Fisher Information

This module formalizes the Gamma moment integrals and derivative evaluations on `(0, ∞)` used
in the Fisher information calculations for the Gumbel and two-parameter Generalized Extreme-Value
(`GEV₂`) distributions (Appendix A.2 and A.3 of Huet and Prosdocimi).

## Main Results

* `integrableOn_rpow_mul_log_pow_exp_neg_Ioi`: integrability on `(0, ∞)` of
  `y ↦ y ^ (s - 1) * (log y) ^ n * exp (-y)` for all `s > 0` and `n : ℕ`.
* `hasDerivAt_deriv_Gamma_of_pos`, `integral_Ioi_pow_mul_exp_neg`,
  `integral_Ioi_pow_mul_log_mul_exp_neg`, `integral_Ioi_pow_mul_log_sq_mul_exp_neg`:
  differentiation under the integral sign for `Γ'` and `Γ''`, yielding
  `∫₀^∞ y ^ k * (log y) ^ n * exp (-y) dy = Γ^{(n)}(k + 1)`.
* `iteratedDeriv2_gamma_eq_mul_digamma_sq_add_polygamma`: `Γ''(x) = Γ(x) * (ψ(x) ^ 2 + ψ'(x))`
  for `x > 0`.
* `gamma_one_val`, `gamma_two_val`, `gamma_three_val`, `deriv_gamma_one_val`,
  `deriv_gamma_two_val`, `deriv_gamma_three_val`, `iteratedDeriv2_gamma_one_val`,
  `iteratedDeriv2_gamma_two_val`, `iteratedDeriv2_gamma_three_val`, and the nine closed-form
  moment integrals for `k, n ∈ {0, 1, 2}`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_16283

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### Integrability of Logarithmic Gamma Integrands -/

private lemma integrableOn_rpow_mul_exp_neg_half_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * Real.exp (-(y / 2))) (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha one_half_pos).congr_fun
    (fun y _ ↦ ?_) measurableSet_Ioi
  ring_nf

private lemma exists_bound_log_pow_mul_rpow_exp_neg_half_Ioc (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ y ∈ Ioc (0 : ℝ) 1,
      |Real.log y| ^ n * y ^ (s / 2) * Real.exp (-(y / 2)) ≤ C₁ := by
  let ε : ℝ := s / (2 * (n + 1 : ℝ))
  have hε : 0 < ε := by positivity
  refine ⟨ε⁻¹ ^ n, by positivity, fun y hy ↦ ?_⟩
  rcases hy with ⟨hy0, hy1⟩
  have hlog_nonpos : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy1
  have hlog_abs : |Real.log y| ≤ ε⁻¹ * y ^ (-ε) := by
    rw [abs_of_nonpos hlog_nonpos, neg_le]
    have hbound := Real.neg_rpow_div_le_log hy0.le hε
    linarith [show -y ^ (-ε) / ε = -(ε⁻¹ * y ^ (-ε)) by ring]
  have hpow : |Real.log y| ^ n ≤ (ε⁻¹ * y ^ (-ε)) ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) hlog_abs n
  have hexp : Real.exp (-(y / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hprod : |Real.log y| ^ n * y ^ (s / 2) ≤ ε⁻¹ ^ n * y ^ (s / 2 - n * ε) := by
    calc
      |Real.log y| ^ n * y ^ (s / 2)
          ≤ (ε⁻¹ * y ^ (-ε)) ^ n * y ^ (s / 2) :=
        mul_le_mul_of_nonneg_right hpow (rpow_nonneg hy0.le _)
      _ = ε⁻¹ ^ n * ((y ^ (-ε)) ^ n * y ^ (s / 2)) := by
        rw [mul_pow]; ring
      _ = ε⁻¹ ^ n * y ^ (s / 2 - n * ε) := by
        rw [← rpow_natCast (y ^ (-ε)) n, ← rpow_mul hy0.le, ← rpow_add hy0]
        congr 2
        ring
  have hexp_pos : 0 ≤ s / 2 - n * ε := by
    dsimp only [ε]
    have hpos : 0 < 2 * ((n : ℝ) + 1) := by positivity
    rw [sub_nonneg, ← mul_div_assoc, div_le_div_iff₀ hpos two_pos]
    nlinarith
  have hy_pow : y ^ (s / 2 - n * ε) ≤ 1 := Real.rpow_le_one hy0.le hy1 hexp_pos
  calc
    |Real.log y| ^ n * y ^ (s / 2) * Real.exp (-(y / 2))
        ≤ |Real.log y| ^ n * y ^ (s / 2) * 1 := by gcongr
    _ ≤ ε⁻¹ ^ n * 1 := by
      rw [mul_one]
      exact hprod.trans (mul_le_mul_of_nonneg_left hy_pow (by positivity))
    _ = ε⁻¹ ^ n := mul_one _

private lemma exists_bound_rpow_mul_exp_neg_half_Ioi (a : ℝ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ y ∈ Ioi (1 : ℝ), y ^ a * Real.exp (-(y / 2)) ≤ C₂ := by
  have htend : Tendsto (fun y : ℝ ↦ y ^ a * Real.exp (-(1 / 2) * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (1 / 2) one_half_pos
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let M : ℝ := max 1 R
  have h1M : 1 ≤ M := le_max_left 1 R
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ a * Real.exp (-(y / 2))) (Icc 1 M) := by
    refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id ?_) ?_
    · intro y hy; exact Or.inl (by linarith [hy.1])
    · fun_prop
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h1M) hcont
  let C₂ : ℝ := max 1 (y₀ ^ a * Real.exp (-(y₀ / 2)))
  refine ⟨C₂, le_trans zero_le_one (le_max_left _ _), fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ y := (mem_Ioi.mp hy).le
  by_cases hyM : y ≤ M
  · exact (hy₀ ⟨hy1, hyM⟩).trans (le_max_right _ _)
  · push Not at hyM
    have hyR : R ≤ y := (le_max_right 1 R).trans hyM.le
    have hlt := hR y hyR
    have heq : y ^ a * Real.exp (-(y / 2)) = y ^ a * Real.exp (-(1 / 2) * y) := by ring_nf
    rw [heq]
    exact hlt.le.trans (le_max_left _ _)

private lemma exists_bound_log_pow_mul_rpow_exp_neg_half_Ioi (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Ioi (0 : ℝ),
      |Real.log y| ^ n * y ^ (s / 2) * Real.exp (-(y / 2)) ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_bound_log_pow_mul_rpow_exp_neg_half_Ioc n hs
  obtain ⟨C₂, hC₂, h2⟩ := exists_bound_rpow_mul_exp_neg_half_Ioi (s / 2 + n)
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun y hy ↦ ?_⟩
  have hy0 : 0 < y := mem_Ioi.mp hy
  by_cases hy1 : y ≤ 1
  · exact (h1 y ⟨hy0, hy1⟩).trans (le_max_left _ _)
  · push Not at hy1
    have hlog_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1.le
    have hlog_le : |Real.log y| ^ n ≤ y ^ (n : ℝ) := by
      rw [abs_of_nonneg hlog_nonneg, rpow_natCast]
      exact pow_le_pow_left₀ hlog_nonneg (Real.log_le_self hy0.le) n
    calc
      |Real.log y| ^ n * y ^ (s / 2) * Real.exp (-(y / 2))
          ≤ y ^ (n : ℝ) * y ^ (s / 2) * Real.exp (-(y / 2)) := by gcongr
      _ = y ^ (s / 2 + n) * Real.exp (-(y / 2)) := by
        rw [← rpow_add hy0, add_comm]
      _ ≤ C₂ := h2 y hy1
      _ ≤ max C₁ C₂ := le_max_right _ _

/-- For every `s > 0` and `n : ℕ`, the function `y ↦ y ^ (s - 1) * (log y) ^ n * exp (-y)`
is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_log_pow_exp_neg_Ioi (n : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : ℝ ↦ y ^ (s - 1) * Real.log y ^ n * Real.exp (-y)) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := exists_bound_log_pow_mul_rpow_exp_neg_half_Ioi n hs
  refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_half_Ioi (half_pos hs)).const_mul C) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id ?_) ?_).mul ?_
    · intro y hy; exact Or.inl (mem_Ioi.mp hy).ne'
    · exact (Real.continuousOn_log.mono (fun y hy ↦ (mem_Ioi.mp hy).ne')).pow n
    · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := mem_Ioi.mp hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (rpow_pos_of_pos hy0 _), abs_of_pos (Real.exp_pos _)]
    have hsplit : y ^ (s - 1) * |Real.log y| ^ n * Real.exp (-y) =
        (|Real.log y| ^ n * y ^ (s / 2) * Real.exp (-(y / 2))) *
          (y ^ (s / 2 - 1) * Real.exp (-(y / 2))) := by
      have hr : y ^ (s - 1) = y ^ (s / 2) * y ^ (s / 2 - 1) := by
        rw [← rpow_add hy0]
        congr 1
        ring
      have he : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hr, he]
      ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (hC y hy)
      (mul_nonneg (rpow_nonneg hy0.le _) (Real.exp_pos _).le)

/-! ### General Gamma Integral and Derivative Formulas on `(0, ∞)` -/

/-- For `s > 0`, `∫₀^∞ y ^ (s - 1) * exp (-y) dy = Γ(s)`. -/
theorem integral_Ioi_rpow_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    ∫ y in Ioi (0 : ℝ), y ^ (s - 1) * Real.exp (-y) = Real.Gamma s := by
  rw [Real.Gamma_eq_integral hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  ring

/-- For `s > 0`, `∫₀^∞ y ^ (s - 1) * log y * exp (-y) dy = Γ'(s)`. -/
theorem integral_Ioi_rpow_mul_log_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    ∫ y in Ioi (0 : ℝ), y ^ (s - 1) * Real.log y * Real.exp (-y) = deriv Real.Gamma s := by
  rw [(Real.hasDerivAt_Gamma_of_pos hs).deriv]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  ring

/-- Differentiating `Γ'` under the integral sign gives
`Γ''(s) = ∫₀^∞ y ^ (s - 1) * (log y) ^ 2 * exp (-y) dy` for all `s > 0`. -/
theorem hasDerivAt_deriv_Gamma_of_pos {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv Real.Gamma)
      (∫ y in Ioi (0 : ℝ), y ^ (s - 1) * Real.log y ^ 2 * Real.exp (-y)) s := by
  let F : ℝ → ℝ → ℝ := fun t y ↦ y ^ (t - 1) * Real.log y * Real.exp (-y)
  let F' : ℝ → ℝ → ℝ := fun t y ↦ y ^ (t - 1) * Real.log y ^ 2 * Real.exp (-y)
  let bound : ℝ → ℝ := fun y ↦
    y ^ (s / 2 - 1) * Real.log y ^ 2 * Real.exp (-y) +
      y ^ ((s + 1) - 1) * Real.log y ^ 2 * Real.exp (-y)
  have hF_meas : ∀ᶠ t in 𝓝 s,
      AEStronglyMeasurable (F t) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Eventually.of_forall fun t ↦ ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id ?_) ?_).mul ?_
    · intro y hy; exact Or.inl (mem_Ioi.mp hy).ne'
    · exact Real.continuousOn_log.mono (fun y hy ↦ (mem_Ioi.mp hy).ne')
    · fun_prop
  have hF_int : Integrable (F s) (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 := integrableOn_rpow_mul_log_pow_exp_neg_Ioi 1 hs
    refine h1.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]
    ring
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id ?_) ?_).mul ?_
    · intro y hy; exact Or.inl (mem_Ioi.mp hy).ne'
    · exact (Real.continuousOn_log.mono (fun y hy ↦ (mem_Ioi.mp hy).ne')).pow 2
    · fun_prop
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_rpow_mul_log_pow_exp_neg_Ioi 2 (half_pos hs)).add
      (integrableOn_rpow_mul_log_pow_exp_neg_Ioi 2 (by linarith))
  have h_bound : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ t ∈ Ioo (s / 2) (s + 1), ‖F' t y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy t ht
    have hy0 : 0 < y := mem_Ioi.mp hy
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (rpow_pos_of_pos hy0 _), abs_of_nonneg (sq_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    have hrpow_le : y ^ (t - 1) ≤ y ^ (s / 2 - 1) + y ^ ((s + 1) - 1) := by
      by_cases hy1 : y ≤ 1
      · have hle : y ^ (t - 1) ≤ y ^ (s / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by linarith [ht.1])
        linarith [rpow_nonneg hy0.le ((s + 1) - 1)]
      · push Not at hy1
        have hle : y ^ (t - 1) ≤ y ^ ((s + 1) - 1) :=
          Real.rpow_le_rpow_of_exponent_le hy1.le (by linarith [ht.2])
        linarith [rpow_nonneg hy0.le (s / 2 - 1)]
    calc
      y ^ (t - 1) * Real.log y ^ 2 * Real.exp (-y)
          ≤ (y ^ (s / 2 - 1) + y ^ ((s + 1) - 1)) * Real.log y ^ 2 * Real.exp (-y) := by
        gcongr
      _ = y ^ (s / 2 - 1) * Real.log y ^ 2 * Real.exp (-y) +
            y ^ ((s + 1) - 1) * Real.log y ^ 2 * Real.exp (-y) := by ring
  have h_diff : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ t ∈ Ioo (s / 2) (s + 1), HasDerivAt (F · y) (F' t y) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy t _
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hd1 : HasDerivAt (fun u : ℝ ↦ y ^ (u - 1)) (Real.log y * 1 * y ^ (t - 1)) t :=
      ((hasDerivAt_id t).sub_const 1).const_rpow hy0
    convert hd1.mul_const (Real.log y * Real.exp (-y)) using 1
    · ext u
      dsimp only [F]
      ring_nf
    · dsimp only [F']
      ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (half_lt_self hs) (lt_add_one s))
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
  exact (integral_Ioi_rpow_mul_log_mul_exp_neg ht).symm

/-- For `s > 0`, `∫₀^∞ y ^ (s - 1) * (log y) ^ 2 * exp (-y) dy = Γ''(s)`. -/
theorem integral_Ioi_rpow_mul_log_sq_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    ∫ y in Ioi (0 : ℝ), y ^ (s - 1) * Real.log y ^ 2 * Real.exp (-y) =
      iteratedDeriv 2 Real.Gamma s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_Gamma_of_pos hs).deriv.symm

/-! ### Natural-Power Gamma Moment Identities -/

/-- For every `k : ℕ`, `∫₀^∞ y ^ k * exp (-y) dy = Γ(k + 1)`. -/
theorem integral_Ioi_pow_mul_exp_neg (k : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-y) = Real.Gamma (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [← integral_Ioi_rpow_mul_exp_neg hk]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- For every `k : ℕ`, `∫₀^∞ y ^ k * log y * exp (-y) dy = Γ'(k + 1)`. -/
theorem integral_Ioi_pow_mul_log_mul_exp_neg (k : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ k * Real.log y * Real.exp (-y) = deriv Real.Gamma (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [← integral_Ioi_rpow_mul_log_mul_exp_neg hk]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- For every `k : ℕ`, `∫₀^∞ y ^ k * (log y) ^ 2 * exp (-y) dy = Γ''(k + 1)`. -/
theorem integral_Ioi_pow_mul_log_sq_mul_exp_neg (k : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ k * Real.log y ^ 2 * Real.exp (-y) =
      iteratedDeriv 2 Real.Gamma (k + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [← integral_Ioi_rpow_mul_log_sq_mul_exp_neg hk]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-! ### Second Derivative of Gamma in Terms of Digamma and Trigamma -/

/-- For `x > 0`, `Γ''(x) = Γ(x) * (ψ(x) ^ 2 + ψ'(x))`. -/
theorem iteratedDeriv2_gamma_eq_mul_digamma_sq_add_polygamma {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 Real.Gamma x = Real.Gamma x * (Real.digamma x ^ 2 + Real.polygamma 1 x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hreg : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hreg_poly : ∀ k : ℕ, x + k ≠ 0 := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hΓ_diff : HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
    have hd := (Real.differentiableAt_Gamma hreg).hasDerivAt
    have hpsi : Real.digamma x = deriv Real.Gamma x / Real.Gamma x := by
      rw [Real.digamma_def, logDeriv_apply]
    rw [hpsi, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hx).ne']
    exact hd
  have hψ_diff : HasDerivAt Real.digamma (Real.polygamma 1 x) x := by
    have hd := (Real.differentiableAt_polygamma 0 hreg_poly).hasDerivAt
    rw [show Real.polygamma 0 = Real.digamma from funext Real.polygamma_zero] at hd
    rwa [Real.polygamma_one]
  have hprod : HasDerivAt (fun t : ℝ ↦ Real.Gamma t * Real.digamma t)
      (Real.Gamma x * (Real.digamma x ^ 2 + Real.polygamma 1 x)) x := by
    convert hΓ_diff.mul hψ_diff using 1
    ring
  have hev : deriv Real.Gamma =ᶠ[𝓝 x] fun t : ℝ ↦ Real.Gamma t * Real.digamma t := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    have ht0 : Real.Gamma t ≠ 0 := (Real.Gamma_pos_of_pos ht).ne'
    have hpsi : Real.digamma t = deriv Real.Gamma t / Real.Gamma t := by
      rw [Real.digamma_def, logDeriv_apply]
    rw [hpsi, mul_div_cancel₀ _ ht0]
  exact (hprod.congr_of_eventuallyEq hev).deriv

/-! ### Exact Closed-Form Values of `Γ`, `Γ'`, and `Γ''` at `1, 2, 3` -/

/-- `Γ(1) = 1`. -/
theorem gamma_one_val : Real.Gamma 1 = 1 :=
  Real.Gamma_one

/-- `Γ(2) = 1`. -/
theorem gamma_two_val : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  simp

/-- `Γ(3) = 2`. -/
theorem gamma_three_val : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  simp [Nat.factorial_two]

/-- `Γ'(1) = -γ`. -/
theorem deriv_gamma_one_val : deriv Real.Gamma 1 = -Real.eulerMascheroniConstant := by
  have h := Real.deriv_Gamma_nat 0
  norm_num at h
  exact h

/-- `Γ'(2) = 1 - γ`. -/
theorem deriv_gamma_two_val : deriv Real.Gamma 2 = 1 - Real.eulerMascheroniConstant := by
  have h := Real.deriv_Gamma_nat 1
  norm_num at h
  linarith

/-- `Γ'(3) = 3 - 2γ`. -/
theorem deriv_gamma_three_val : deriv Real.Gamma 3 = 3 - 2 * Real.eulerMascheroniConstant := by
  have h := Real.deriv_Gamma_nat 2
  norm_num [harmonic] at h
  linarith

private lemma digamma_two_val : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
  have h := Real.digamma_apply_add_one (x := 1) fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  norm_num [Real.digamma_one] at h
  linarith

private lemma digamma_three_val : Real.digamma 3 = 3 / 2 - Real.eulerMascheroniConstant := by
  have h := Real.digamma_apply_add_one (x := 2) fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  norm_num [digamma_two_val] at h
  linarith

private lemma polygamma_one_two_val : Real.polygamma 1 2 = Real.pi ^ 2 / 6 - 1 := by
  have h := Real.polygamma_add_one_of_pos (m := 1) le_rfl zero_lt_one
  norm_num [Real.polygamma_one_one] at h
  linarith

private lemma polygamma_one_three_val : Real.polygamma 1 3 = Real.pi ^ 2 / 6 - 5 / 4 := by
  have h := Real.polygamma_add_one_of_pos (m := 1) le_rfl two_pos
  norm_num [polygamma_one_two_val] at h
  linarith

/-- `Γ''(1) = γ ^ 2 + π ^ 2 / 6`. -/
theorem iteratedDeriv2_gamma_one_val :
    iteratedDeriv 2 Real.Gamma 1 = Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  rw [iteratedDeriv2_gamma_eq_mul_digamma_sq_add_polygamma zero_lt_one,
    gamma_one_val, Real.digamma_one, Real.polygamma_one_one]
  ring

/-- `Γ''(2) = γ ^ 2 - 2γ + π ^ 2 / 6`. -/
theorem iteratedDeriv2_gamma_two_val :
    iteratedDeriv 2 Real.Gamma 2 =
      Real.eulerMascheroniConstant ^ 2 - 2 * Real.eulerMascheroniConstant + Real.pi ^ 2 / 6 := by
  rw [iteratedDeriv2_gamma_eq_mul_digamma_sq_add_polygamma two_pos,
    gamma_two_val, digamma_two_val, polygamma_one_two_val]
  ring

/-- `Γ''(3) = 2 - 6γ + 2γ ^ 2 + π ^ 2 / 3`. -/
theorem iteratedDeriv2_gamma_three_val :
    iteratedDeriv 2 Real.Gamma 3 =
      2 - 6 * Real.eulerMascheroniConstant + 2 * Real.eulerMascheroniConstant ^ 2 +
        Real.pi ^ 2 / 3 := by
  rw [iteratedDeriv2_gamma_eq_mul_digamma_sq_add_polygamma (by norm_num),
    gamma_three_val, digamma_three_val, polygamma_one_three_val]
  ring

/-! ### Direct Closed-Form Gamma Moment Integrals (`k, n ∈ {0, 1, 2}`) -/

/-- `∫₀^∞ exp (-y) dy = 1`. -/
theorem integral_Ioi_exp_neg :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y) = 1 := by
  have h := integral_Ioi_pow_mul_exp_neg 0
  simpa [gamma_one_val] using h

/-- `∫₀^∞ y * exp (-y) dy = 1`. -/
theorem integral_Ioi_mul_exp_neg :
    ∫ y in Ioi (0 : ℝ), y * Real.exp (-y) = 1 := by
  have h := integral_Ioi_pow_mul_exp_neg 1
  norm_num [gamma_two_val] at h
  exact h

/-- `∫₀^∞ y ^ 2 * exp (-y) dy = 2`. -/
theorem integral_Ioi_sq_mul_exp_neg :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.exp (-y) = 2 := by
  have h := integral_Ioi_pow_mul_exp_neg 2
  norm_num [gamma_three_val] at h
  exact h

/-- `∫₀^∞ log y * exp (-y) dy = -γ`. -/
theorem integral_Ioi_log_mul_exp_neg :
    ∫ y in Ioi (0 : ℝ), Real.log y * Real.exp (-y) = -Real.eulerMascheroniConstant := by
  have h := integral_Ioi_pow_mul_log_mul_exp_neg 0
  simpa [deriv_gamma_one_val] using h

/-- `∫₀^∞ y * log y * exp (-y) dy = 1 - γ`. -/
theorem integral_Ioi_mul_log_mul_exp_neg :
    ∫ y in Ioi (0 : ℝ), y * Real.log y * Real.exp (-y) = 1 - Real.eulerMascheroniConstant := by
  have h := integral_Ioi_pow_mul_log_mul_exp_neg 1
  norm_num [deriv_gamma_two_val] at h
  exact h

/-- `∫₀^∞ y ^ 2 * log y * exp (-y) dy = 3 - 2γ`. -/
theorem integral_Ioi_sq_mul_log_mul_exp_neg :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.log y * Real.exp (-y) =
      3 - 2 * Real.eulerMascheroniConstant := by
  have h := integral_Ioi_pow_mul_log_mul_exp_neg 2
  norm_num [deriv_gamma_three_val] at h
  exact h

/-- `∫₀^∞ (log y) ^ 2 * exp (-y) dy = γ ^ 2 + π ^ 2 / 6`. -/
theorem integral_Ioi_log_sq_mul_exp_neg :
    ∫ y in Ioi (0 : ℝ), Real.log y ^ 2 * Real.exp (-y) =
      Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  have h := integral_Ioi_pow_mul_log_sq_mul_exp_neg 0
  simpa [iteratedDeriv2_gamma_one_val] using h

/-- `∫₀^∞ y * (log y) ^ 2 * exp (-y) dy = γ ^ 2 - 2γ + π ^ 2 / 6`. -/
theorem integral_Ioi_mul_log_sq_mul_exp_neg :
    ∫ y in Ioi (0 : ℝ), y * Real.log y ^ 2 * Real.exp (-y) =
      Real.eulerMascheroniConstant ^ 2 - 2 * Real.eulerMascheroniConstant + Real.pi ^ 2 / 6 := by
  have h := integral_Ioi_pow_mul_log_sq_mul_exp_neg 1
  norm_num [iteratedDeriv2_gamma_two_val] at h
  exact h

/-- `∫₀^∞ y ^ 2 * (log y) ^ 2 * exp (-y) dy = 2 - 6γ + 2γ ^ 2 + π ^ 2 / 3`. -/
theorem integral_Ioi_sq_mul_log_sq_mul_exp_neg :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.log y ^ 2 * Real.exp (-y) =
      2 - 6 * Real.eulerMascheroniConstant + 2 * Real.eulerMascheroniConstant ^ 2 +
        Real.pi ^ 2 / 3 := by
  have h := integral_Ioi_pow_mul_log_sq_mul_exp_neg 2
  norm_num [iteratedDeriv2_gamma_three_val] at h
  exact h

end Papers.arxiv_2602_16283
