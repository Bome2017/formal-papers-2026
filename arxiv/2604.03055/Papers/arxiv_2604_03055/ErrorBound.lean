module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Federico Umbricht, Diana Rubio,
   "Regularization operators for identifying the unknown source in the time-fractional
   convection-diffusion-reaction equation", arXiv:2604.03055 (v1),
   https://arxiv.org/abs/2604.03055, DOI: https://doi.org/10.1016/j.jco.2025.102013. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_03055.RegularizationOperators
public import Papers.arxiv_2604_03055.ParabolicExistence

/-!
# Analytical Estimation Error Bounds, Convergence Analysis, and Joint Non-Vacuity

This module formalizes Section 3.2.2 of `arXiv:2604.03055v1` under standard Lean axioms. We prove
the frequency-domain bias and noise propagation estimates, the $\mu$-dependent triangle-inequality
error bound, Theorem 4 establishing analytical estimation error bounds for all three regularization
families $R_\mu^i$ ($i \in \{0, 1, 2\}$ corresponding to $R_\mu^1, R_\mu^2, R_\mu^3$) under the
a priori parameter selection rule $\mu(\delta) = (\delta / \delta_M)^{1 / (p + 2)}$, the
asymptotic convergence analysis as $\delta \to 0^+$ and $p \to \infty$, and a joint
intended-domain non-vacuity witness showing that Theorems 1 and 4 hold simultaneously on smooth
non-trivial classical solutions for all admissible physical parameters.

## Main declarations

* `Papers.«arxiv-2604.03055».norm_sub_regFreqCLM_le_bias`,
  `Papers.«arxiv-2604.03055».norm_regFreqCLM_sub_lt`,
  `Papers.«arxiv-2604.03055».norm_sub_regularizedSourceFreq_le`,
  `Papers.«arxiv-2604.03055».norm_sub_regularizedSource_le_sSup`,
  `Papers.«arxiv-2604.03055».norm_sub_regularizedSource_lt_of_mu`: Section 3.2.2 bias, noise, and
  combined $\mu$-dependent error decomposition.
* `Papers.«arxiv-2604.03055».estimation_error_lt`,
  `Papers.«arxiv-2604.03055».estimation_error_real_lt`,
  `Papers.«arxiv-2604.03055».analytical_bound_estimation_error`,
  `Papers.«arxiv-2604.03055».analytical_bound_estimation_error_real`: Theorem 4 analytical error
  estimates for complex-valued and real-valued noisy data.
* `Papers.«arxiv-2604.03055».tendsto_cota_final_rhs_zero_of_two_lt`,
  `Papers.«arxiv-2604.03055».cota_final_rhs_ge_errConstK_of_le_two`,
  `Papers.«arxiv-2604.03055».not_tendsto_cota_final_rhs_zero_of_le_two`,
  `Papers.«arxiv-2604.03055».tendsto_cota_final_rhs_atTop_of_lt_two`: asymptotic behavior of the
  right-hand side of Eq. (53) as $\delta \to 0^+$ for $p > 2$ versus $0 < p \le 2$.
* `Papers.«arxiv-2604.03055».estimation_error_sharp_lt`,
  `Papers.«arxiv-2604.03055».estimation_error_sharp_ne_one_lt`,
  `Papers.«arxiv-2604.03055».tendsto_estimation_error_zero`,
  `Papers.«arxiv-2604.03055».lt_errConstK`,
  `Papers.«arxiv-2604.03055».not_errConstK_lt`,
  `Papers.«arxiv-2604.03055».tendsto_aprioriMu_atTop_one`,
  `Papers.«arxiv-2604.03055».tendsto_cota_final_rhs_atTop_p`,
  `Papers.«arxiv-2604.03055».norm_sub_regularizedSource_mu_one_pos`: sharpened Hölder error bounds,
  unconditional convergence for all $p > 0$, comparison $C < K_i$, limiting behavior as
  $p \to \infty$, and non-vanishing error at $\mu = 1$.
* `Papers.«arxiv-2604.03055».exists_joint_nonvacuous_source_identification`: simultaneous
  non-vacuity of Theorems 1 and 4 on classical parabolic solutions.

## Source correspondence

* `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`):
  * Section 3.2.2, Theorem 4 (`\label{boundestimate}`, `\label{mureg}`, `\label{cota_final}`) and
    proof equations `\label{ineq2teo2}`, `\label{dnormas}`, `\label{eq_aux_dem1}`,
    `\label{eq_aux_dem2}`, `\label{eq_aux_dem3}` (lines 985--1073):
    `norm_sub_regFreqCLM_le_bias`, `norm_regFreqCLM_sub_lt`, `norm_sub_regularizedSourceFreq_le`,
    `norm_sub_regularizedSource_le_sSup`, `norm_sub_regularizedSource_lt_of_mu`,
    `estimation_error_lt`, `estimation_error_real_lt`, `analytical_bound_estimation_error`,
    `analytical_bound_estimation_error_real`.
  * Section 3.2.2, Note 4 (first Note following Theorem 4, lines 1075--1085):
    `tendsto_cota_final_rhs_zero_of_two_lt`, `cota_final_rhs_ge_errConstK_of_le_two`,
    `not_tendsto_cota_final_rhs_zero_of_le_two`, `tendsto_cota_final_rhs_atTop_of_lt_two`,
    `estimation_error_sharp_lt`, `estimation_error_sharp_ne_one_lt`,
    `tendsto_estimation_error_zero`.
  * Section 3.2.2, Note 5 (second Note following Theorem 4, lines 1087--1095):
    `lt_errConstK`, `not_errConstK_lt`, `tendsto_aprioriMu_atTop_one`,
    `tendsto_cota_final_rhs_atTop_p`, `norm_sub_regularizedSource_mu_one_pos`.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_03055

open MeasureTheory Real Set Filter Complex
open scoped Topology

/-! ### Bias, Noise, and Triangle-Inequality Error Decomposition (Section 3.2.2) -/

/-- Frequency-domain regularization bias bound: if $\widehat{f} = \Lambda \widehat{y}$ almost
everywhere and $f \in H^p(\mathbb{R})$ with $p > 0$, then
$\|\widehat{f} - R_\mu^i \widehat{y}\|_{L^2} \le \bigl(\sup_\xi |(1 + \xi^2)^{-p / 2}
(1 - R_\mu^i(\xi) / \Lambda(\xi))|\bigr) \|f\|_{H^p}$. -/
theorem norm_sub_regFreqCLM_le_bias (i : Fin 3) {ω β ν x₀ α p μ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ : 0 < μ)
    {f yHat : Lp (α := ℝ) ℂ 2 volume}
    (hfy : (fourierL2 f : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ * (yHat : ℝ → ℂ) ξ)
    (hf : MemSobolevHp p f) :
    ‖fourierL2 f - regFreqCLM i ω β ν x₀ α μ yHat‖ ≤
      sSup (Set.range fun ξ : ℝ ↦
        ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
          (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) *
        sobolevHpNorm p f := by
  set S : ℝ := sSup (Set.range fun ξ : ℝ ↦
    ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
      (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖)
  have hS_ge : ∀ ξ : ℝ,
      ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖ ≤ S := fun ξ ↦
    le_csSup (bddAbove_range_bias_weight i hω hβ hν hx₀ hα₀ hα₁ hp) ⟨ξ, rfl⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg ((norm_nonneg _).trans (hS_ge 0)) (sobolevHpNorm_nonneg p f))
  rw [norm_sq_Lp_two_eq_integral, mul_pow, sobolevHpNorm_sq, ← integral_const_mul]
  refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (fourierL2 f - regFreqCLM i ω β ν x₀ α μ yHat))).mp
      (Lp.memLp (fourierL2 f - regFreqCLM i ω β ν x₀ α μ yHat)))
    (((memSobolevHp_iff p f).mp hf).const_mul (S ^ 2)) ?_
  filter_upwards [Lp.coeFn_sub (fourierL2 f) (regFreqCLM i ω β ν x₀ α μ yHat),
    coeFn_regFreqCLM i hω hβ hν hx₀ hα₀ hα₁ hμ yHat, hfy] with ξ hsub hreg hfyξ
  rw [hsub, Pi.sub_apply, hreg]
  have hΛ_ne : invSourceSymbol ω β ν x₀ α ξ ≠ 0 := invSourceSymbol_ne_zero hω hβ hν hx₀ hα₀ hα₁
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  have hprod_one : ((1 + ξ ^ 2) ^ (-p / 2) : ℝ) * ((1 + ξ ^ 2) ^ (p / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hpos, show -p / 2 + p / 2 = 0 by ring, Real.rpow_zero]
  have hfac : (fourierL2 f : ℝ → ℂ) ξ - regSymbol i ω β ν x₀ α μ ξ * (yHat : ℝ → ℂ) ξ =
      (((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)) *
        ((fourierL2 f : ℝ → ℂ) ξ * (((1 + ξ ^ 2) ^ (p / 2) : ℝ) : ℂ)) := by
    have h1 : (fourierL2 f : ℝ → ℂ) ξ - regSymbol i ω β ν x₀ α μ ξ * (yHat : ℝ → ℂ) ξ =
        (fourierL2 f : ℝ → ℂ) ξ *
          (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ) := by
      rw [hfyξ]; field_simp [hΛ_ne]
    rw [h1]
    calc (fourierL2 f : ℝ → ℂ) ξ *
            (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)
        = ((((1 + ξ ^ 2) ^ (-p / 2) : ℝ) : ℂ) * (((1 + ξ ^ 2) ^ (p / 2) : ℝ) : ℂ)) *
            ((fourierL2 f : ℝ → ℂ) ξ *
              (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)) := by
          rw [← Complex.ofReal_mul, hprod_one, Complex.ofReal_one, one_mul]
      _ = (((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
            (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)) *
            ((fourierL2 f : ℝ → ℂ) ξ * (((1 + ξ ^ 2) ^ (p / 2) : ℝ) : ℂ)) := by ring
  have hpow : ((1 + ξ ^ 2) ^ (p / 2) : ℝ) ^ 2 = (1 + ξ ^ 2) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  have hnorm_rhs : ‖(fourierL2 f : ℝ → ℂ) ξ * (((1 + ξ ^ 2) ^ (p / 2) : ℝ) : ℂ)‖ ^ 2 =
      ‖(fourierL2 f : ℝ → ℂ) ξ‖ ^ 2 * (1 + ξ ^ 2) ^ p := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow,
      hpow]
  rw [hfac, norm_mul, mul_pow, hnorm_rhs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS_ge ξ) 2) (by positivity)

/-- Strict frequency-domain noise propagation bound: for $0 < \mu < 1$, $\delta > 0$, and
$\|\widehat{y} - \widehat{y}_\delta\|_{L^2} \le \delta$,
$\|R_\mu^i \widehat{y} - R_\mu^i \widehat{y}_\delta\|_{L^2} < (\delta / \mu^2) M_i$. -/
theorem norm_regFreqCLM_sub_lt (i : Fin 3) {ω β ν x₀ α μ δ : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hδ : 0 < δ) {yHat yδHat : Lp (α := ℝ) ℂ 2 volume} (hyδ : ‖yHat - yδHat‖ ≤ δ) :
    ‖regFreqCLM i ω β ν x₀ α μ yHat - regFreqCLM i ω β ν x₀ α μ yδHat‖ <
      δ / μ ^ 2 * regBoundM i ω β ν x₀ α := by
  rw [← map_sub]
  calc ‖regFreqCLM i ω β ν x₀ α μ (yHat - yδHat)‖
      ≤ ‖regFreqCLM i ω β ν x₀ α μ‖ * ‖yHat - yδHat‖ := (regFreqCLM i ω β ν x₀ α μ).le_opNorm _
    _ ≤ ‖regFreqCLM i ω β ν x₀ α μ‖ * δ := mul_le_mul_of_nonneg_left hyδ (norm_nonneg _)
    _ < (regBoundM i ω β ν x₀ α / μ ^ 2) * δ :=
        mul_lt_mul_of_pos_right (norm_regFreqCLM_lt i hω hβ hν hx₀ hα₀ hα₁ hμ₀ hμ₁) hδ
    _ = δ / μ ^ 2 * regBoundM i ω β ν x₀ α := by ring

/-- Combined frequency-domain bias-plus-noise supremum bound obtained from the triangle inequality
and the Sobolev bias estimate. -/
theorem norm_sub_regularizedSourceFreq_le (i : Fin 3) {ω β ν x₀ α p μ : ℝ} (hω : 0 < ω)
    (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p)
    (hμ : 0 < μ) {f yHat yδHat : Lp (α := ℝ) ℂ 2 volume}
    (hfy : (fourierL2 f : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ * (yHat : ℝ → ℂ) ξ)
    (hf : MemSobolevHp p f) :
    ‖fourierL2 f - regularizedSourceFreq i ω β ν x₀ α μ yδHat‖ ≤
      sSup (Set.range fun ξ : ℝ ↦
        ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
          (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) *
        sobolevHpNorm p f +
      sSup (Set.range fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖) * ‖yHat - yδHat‖ := by
  rw [regularizedSourceFreq_def]
  have hsplit : fourierL2 f - regFreqCLM i ω β ν x₀ α μ yδHat =
      (fourierL2 f - regFreqCLM i ω β ν x₀ α μ yHat) +
        (regFreqCLM i ω β ν x₀ α μ yHat - regFreqCLM i ω β ν x₀ α μ yδHat) := by abel
  refine (hsplit ▸ norm_add_le _ _).trans (add_le_add
    (norm_sub_regFreqCLM_le_bias i hω hβ hν hx₀ hα₀ hα₁ hp hμ hfy hf) ?_)
  rw [← map_sub]
  exact norm_regFreqCLM_apply_le_sSup i hω hβ hν hx₀ hα₀ hα₁ hμ (yHat - yδHat)

/-- Time-domain supremum error bound via Parseval's identity for any classical parabolic solution
with $\|f\|_{H^p} \le C$ and $\|y - y_\delta\|_{L^2} \le \delta$. -/
theorem norm_sub_regularizedSource_le_sSup {α ω β ν x₀ p C μ δ : ℝ} {u : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hp : 0 < p) (hμ : 0 < μ)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C)
    {yδ : Lp (α := ℝ) ℂ 2 volume}
    (hyδ : ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ) (i : Fin 3) :
    ‖realToComplexL2 (hsol.f_memLp.toLp f) - regularizedSource i ω β ν x₀ α μ yδ‖ ≤
      C * sSup (Set.range fun ξ : ℝ ↦
        ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
          (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) +
      δ * sSup (Set.range fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖) := by
  have hSbias_nonneg : 0 ≤ sSup (Set.range fun ξ : ℝ ↦
      ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) :=
    (norm_nonneg _).trans (le_csSup (bddAbove_range_bias_weight i hω hβ hν hx₀ hα₀ hα₁ hp) ⟨0, rfl⟩)
  have hSreg_nonneg : 0 ≤ sSup (Set.range fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖) :=
    (norm_nonneg _).trans
      (le_csSup (bddAbove_range_norm_regSymbol i hω hβ hν hx₀ hα₀ hα₁ hμ) ⟨0, rfl⟩)
  have hfreq := norm_sub_regularizedSourceFreq_le i hω hβ hν hx₀ hα₀ hα₁ hp hμ
    (yδHat := fourierL2 yδ) (source_identification hα₀ hα₁ hω hβ hν hx₀ hsol).2 hf
  rw [norm_sub_regularizedSource_eq, ← regularizedSourceFreq_def]
  have hy_norm : ‖fourierL2 (realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y)) - fourierL2 yδ‖ ≤
      δ := by rwa [← map_sub, norm_fourierL2]
  exact hfreq.trans (add_le_add (mul_comm C _ ▸ mul_le_mul_of_nonneg_left hfC hSbias_nonneg)
    (mul_comm δ _ ▸ mul_le_mul_of_nonneg_left hy_norm hSreg_nonneg))

private lemma norm_sub_regularizedSource_lt_of_bias_bound {α ω β ν x₀ p C μ δ B : ℝ}
    {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hp : 0 < p) (hC : 0 ≤ C) (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hδ : 0 < δ) (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C)
    {yδ : Lp (α := ℝ) ℂ 2 volume}
    (hyδ : ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ) {i : Fin 3}
    (hB : sSup (Set.range fun ξ : ℝ ↦
      ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) ≤ B) :
    ‖realToComplexL2 (hsol.f_memLp.toLp f) - regularizedSource i ω β ν x₀ α μ yδ‖ <
      C * B + δ / μ ^ 2 * regBoundM i ω β ν x₀ α := by
  set fL2 := realToComplexL2 (hsol.f_memLp.toLp f)
  set yL2 := realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y)
  rw [norm_sub_regularizedSource_eq]
  have hsplit : fourierL2 fL2 - regFreqCLM i ω β ν x₀ α μ (fourierL2 yδ) =
      (fourierL2 fL2 - regFreqCLM i ω β ν x₀ α μ (fourierL2 yL2)) +
        (regFreqCLM i ω β ν x₀ α μ (fourierL2 yL2) -
          regFreqCLM i ω β ν x₀ α μ (fourierL2 yδ)) := by abel
  have hS_nonneg : 0 ≤ sSup (Set.range fun ξ : ℝ ↦
      ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) :=
    (norm_nonneg _).trans (le_csSup (bddAbove_range_bias_weight i hω hβ hν hx₀ hα₀ hα₁ hp) ⟨0, rfl⟩)
  have hbias_le : ‖fourierL2 fL2 - regFreqCLM i ω β ν x₀ α μ (fourierL2 yL2)‖ ≤ C * B :=
    ((norm_sub_regFreqCLM_le_bias i hω hβ hν hx₀ hα₀ hα₁ hp hμ₀
        (source_identification hα₀ hα₁ hω hβ hν hx₀ hsol).2 hf).trans
      (mul_le_mul_of_nonneg_left hfC hS_nonneg)).trans
      (mul_comm C _ ▸ mul_le_mul_of_nonneg_left hB hC)
  have hnoise_lt := norm_regFreqCLM_sub_lt i hω hβ hν hx₀ hα₀ hα₁ hμ₀ hμ₁ hδ
    (yHat := fourierL2 yL2) (yδHat := fourierL2 yδ) (by rwa [← map_sub, norm_fourierL2])
  exact (hsplit ▸ norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hbias_le hnoise_lt)

/-- Combined $\mu$-dependent strict estimation error bound for $0 < \mu < 1$ and $p > 0$:
$\|f - f_{\delta,\mu}^i\|_{L^2} < C \max\{\mu^2, \mu^p, \mu^{p - 2}\} + (\delta / \mu^2) M_i$. -/
theorem norm_sub_regularizedSource_lt_of_mu {α ω β ν x₀ p C μ δ : ℝ} {u : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hp : 0 < p) (hC : 0 ≤ C) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (hδ : 0 < δ)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C)
    {yδ : Lp (α := ℝ) ℂ 2 volume}
    (hyδ : ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ) (i : Fin 3) :
    ‖realToComplexL2 (hsol.f_memLp.toLp f) - regularizedSource i ω β ν x₀ α μ yδ‖ <
      C * max (μ ^ 2) (max (μ ^ p) (μ ^ (p - 2))) + δ / μ ^ 2 * regBoundM i ω β ν x₀ α :=
  norm_sub_regularizedSource_lt_of_bias_bound hα₀ hα₁ hω hβ hν hx₀ hp hC hμ₀ hμ₁ hδ hsol hf hfC
    hyδ (max_left_comm (μ ^ 2) (μ ^ p) (μ ^ (p - 2)) ▸
      sSup_bias_weight_le i hω hβ hν hx₀ hα₀ hα₁ hp hμ₀ hμ₁)

/-! ### Theorem 4: Analytical Error Bounds Under the A Priori Parameter Rule -/

/-- General real power identity for the a priori regularization parameter
$\mu(\delta)^s = (\delta / \delta_M)^{s / (p + 2)}$ for $\delta, \delta_M \ge 0$. -/
theorem aprioriMu_rpow {p δ δM : ℝ} (hδ : 0 ≤ δ) (hδM : 0 ≤ δM) (s : ℝ) :
    aprioriMu p δ δM ^ s = (δ / δM) ^ (s / (p + 2)) := by
  rw [aprioriMu_def, ← Real.rpow_mul (div_nonneg hδ hδM), one_div_mul_eq_div]

/-- Exact noise-amplification scaling identity
$\delta / \mu(\delta)^2 = \delta_M (\delta / \delta_M)^{p / (p + 2)}$ for $p > 0$ and
$\delta, \delta_M > 0$. -/
theorem div_aprioriMu_sq {p δ δM : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hδM : 0 < δM) :
    δ / aprioriMu p δ δM ^ 2 = δM * (δ / δM) ^ (p / (p + 2)) := by
  have hr_pos : 0 < δ / δM := div_pos hδ hδM
  have hp2 : p + 2 ≠ 0 := by linarith
  rw [aprioriMu_sq hδ.le hδM.le]
  calc δ / (δ / δM) ^ (2 / (p + 2))
      = δM * ((δ / δM) ^ (1 : ℝ) / (δ / δM) ^ (2 / (p + 2))) := by
        rw [Real.rpow_one]; field_simp [hδM.ne']
    _ = δM * (δ / δM) ^ (1 - 2 / (p + 2)) := by rw [← Real.rpow_sub hr_pos]
    _ = δM * (δ / δM) ^ (p / (p + 2)) := by congr 2; field_simp [hp2]; ring

private lemma err_combine_le {i : Fin 3} {ω β ν x₀ α δM C r R : ℝ} (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hδM : 0 < δM) (hr : r ≤ R) :
    C * R + δM * r * regBoundM i ω β ν x₀ α ≤ errConstK i ω β ν x₀ α δM C * R := by
  have hM_pos : 0 < regBoundM i ω β ν x₀ α := regBoundM_pos i hν hα₀ hα₁
  rw [errConstK_def, add_mul]
  exact add_le_add le_rfl (by
    rw [show δM * r * regBoundM i ω β ν x₀ α = δM * regBoundM i ω β ν x₀ α * r by ring]
    exact mul_le_mul_of_nonneg_left hr (by positivity))

/-- Explicit strict estimation error bound with constant $K_i = C + \delta_M M_i$ under the
a priori rule $\mu(\delta) = (\delta / \delta_M)^{1 / (p + 2)}$ for $0 < \delta < \delta_M$ and
$p > 0$. -/
theorem estimation_error_lt {α ω β ν x₀ p C δ δM : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hp : 0 < p) (hC : 0 ≤ C) (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C)
    (hδ : 0 < δ) (hδlt : δ < δM) {yδ : Lp (α := ℝ) ℂ 2 volume}
    (hyδ : ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ) (i : Fin 3) :
    ‖realToComplexL2 (hsol.f_memLp.toLp f) -
      regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) yδ‖ <
      errConstK i ω β ν x₀ α δM C *
        max ((δ / δM) ^ (2 / (p + 2)))
          (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))) := by
  have hδM : 0 < δM := hδ.trans hδlt
  have hlt := norm_sub_regularizedSource_lt_of_mu hα₀ hα₁ hω hβ hν hx₀ hp hC
    (aprioriMu_pos hδ hδM) (aprioriMu_lt_one hp hδ hδlt) hδ hsol hf hfC hyδ i
  rw [aprioriMu_rpow hδ.le hδM.le p, aprioriMu_rpow hδ.le hδM.le (p - 2),
    div_aprioriMu_sq hp hδ hδM, aprioriMu_sq hδ.le hδM.le] at hlt
  exact hlt.trans_le (err_combine_le hν hα₀ hα₁ hδM ((le_max_left _ _).trans (le_max_right _ _)))

/-- Explicit strict estimation error bound with constant $K_i = C + \delta_M M_i$ specialized to
real-valued noisy observations $y_\delta \in L^2(\mathbb{R}; \mathbb{R})$. -/
theorem estimation_error_real_lt {α ω β ν x₀ p C δ δM : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hp : 0 < p) (hC : 0 ≤ C) (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C)
    (hδ : 0 < δ) (hδlt : δ < δM) {yδ : Lp (α := ℝ) ℝ 2 volume}
    (hyδ : ‖(hsol.y_memLp hx₀.le).toLp y - yδ‖ ≤ δ) (i : Fin 3) :
    ‖realToComplexL2 (hsol.f_memLp.toLp f) -
      regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) (realToComplexL2 yδ)‖ <
      errConstK i ω β ν x₀ α δM C *
        max ((δ / δM) ^ (2 / (p + 2)))
          (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))) :=
  estimation_error_lt hα₀ hα₁ hω hβ hν hx₀ hp hC hsol hf hfC hδ hδlt
    (by rwa [← map_sub, norm_realToComplexL2]) i

/-- Analytical bound for the estimation error: for every classical $L^2(\mathbb{R})$ solution
$(u, f, y)$ with $f \in H^p(\mathbb{R})$ ($0 < p < \infty$), $\|f\|_{H^p} \le C$, and maximum
noise level $\delta_M > 0$, there exist strictly positive constants $K_i$ ($i \in \{0, 1, 2\}$)
independent of $\delta$ bounding $\|f - f_{\delta,\mu}^i\|_{L^2}$ under the a priori parameter
selection rule $\mu(\delta) = (\delta / \delta_M)^{1 / (p + 2)}$ for all $0 < \delta < \delta_M$
and all noisy data $y_\delta$ with $\|y - y_\delta\|_{L^2} \le \delta$. -/
theorem analytical_bound_estimation_error {α ω β ν x₀ p C δM : ℝ} {u : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hδM : 0 < δM) (hp : 0 < p) (hC : 0 < C)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C) :
    ∃ K : Fin 3 → ℝ, (∀ i, 0 < K i) ∧
      ∀ δ ∈ Ioo 0 δM, ∀ yδ : Lp (α := ℝ) ℂ 2 volume,
        ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ →
        ∀ i : Fin 3,
          ‖realToComplexL2 (hsol.f_memLp.toLp f) -
            regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) yδ‖ ≤
            K i * max ((δ / δM) ^ (2 / (p + 2)))
              (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))) :=
  ⟨fun i ↦ errConstK i ω β ν x₀ α δM C, fun i ↦ errConstK_pos i hν hα₀ hα₁ hδM hC,
    fun _ hδ _ hyδ i ↦
      (estimation_error_lt hα₀ hα₁ hω hβ hν hx₀ hp hC.le hsol hf hfC hδ.1 hδ.2 hyδ i).le⟩

/-- Analytical estimation error bound specialized to real-valued noisy observations
$y_\delta \in L^2(\mathbb{R}; \mathbb{R})$. -/
theorem analytical_bound_estimation_error_real {α ω β ν x₀ p C δM : ℝ} {u : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hδM : 0 < δM) (hp : 0 < p) (hC : 0 < C)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C) :
    ∃ K : Fin 3 → ℝ, (∀ i, 0 < K i) ∧
      ∀ δ ∈ Ioo 0 δM, ∀ yδ : Lp (α := ℝ) ℝ 2 volume,
        ‖(hsol.y_memLp hx₀.le).toLp y - yδ‖ ≤ δ →
        ∀ i : Fin 3,
          ‖realToComplexL2 (hsol.f_memLp.toLp f) -
            regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) (realToComplexL2 yδ)‖ ≤
            K i * max ((δ / δM) ^ (2 / (p + 2)))
              (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))) :=
  ⟨fun i ↦ errConstK i ω β ν x₀ α δM C, fun i ↦ errConstK_pos i hν hα₀ hα₁ hδM hC,
    fun _ hδ _ hyδ i ↦
      (estimation_error_real_lt hα₀ hα₁ hω hβ hν hx₀ hp hC.le hsol hf hfC hδ.1 hδ.2 hyδ i).le⟩

/-! ### Convergence Analysis, $0 < p \le 2$ Counterexample, and Sharpened Bounds -/

private lemma tendsto_div_rpow_nhdsGT_zero {δM a : ℝ} (hδM : 0 < δM) (ha : 0 < a) :
    Tendsto (fun δ : ℝ ↦ (δ / δM) ^ a) (𝓝[>] 0) (𝓝 0) := by
  have hcongr : (fun δ : ℝ ↦ (δ / δM) ^ a) =ᶠ[𝓝[>] 0] fun δ : ℝ ↦ δ ^ a / δM ^ a := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Real.div_rpow (mem_Ioi.mp hδ).le hδM.le a
  refine Tendsto.congr' hcongr.symm ?_
  have hnum : Tendsto (fun δ : ℝ ↦ δ ^ a) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      ((Real.continuous_rpow_const ha.le).tendsto 0).mono_left nhdsWithin_le_nhds
  simpa [zero_div] using hnum.div_const (δM ^ a)

/-- For $p > 2$ and $\delta_M > 0$, all three exponents $2 / (p + 2)$, $p / (p + 2)$, and
$(p - 2) / (p + 2)$ are strictly positive, so the three-term error bound converges to $0$ as
$\delta \to 0^+$. -/
theorem tendsto_cota_final_rhs_zero_of_two_lt {p δM : ℝ} (hp : 2 < p) (hδM : 0 < δM) (K : ℝ) :
    Tendsto (fun δ : ℝ ↦ K *
      max ((δ / δM) ^ (2 / (p + 2)))
        (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_div_rpow_nhdsGT_zero hδM (by positivity : 0 < 2 / (p + 2))
  have h2 := tendsto_div_rpow_nhdsGT_zero hδM (by positivity : 0 < p / (p + 2))
  have h3 := tendsto_div_rpow_nhdsGT_zero hδM (div_pos (by linarith) (by linarith) :
    0 < (p - 2) / (p + 2))
  simpa [max_self, mul_zero] using (h1.max (h2.max h3)).const_mul K

/-- Uniform positive lower bound on the three-term error bound when $0 < p \le 2$: for every
admissible parameter tuple and every $\delta \in (0, \delta_M)$, the third factor
$(\delta / \delta_M)^{(p - 2)/(p + 2)} \ge 1$ keeps the bound at least $K_i > 0$. -/
theorem cota_final_rhs_ge_errConstK_of_le_two (i : Fin 3) {ω β ν x₀ α δM C p δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hν : 0 < ν) (hδM : 0 < δM) (hC : 0 < C)
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) (hδ : δ ∈ Ioo 0 δM) :
    errConstK i ω β ν x₀ α δM C ≤
      errConstK i ω β ν x₀ α δM C *
        max ((δ / δM) ^ (2 / (p + 2)))
          (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))) := by
  have hone_le : (1 : ℝ) ≤ (δ / δM) ^ ((p - 2) / (p + 2)) := by
    simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge (div_pos hδ.1 hδM)
      ((div_lt_one hδM).mpr hδ.2).le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hK_pos : 0 < errConstK i ω β ν x₀ α δM C := errConstK_pos i hν hα₀ hα₁ hδM hC
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (hone_le.trans ((le_max_right _ _).trans (le_max_right _ _))) hK_pos.le

/-- Non-convergence of the three-term error bound to $0$ as $\delta \to 0^+$ for every
$0 < p \le 2$ and every admissible parameter tuple. -/
theorem not_tendsto_cota_final_rhs_zero_of_le_two (i : Fin 3) {ω β ν x₀ α δM C p : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hν : 0 < ν) (hδM : 0 < δM) (hC : 0 < C)
    (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    ¬ Tendsto (fun δ : ℝ ↦ errConstK i ω β ν x₀ α δM C *
      max ((δ / δM) ^ (2 / (p + 2)))
        (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))))
      (𝓝[>] 0) (𝓝 0) := by
  intro htend
  have hK_pos : 0 < errConstK i ω β ν x₀ α δM C := errConstK_pos i hν hα₀ hα₁ hδM hC
  obtain ⟨δ, hδ_mem, hδ_lt⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hδM)).and
      (htend.eventually (gt_mem_nhds hK_pos))).exists
  linarith [cota_final_rhs_ge_errConstK_of_le_two (ω := ω) (β := β) (x₀ := x₀)
    i hα₀ hα₁ hν hδM hC hp₀ hp₂ hδ_mem]

/-- For $0 < p < 2$, the negative exponent $(p - 2)/(p + 2)$ causes the three-term error bound to
diverge to $+\infty$ as $\delta \to 0^+$. -/
theorem tendsto_cota_final_rhs_atTop_of_lt_two (i : Fin 3) {ω β ν x₀ α δM C p : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hν : 0 < ν) (hδM : 0 < δM) (hC : 0 < C)
    (hp₀ : 0 < p) (hp₂ : p < 2) :
    Tendsto (fun δ : ℝ ↦ errConstK i ω β ν x₀ α δM C *
      max ((δ / δM) ^ (2 / (p + 2)))
        (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))))
      (𝓝[>] 0) atTop := by
  have hK_pos : 0 < errConstK i ω β ν x₀ α δM C := errConstK_pos i hν hα₀ hα₁ hδM hC
  have ha_pos : 0 < (2 - p) / (p + 2) := div_pos (by linarith) (by linarith)
  have hbase_nhds : Tendsto (fun δ : ℝ ↦ (δ / δM) ^ ((2 - p) / (p + 2))) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_div_rpow_nhdsGT_zero hδM ha_pos,
      Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
        Real.rpow_pos_of_pos (div_pos (mem_Ioi.mp hδ) hδM) _⟩
  refine tendsto_atTop_mono' _ ?_
    (Filter.Tendsto.const_mul_atTop hK_pos (Filter.Tendsto.inv_tendsto_nhdsGT_zero hbase_nhds))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have heq : ((δ / δM) ^ ((2 - p) / (p + 2)))⁻¹ = (δ / δM) ^ ((p - 2) / (p + 2)) := by
    rw [← Real.rpow_neg (div_nonneg (mem_Ioi.mp hδ).le hδM.le),
      show -((2 - p) / (p + 2)) = (p - 2) / (p + 2) by ring]
  rw [Pi.inv_apply, heq]
  exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hK_pos.le

/-- Sharpened Hölder estimation error bound valid for every $0 < p < \infty$ and every
$i \in \{0, 1, 2\}$:
$\|f - f_{\delta,\mu}^i\|_{L^2} < K_i \max\{(\delta / \delta_M)^{2 / (p + 2)},
(\delta / \delta_M)^{p / (2 (p + 2))}\}$. -/
theorem estimation_error_sharp_lt {α ω β ν x₀ p C δ δM : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hp : 0 < p) (hC : 0 ≤ C) (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C)
    (hδ : 0 < δ) (hδlt : δ < δM) {yδ : Lp (α := ℝ) ℂ 2 volume}
    (hyδ : ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ) (i : Fin 3) :
    ‖realToComplexL2 (hsol.f_memLp.toLp f) -
      regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) yδ‖ <
      errConstK i ω β ν x₀ α δM C *
        max ((δ / δM) ^ (2 / (p + 2))) ((δ / δM) ^ (p / (2 * (p + 2)))) := by
  have hδM : 0 < δM := hδ.trans hδlt
  have hμ₀ : 0 < aprioriMu p δ δM := aprioriMu_pos hδ hδM
  have hμ₁ : aprioriMu p δ δM < 1 := aprioriMu_lt_one hp hδ hδlt
  have hlt := norm_sub_regularizedSource_lt_of_bias_bound hα₀ hα₁ hω hβ hν hx₀ hp hC hμ₀ hμ₁ hδ
    hsol hf hfC hyδ (sSup_bias_weight_sharp_le i hω hβ hν hx₀ hα₀ hα₁ hp hμ₀ hμ₁)
  rw [aprioriMu_rpow hδ.le hδM.le (p / 2), div_div, div_aprioriMu_sq hp hδ hδM,
    aprioriMu_sq hδ.le hδM.le, max_comm] at hlt
  have hexp_le : p / (2 * (p + 2)) ≤ p / (p + 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hrpow_le : (δ / δM) ^ (p / (p + 2)) ≤ (δ / δM) ^ (p / (2 * (p + 2))) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hδ hδM) ((div_lt_one hδM).mpr hδlt).le hexp_le
  exact hlt.trans_le (err_combine_le hν hα₀ hα₁ hδM (hrpow_le.trans (le_max_right _ _)))

/-- Stronger sharpened Hölder estimation error bound for $i \in \{0, 2\}$ ($R_\mu^1$ and $R_\mu^3$)
valid for every $0 < p < \infty$:
$\|f - f_{\delta,\mu}^i\|_{L^2} < K_i \max\{(\delta / \delta_M)^{2 / (p + 2)},
(\delta / \delta_M)^{p / (p + 2)}\}$. -/
theorem estimation_error_sharp_ne_one_lt {α ω β ν x₀ p C δ δM : ℝ} {u : ℝ → ℝ → ℝ}
    {f y : ℝ → ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hp : 0 < p) (hC : 0 ≤ C)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C)
    (hδ : 0 < δ) (hδlt : δ < δM) {yδ : Lp (α := ℝ) ℂ 2 volume}
    (hyδ : ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ) {i : Fin 3} (hi : i ≠ 1) :
    ‖realToComplexL2 (hsol.f_memLp.toLp f) -
      regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) yδ‖ <
      errConstK i ω β ν x₀ α δM C *
        max ((δ / δM) ^ (2 / (p + 2))) ((δ / δM) ^ (p / (p + 2))) := by
  have hδM : 0 < δM := hδ.trans hδlt
  have hμ₀ : 0 < aprioriMu p δ δM := aprioriMu_pos hδ hδM
  have hμ₁ : aprioriMu p δ δM < 1 := aprioriMu_lt_one hp hδ hδlt
  have hB : sSup (Set.range fun ξ : ℝ ↦
      ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α (aprioriMu p δ δM) ξ / invSourceSymbol ω β ν x₀ α ξ)‖) ≤
      max (aprioriMu p δ δM ^ p) (aprioriMu p δ δM ^ 2) := by
    fin_cases i
    · exact sSup_bias_weight_zero_le hω hβ hν hx₀ hα₀ hα₁ hp hμ₀
    · exact absurd rfl hi
    · exact sSup_bias_weight_two_le hω hβ hν hx₀ hα₀ hα₁ hp hμ₀
  have hlt := norm_sub_regularizedSource_lt_of_bias_bound hα₀ hα₁ hω hβ hν hx₀ hp hC hμ₀ hμ₁ hδ
    hsol hf hfC hyδ hB
  rw [aprioriMu_rpow hδ.le hδM.le p, div_aprioriMu_sq hp hδ hδM,
    aprioriMu_sq hδ.le hδM.le, max_comm] at hlt
  exact hlt.trans_le (err_combine_le hν hα₀ hα₁ hδM (le_max_right _ _))

/-- Unconditional convergence of the regularized source estimates $f_{\delta,\mu(\delta)}^i$ to
$f$ in $L^2(\mathbb{R})$ as $\delta \to 0^+$ for every $0 < p < \infty$ (including $0 < p \le 2$)
and every $i \in \{0, 1, 2\}$. -/
theorem tendsto_estimation_error_zero {α ω β ν x₀ p C δM : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hp : 0 < p) (hC : 0 ≤ C) (hδM : 0 < δM)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)))
    (hfC : sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C) (i : Fin 3) :
    ∀ ε > 0, ∃ δ₀ ∈ Ioo 0 δM, ∀ δ ∈ Ioo 0 δ₀, ∀ yδ : Lp (α := ℝ) ℂ 2 volume,
      ‖realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y) - yδ‖ ≤ δ →
        ‖realToComplexL2 (hsol.f_memLp.toLp f) -
          regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) yδ‖ < ε := by
  intro ε hε
  have hlim : Tendsto (fun δ : ℝ ↦ errConstK i ω β ν x₀ α δM C *
      max ((δ / δM) ^ (2 / (p + 2))) ((δ / δM) ^ (p / (2 * (p + 2))))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_div_rpow_nhdsGT_zero hδM (by positivity : 0 < 2 / (p + 2))
    have h2 := tendsto_div_rpow_nhdsGT_zero hδM (by positivity : 0 < p / (2 * (p + 2)))
    simpa [max_self, mul_zero] using (h1.max h2).const_mul (errConstK i ω β ν x₀ α δM C)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨min r (δM / 2), ⟨lt_min hr_pos (half_pos hδM),
    (min_le_right r (δM / 2)).trans_lt (half_lt_self hδM)⟩, fun δ hδ yδ hyδ ↦ ?_⟩
  have hδ_lt_δM : δ < δM := hδ.2.trans ((min_le_right r (δM / 2)).trans_lt (half_lt_self hδM))
  have hδ_in_ball : δ ∈ Metric.ball (0 : ℝ) r ∩ Ioi 0 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1]
        exact hδ.2.trans_le (min_le_left r (δM / 2)), hδ.1⟩
  exact (estimation_error_sharp_lt hα₀ hα₁ hω hβ hν hx₀ hp hC hsol hf hfC hδ.1 hδ_lt_δM hyδ i).trans
    (hr_ball hδ_in_ball)

/-- For $\nu > 0$, $0 < \alpha \le 1$, and $\delta_M > 0$, the analytical error constant
$K_i = C + \delta_M M_i$ strictly exceeds the Sobolev bound $C$. -/
theorem lt_errConstK (i : Fin 3) {ω β ν x₀ α δM : ℝ} (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hδM : 0 < δM) (C : ℝ) :
    C < errConstK i ω β ν x₀ α δM C := by
  rw [errConstK_def]
  linarith [mul_pos hδM (regBoundM_pos (ω := ω) (β := β) (x₀ := x₀) i hν hα₀ hα₁)]

/-- For $\nu > 0$, $0 < \alpha \le 1$, and $\delta_M > 0$, the inequality $K_i < C$ never holds. -/
theorem not_errConstK_lt (i : Fin 3) {ω β ν x₀ α δM : ℝ} (hν : 0 < ν) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hδM : 0 < δM) (C : ℝ) :
    ¬ errConstK i ω β ν x₀ α δM C < C :=
  not_lt_of_gt (lt_errConstK i hν hα₀ hα₁ hδM C)

/-- For any fixed $\delta, \delta_M > 0$, the a priori regularization parameter
$\mu(\delta) = (\delta / \delta_M)^{1 / (p + 2)}$ tends to $1$ (rather than $0$) as
$p \to \infty$. -/
theorem tendsto_aprioriMu_atTop_one {δ δM : ℝ} (hδ : 0 < δ) (hδM : 0 < δM) :
    Tendsto (fun p : ℝ ↦ aprioriMu p δ δM) atTop (𝓝 1) := by
  have hr_pos : 0 < δ / δM := div_pos hδ hδM
  have hinv : Tendsto (fun p : ℝ ↦ (1 : ℝ) / (p + 2)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def, id_eq] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id)
  have harg : Tendsto (fun p : ℝ ↦ Real.log (δ / δM) * (1 / (p + 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul (Real.log (δ / δM))
  have hexp : Tendsto (fun p : ℝ ↦ Real.exp (Real.log (δ / δM) * (1 / (p + 2)))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  exact hexp.congr fun p ↦ by rw [aprioriMu_def, Real.rpow_def_of_pos hr_pos]

/-- Limiting behavior of the three-term error bound as $p \to \infty$: for fixed
$0 < \delta < \delta_M$, the right-hand side tends to $K$ rather than $0$. -/
theorem tendsto_cota_final_rhs_atTop_p {δ δM : ℝ} (hδ : 0 < δ) (hδlt : δ < δM) (K : ℝ) :
    Tendsto (fun p : ℝ ↦ K *
      max ((δ / δM) ^ (2 / (p + 2)))
        (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2)))))
      atTop (𝓝 K) := by
  have hδM : 0 < δM := hδ.trans hδlt
  have hr_pos : 0 < δ / δM := div_pos hδ hδM
  have hr_lt : δ / δM < 1 := (div_lt_one hδM).mpr hδlt
  have hinv : Tendsto (fun p : ℝ ↦ (p + 2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id)
  have hrpow_of : ∀ {e : ℝ → ℝ} {L : ℝ}, Tendsto e atTop (𝓝 L) →
      Tendsto (fun p : ℝ ↦ (δ / δM) ^ e p) atTop (𝓝 ((δ / δM) ^ L)) := fun {e L} he ↦ by
    rw [Real.rpow_def_of_pos hr_pos L]
    exact ((Real.continuous_exp.tendsto _).comp (he.const_mul (Real.log (δ / δM)))).congr
      fun p ↦ (Real.rpow_def_of_pos hr_pos (e p)).symm
  have he1 : Tendsto (fun p : ℝ ↦ (2 : ℝ) / (p + 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_zero] using hinv.const_mul (2 : ℝ)
  have he2 : Tendsto (fun p : ℝ ↦ p / (p + 2)) atTop (𝓝 1) := by
    refine (by simpa [sub_zero] using tendsto_const_nhds.sub he1 :
        Tendsto (fun p : ℝ ↦ (1 : ℝ) - 2 / (p + 2)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hp2 : p + 2 ≠ 0 := by linarith
    field_simp [hp2]; ring
  have he3 : Tendsto (fun p : ℝ ↦ (p - 2) / (p + 2)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun p : ℝ ↦ (4 : ℝ) / (p + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using hinv.const_mul (4 : ℝ)
    refine (by simpa [sub_zero] using tendsto_const_nhds.sub h4 :
        Tendsto (fun p : ℝ ↦ (1 : ℝ) - 4 / (p + 2)) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hp2 : p + 2 ≠ 0 := by linarith
    field_simp [hp2]; ring
  have h1 : Tendsto (fun p : ℝ ↦ (δ / δM) ^ (2 / (p + 2))) atTop (𝓝 1) := by
    simpa [Real.rpow_zero] using hrpow_of he1
  have h2 : Tendsto (fun p : ℝ ↦ (δ / δM) ^ (p / (p + 2))) atTop (𝓝 (δ / δM)) := by
    simpa [Real.rpow_one] using hrpow_of he2
  have h3 : Tendsto (fun p : ℝ ↦ (δ / δM) ^ ((p - 2) / (p + 2))) atTop (𝓝 (δ / δM)) := by
    simpa [Real.rpow_one] using hrpow_of he3
  have hmax : Tendsto (fun p : ℝ ↦
      max ((δ / δM) ^ (2 / (p + 2)))
        (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2))))) atTop (𝓝 1) := by
    simpa [max_self, max_eq_left hr_lt.le] using h1.max (h2.max h3)
  simpa [mul_one] using hmax.const_mul K

/-- At the limiting parameter $\mu = 1$ (corresponding to $p \to \infty$), even the noiseless
regularization error $\|f - f_{\delta, 1}^i\|_{L^2(\mathbb{R})}$ is strictly positive for every
classical parabolic solution with non-zero source $f \in L^2(\mathbb{R})$. -/
theorem norm_sub_regularizedSource_mu_one_pos {α ω β ν x₀ : ℝ} {u : ℝ → ℝ → ℝ} {f y : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y)
    (hf_ne : realToComplexL2 (hsol.f_memLp.toLp f) ≠ 0) (i : Fin 3) :
    0 < ‖realToComplexL2 (hsol.f_memLp.toLp f) -
      regularizedSource i ω β ν x₀ α 1 (realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y))‖ := by
  set fL2 := realToComplexL2 (hsol.f_memLp.toLp f)
  set yL2 := realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y)
  refine norm_pos_iff.mpr fun h0 ↦ hf_ne ?_
  have hf_eq_reg : fourierL2 fL2 = regFreqCLM i ω β ν x₀ α 1 (fourierL2 yL2) := by
    have h1 := congrArg fourierL2 (sub_eq_zero.mp h0)
    rwa [fourierL2_regularizedSource, regularizedSourceFreq_def] at h1
  have h1_lt : ∀ {ξ : ℝ}, ξ ≠ 0 → 1 < regFilterDenom i 1 ξ := fun {ξ} hξ ↦ by
    have hsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
    fin_cases i
    · simp only [Fin.zero_eta, regFilterDenom_zero]; linarith
    · simp only [Fin.mk_one, regFilterDenom_one]
      have h4 : 0 < ξ ^ 4 := by nlinarith
      linarith
    · simp only [Fin.reduceFinMk, regFilterDenom_two]
      exact Real.one_lt_exp_iff.mpr (by linarith)
  have hae_zero : (fourierL2 fL2 : ℝ → ℂ) =ᵐ[volume]
      ((0 : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) := by
    have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
      rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton]
    filter_upwards [Lp.ext_iff.mp hf_eq_reg, coeFn_regFreqCLM i hω hβ hν hx₀ hα₀ hα₁ one_pos
      (fourierL2 yL2), (source_identification hα₀ hα₁ hω hβ hν hx₀ hsol).2,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), hne0] with ξ heq hreg hfy hzero hξ
    rw [hzero, Pi.zero_apply]
    have hgt : 1 < regFilterDenom i 1 ξ := h1_lt hξ
    have hden_ne : (regFilterDenom i 1 ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hrel : (fourierL2 fL2 : ℝ → ℂ) ξ =
        (fourierL2 fL2 : ℝ → ℂ) ξ / (regFilterDenom i 1 ξ : ℂ) :=
      calc (fourierL2 fL2 : ℝ → ℂ) ξ
          = (regFreqCLM i ω β ν x₀ α 1 (fourierL2 yL2) : ℝ → ℂ) ξ := heq
        _ = regSymbol i ω β ν x₀ α 1 ξ * (fourierL2 yL2 : ℝ → ℂ) ξ := hreg
        _ = invSourceSymbol ω β ν x₀ α ξ * (fourierL2 yL2 : ℝ → ℂ) ξ /
              (regFilterDenom i 1 ξ : ℂ) := by rw [regSymbol_def, div_mul_eq_mul_div]
        _ = (fourierL2 fL2 : ℝ → ℂ) ξ / (regFilterDenom i 1 ξ : ℂ) :=
              congrArg (· / (regFilterDenom i 1 ξ : ℂ)) hfy.symm
    have hmul0 : ((regFilterDenom i 1 ξ : ℂ) - 1) * (fourierL2 fL2 : ℝ → ℂ) ξ = 0 := by
      have hm : (fourierL2 fL2 : ℝ → ℂ) ξ * (regFilterDenom i 1 ξ : ℂ) =
          (fourierL2 fL2 : ℝ → ℂ) ξ :=
        calc (fourierL2 fL2 : ℝ → ℂ) ξ * (regFilterDenom i 1 ξ : ℂ)
            = ((fourierL2 fL2 : ℝ → ℂ) ξ / (regFilterDenom i 1 ξ : ℂ)) *
                (regFilterDenom i 1 ξ : ℂ) := congrArg (· * (regFilterDenom i 1 ξ : ℂ)) hrel
          _ = (fourierL2 fL2 : ℝ → ℂ) ξ := div_mul_cancel₀ _ hden_ne
      linear_combination hm
    have hsub_ne : (regFilterDenom i 1 ξ : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact fun hc ↦ (ne_of_gt hgt) (Complex.ofReal_inj.mp (by simpa using hc))
    exact (mul_eq_zero.mp hmul0).resolve_left hsub_ne
  exact fourierL2.injective (by rw [map_zero]; exact Lp.ext hae_zero)

/-! ### Joint Intended-Domain Non-Vacuity -/

/-- Joint intended-domain non-vacuity: for every admissible choice of physical parameters
$0 < \alpha \le 1$, $\omega, \beta, \nu, x_0 > 0$, noise levels $0 < \delta < \delta_M$, and
Sobolev smoothness $p > 0$, there exist a classical solution `(u, f, y)` of the time-fractional
parabolic problem with non-zero source $f \in H^p(\mathbb{R})$ and non-zero interior observation
$y \in L^2(\mathbb{R})$, a strictly positive Sobolev bound $C > 0$, and a real-valued noisy
observation $y_\delta \in L^2(\mathbb{R}; \mathbb{R})$ with $0 < \|y - y_\delta\|_{L^2} \le \delta$
on which the frequency-domain source identification formulas, the three-term estimation error
bound, and the sharpened positive-exponent Hölder bound all hold simultaneously. -/
theorem exists_joint_nonvacuous_source_identification {α ω β ν x₀ δ δM p : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀)
    (hδ : 0 < δ) (hδlt : δ < δM) (hp : 0 < p) :
    ∃ (u : ℝ → ℝ → ℝ) (f y : ℝ → ℝ)
      (hsol : IsParabolicProblemSolution α ω β ν x₀ u f y) (C : ℝ)
      (yδ : Lp (α := ℝ) ℝ 2 volume),
      realToComplexL2 (hsol.f_memLp.toLp f) ≠ 0 ∧
      (hsol.y_memLp hx₀.le).toLp y ≠ 0 ∧
      0 < C ∧
      MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp f)) ∧
      sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp f)) ≤ C ∧
      0 < ‖(hsol.y_memLp hx₀.le).toLp y - yδ‖ ∧
      ‖(hsol.y_memLp hx₀.le).toLp y - yδ‖ ≤ δ ∧
      (∀ x : ℝ, ∀ hx : 0 ≤ x,
        (fourierL2 (realToComplexL2 ((hsol.u_memLp x hx).toLp (u x))) : ℝ → ℂ) =ᵐ[volume]
          fun ξ ↦ (1 - Complex.exp (-charRootH ω β ν α ξ * (x : ℂ))) / freqZ ν α ξ *
            (fourierL2 (realToComplexL2 (hsol.f_memLp.toLp f)) : ℝ → ℂ) ξ) ∧
      ((fourierL2 (realToComplexL2 (hsol.f_memLp.toLp f)) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ *
          (fourierL2 (realToComplexL2 ((hsol.y_memLp hx₀.le).toLp y)) : ℝ → ℂ) ξ) ∧
      (∀ i : Fin 3,
        ‖realToComplexL2 (hsol.f_memLp.toLp f) -
          regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) (realToComplexL2 yδ)‖ <
          errConstK i ω β ν x₀ α δM C *
            max ((δ / δM) ^ (2 / (p + 2)))
              (max ((δ / δM) ^ (p / (p + 2))) ((δ / δM) ^ ((p - 2) / (p + 2))))) ∧
      (∀ i : Fin 3,
        ‖realToComplexL2 (hsol.f_memLp.toLp f) -
          regularizedSource i ω β ν x₀ α (aprioriMu p δ δM) (realToComplexL2 yδ)‖ <
          errConstK i ω β ν x₀ α δM C *
            max ((δ / δM) ^ (2 / (p + 2))) ((δ / δM) ^ (p / (2 * (p + 2))))) := by
  obtain ⟨u, y, hsol, hy_ne⟩ := exists_classical_parabolicProblemSolution hα₀ hα₁ hω hβ hν hx₀
  have hf_eq : hsol.f_memLp.toLp canonicalSmoothSource = canonicalSmoothSourceL2 :=
    canonicalSmoothSourceL2_def.symm
  have hf_ne : realToComplexL2 (hsol.f_memLp.toLp canonicalSmoothSource) ≠ 0 :=
    hf_eq ▸ realToComplexL2_canonicalSmoothSourceL2_ne_zero
  have hf_mem : MemSobolevHp p (realToComplexL2 (hsol.f_memLp.toLp canonicalSmoothSource)) :=
    hf_eq ▸ memSobolevHp_canonicalSmoothSource p
  set C : ℝ := sobolevHpNorm p (realToComplexL2 (hsol.f_memLp.toLp canonicalSmoothSource))
  have hC_pos : 0 < C := by
    dsimp [C]
    rw [hf_eq]
    exact sobolevHpNorm_canonicalSmoothSource_pos p
  set yL2 : Lp (α := ℝ) ℝ 2 volume := (hsol.y_memLp hx₀.le).toLp y
  have hy_norm_pos : 0 < ‖yL2‖ := norm_pos_iff.mpr hy_ne
  set yδ : Lp (α := ℝ) ℝ 2 volume := yL2 + (δ / (2 * ‖yL2‖)) • yL2
  have hdiff_norm : ‖yL2 - yδ‖ = δ / 2 := by
    have hsub : yL2 - yδ = -(δ / (2 * ‖yL2‖)) • yL2 := by
      dsimp [yδ]; rw [sub_add_cancel_left, neg_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    field_simp [hy_norm_pos.ne']
  have hyδC_le : ‖realToComplexL2 yL2 - realToComplexL2 yδ‖ ≤ δ := by
    rw [← map_sub, norm_realToComplexL2, hdiff_norm]; linarith
  obtain ⟨hth1_u, hth1_f⟩ := source_identification hα₀ hα₁ hω hβ hν hx₀ hsol
  exact ⟨u, canonicalSmoothSource, y, hsol, C, yδ, hf_ne, hy_ne, hC_pos, hf_mem, le_rfl,
    hdiff_norm ▸ half_pos hδ, by rw [hdiff_norm]; linarith, hth1_u, hth1_f,
    fun i ↦ estimation_error_lt hα₀ hα₁ hω hβ hν hx₀ hp hC_pos.le hsol hf_mem le_rfl hδ hδlt
      hyδC_le i,
    fun i ↦ estimation_error_sharp_lt hα₀ hα₁ hω hβ hν hx₀ hp hC_pos.le hsol hf_mem le_rfl hδ hδlt
      hyδC_le i⟩

end Papers.arxiv_2604_03055
