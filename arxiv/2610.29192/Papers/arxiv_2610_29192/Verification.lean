module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Curvature-Scaled Sharpness-Aware Minimization: Convergence Beyond Smoothness",
   arXiv:2610.29192 (arXiv:2610.29192v1), https://arxiv.org/abs/2610.29192. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2610_29192.GradScaleRates
public import Papers.arxiv_2610_29192.LossScaleRates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Analytical Verification and Hilbert-Space Non-Vacuity (`arXiv:2610.29192v1`)

Analytical verification of the deterministic one-dimensional quadratic and quartic experiments
(parameter regime $\rho = \gamma = 1/8$, SAM two-cycle and non-convergence from $x_0 = 3$, USAM
iterates and divergence from $x_0 = 4$, CS-SAM convergence under both curvature scales, and exact
and asymptotic relative gradient distortion profiles), together with intended-domain joint
non-vacuity and concrete rate instantiations on arbitrary nontrivial real Hilbert spaces strictly
beyond classical $L$-smoothness, from Dimitris Oikonomou and Nicolas Loizou, *Curvature-Scaled
Sharpness-Aware Minimization: Convergence Beyond Smoothness* (`arXiv:2610.29192v1`,
`main.tex`). All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Parameter regime $\rho = \gamma = 1/8$: `csSamChi_one_eighth_pos`, `csSamC0_one_eighth_pos`,
  `csSamC0_one_eighth_nonneg`.
- Quadratic verification: `gradCurvatureScale_quadObj`, `lossCurvatureScale_quadObj`,
  `samStep_quadObj_verification`, `samTwoCycleAmp_quadObj_verification`,
  `samIter_quadObj_three_not_tendsto_zero`, `csSamPerturb_quadObj`, `csSamStep_quadObj`,
  `csSamIter_quadObj`, `csSamIter_quadObj_one_eighth`, `tendsto_csSamIter_quadObj_one_eighth`,
  `relGradDistortion_quadObj_csSamPerturb`, `relGradDistortion_quadObj_csSamPerturb_le_exp`.
- Quartic verification: `gradCurvatureScale_quarticObj`, `lossCurvatureScale_quarticObj`,
  `exists_ne_quarticObj`, `usam_quarticObj_threshold_lt_four`,
  `usamPerturb_quarticObj_four`, `usamIter_quarticObj_four_one`,
  `tendsto_abs_usamIter_quarticObj_four`, `tendsto_csSamIter_quarticObj_zero`,
  `tendsto_csSamIter_quarticObj_gradScale_one_eighth`,
  `tendsto_csSamIter_quarticObj_lossScale_one_eighth`, `relGradDistortion_quarticObj_csSamPerturb`,
  `relGradDistortion_quarticObj_gradScale_lt_exp`, `relGradDistortion_quarticObj_lossScale_lt_exp`,
  `tendsto_relGradDistortion_quarticObj_gradScale_{zero,atTop,atBot}`,
  `tendsto_relGradDistortion_quarticObj_lossScale_{zero,atTop,atBot}`.
- Hilbert-space joint non-vacuity & concrete rate instantiation: `hilbertQuarticObj`,
  `gradient_hilbertQuarticObj`, `fderiv_gradient_hilbertQuarticObj`,
  `norm_fderiv_gradient_hilbertQuarticObj_le`, `le_norm_fderiv_gradient_hilbertQuarticObj`,
  `not_isSmoothObjective_hilbertQuarticObj`, `exists_ne_hilbertQuarticObj`,
  `convexOn_hilbertQuarticObj`, `isMinOn_hilbertQuarticObj_zero`, `infVal_hilbertQuarticObj`,
  `isL0L1Objective_hilbertQuarticObj`, `isH0H1Objective_hilbertQuarticObj`,
  `isPLObjective_hilbertQuarticObj`, `joint_nonvacuity_beyond_smoothness`,
  `joint_nonvacuity_euclideanFin2`, `hilbertQuarticObj_csSam_rates`.

## Source correspondence

- ,  (`main.tex` L438–445, L1354–1376):
  `csSamChi_one_eighth_pos`, `csSamC0_one_eighth_pos`, `gradCurvatureScale_quadObj`,
  `lossCurvatureScale_quadObj`, `samTwoCycleAmp_quadObj_verification`,
  `samIter_quadObj_three_not_tendsto_zero`, `csSamIter_quadObj_one_eighth`,
  `tendsto_csSamIter_quadObj_one_eighth`, `relGradDistortion_quadObj_csSamPerturb`,
  `usam_quarticObj_threshold_lt_four`, `usamPerturb_quarticObj_four`,
  `usamIter_quarticObj_four_one`, `tendsto_abs_usamIter_quarticObj_four`,
  `tendsto_csSamIter_quarticObj_gradScale_one_eighth`,
  `tendsto_csSamIter_quarticObj_lossScale_one_eighth`, `relGradDistortion_quarticObj_csSamPerturb`,
  `relGradDistortion_quarticObj_gradScale_lt_exp`, `relGradDistortion_quarticObj_lossScale_lt_exp`.
- , ,
  ,  (`main.tex` L446–466):
  `tendsto_relGradDistortion_quarticObj_gradScale_zero`,
  `tendsto_relGradDistortion_quarticObj_gradScale_atTop`,
  `tendsto_relGradDistortion_quarticObj_lossScale_zero`,
  `tendsto_relGradDistortion_quarticObj_lossScale_atTop`.
- Joint non-vacuity and end-to-end instantiation of ,
  , and : `hilbertQuarticObj`,
  `not_isSmoothObjective_hilbertQuarticObj`, `joint_nonvacuity_beyond_smoothness`,
  `joint_nonvacuity_euclideanFin2`, `hilbertQuarticObj_csSam_rates`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_29192

/-! ### Step-size regime `ρ = 1 / 8, γ = 1 / 8` -/

section ParameterRegime

private lemma exp_one_eighth_lt : Real.exp (1 / 8) < 17 / 15 := by
  by_contra! hle
  have hpow : (17 / 15 : ℝ) ^ 8 ≤ Real.exp (1 / 8) ^ 8 := pow_le_pow_left₀ (by norm_num) hle 8
  rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 / 8 : ℝ) = 1 by norm_num] at hpow
  linarith [Real.exp_one_lt_d9]

private lemma exp_three_eighths_lt : Real.exp (3 * (1 / 8)) < 3 / 2 := by
  rw [show Real.exp (3 * (1 / 8)) = Real.exp (1 / 8) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
  exact (pow_lt_pow_left₀ exp_one_eighth_lt (Real.exp_nonneg _) (by decide)).trans (by norm_num)

private lemma one_third_lt_two_mul_log_two_sub_one : 1 / 3 < 2 * Real.log 2 - 1 := by
  have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    linarith [mul_lt_mul'' hexp1 hexp1 (Real.exp_nonneg 1) (by positivity),
      show (2.72 : ℝ) * 2.72 < (2 : ℝ) ^ 3 by norm_num]
  have hlog : 2 < Real.log ((2 : ℝ) ^ 3) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Strict positivity `0 < csSamChi (1 / 8) (1 / 8)` of the CS-SAM descent constant. -/
theorem csSamChi_one_eighth_pos : 0 < csSamChi (1 / 8) (1 / 8) := by
  rw [csSamChi_apply, expRemOmega_of_ne_zero (by norm_num : (1 / 8 : ℝ) ≠ 0),
    show (1 / 8 : ℝ) * ((Real.exp (1 / 8) - 1 - 1 / 8) / (1 / 8) ^ 2) =
      8 * (Real.exp (1 / 8) - 9 / 8) by ring]
  have hexp_lo : 9 / 8 < Real.exp (1 / 8) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 8 : ℝ) ≠ 0)]
  have hrem_lt : 8 * (Real.exp (1 / 8) - 9 / 8) < 1 / 15 := by linarith [exp_one_eighth_lt]
  have hprod : 8 * (Real.exp (1 / 8) - 9 / 8) * Real.exp (3 * (1 / 8)) < (1 / 15) * (3 / 2) :=
    mul_lt_mul'' hrem_lt exp_three_eighths_lt (by linarith) (Real.exp_nonneg _)
  linarith [exp_one_eighth_lt]

/-- Strict positivity `0 < csSamC0 (1 / 8) (1 / 8)` of the CS-SAM Fejér constant. -/
theorem csSamC0_one_eighth_pos : 0 < csSamC0 (1 / 8) (1 / 8) := by
  set c := 2 * Real.log 2 - 1
  have hc_gt : 1 / 3 < c := one_third_lt_two_mul_log_two_sub_one
  have hc_pos : 0 < c := by linarith
  rw [csSamC0_apply, show 1 - (1 / 8 : ℝ) * (Real.exp (1 / 8) - 1) / c -
      (1 / 8 : ℝ) * Real.exp (3 * (1 / 8)) / (2 * c) =
    (2 * c - ((1 / 4 : ℝ) * (Real.exp (1 / 8) - 1) +
      (1 / 8 : ℝ) * Real.exp (3 * (1 / 8)))) / (2 * c) by field_simp [hc_pos.ne']; ring]
  exact div_pos (by linarith [exp_one_eighth_lt, exp_three_eighths_lt]) (by linarith)

/-- Nonnegativity `0 ≤ csSamC0 (1 / 8) (1 / 8)` of the CS-SAM Fejér constant. -/
theorem csSamC0_one_eighth_nonneg : 0 ≤ csSamC0 (1 / 8) (1 / 8) := csSamC0_one_eighth_pos.le

end ParameterRegime

/-! ### Analytical verification on the one-dimensional quadratic objective -/

section QuadraticVerification

/-- On `quadObj`, `gradCurvatureScale 1 0 quadObj` equals `1` everywhere. -/
theorem gradCurvatureScale_quadObj : gradCurvatureScale 1 0 quadObj = fun _ ↦ 1 := by
  ext x; simp [gradCurvatureScale_apply]

/-- On `quadObj`, `lossCurvatureScale 1 0 quadObj` equals `1` everywhere. -/
theorem lossCurvatureScale_quadObj : lossCurvatureScale 1 0 quadObj = fun _ ↦ 1 := by
  ext x; simp [lossCurvatureScale_apply]

/-- Explicit SAM recurrence `samStep quadObj 1 (1 / 5) x = (4 / 5) * x - (1 / 5) * Real.sign x`
for every `x ≠ 0`. -/
theorem samStep_quadObj_verification {x : ℝ} (hx : x ≠ 0) :
    samStep quadObj 1 (1 / 5) x = (4 / 5) * x - (1 / 5) * Real.sign x := by
  rw [samStep_apply, samPerturb_quadObj hx, gradient_quadObj, smul_eq_mul]; ring

/-- At `r = 1` and `η = 1 / 5`, the SAM two-cycle amplitude on `quadObj` equals `1 / 9`. -/
theorem samTwoCycleAmp_quadObj_verification : samTwoCycleAmp 1 (1 / 5) = 1 / 9 := by
  rw [samTwoCycleAmp_apply]; norm_num

private lemma samIter_quadObj_three_odd_num (t : ℕ) :
    ∃ k : ℤ, (5 : ℝ) ^ t * samIter quadObj 1 (1 / 5) 3 t = 2 * (k : ℝ) + 1 := by
  induction t with
  | zero => exact ⟨1, by norm_num [samIter_zero]⟩
  | succ t ih =>
    rcases ih with ⟨k, hk⟩
    set xt := samIter quadObj 1 (1 / 5) 3 t
    have hxt_ne : xt ≠ 0 := fun h0 ↦
      (by exact_mod_cast (by omega : (2 * k + 1 : ℤ) ≠ 0) : (2 : ℝ) * k + 1 ≠ 0)
        (by simpa [xt, h0] using hk.symm)
    obtain ⟨m, hm⟩ : Odd ((5 : ℤ) ^ t) := Odd.pow ⟨2, by ring⟩
    have hmR : (5 : ℝ) ^ t = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [samIter_succ, samStep_quadObj_verification hxt_ne]
    rcases lt_or_gt_of_ne hxt_ne with hneg | hpos
    · exact ⟨4 * k + m + 2, by
        rw [Real.sign_of_neg hneg, pow_succ]; push_cast; linear_combination 4 * hk + hmR⟩
    · exact ⟨4 * k - m + 1, by
        rw [Real.sign_of_pos hpos, pow_succ]; push_cast; linear_combination 4 * hk - hmR⟩

/-- Initialized at `x₀ = 3` with `r = 1` and `η = 1 / 5`, fixed-radius SAM on `quadObj` never
hits `0` and fails to converge to `0`. -/
theorem samIter_quadObj_three_not_tendsto_zero :
    ¬ Tendsto (samIter quadObj 1 (1 / 5) 3) atTop (nhds 0) := by
  refine samIter_quadObj_not_tendsto_zero (by norm_num) (by norm_num) (by norm_num) fun t h0 ↦ ?_
  rcases samIter_quadObj_three_odd_num t with ⟨k, hk⟩
  rw [h0, mul_zero] at hk
  have hkZ : (0 : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  omega

/-- On `quadObj` with unit curvature scale `fun _ ↦ 1`, `csSamPerturb` gives `(1 + ρ) * x`. -/
theorem csSamPerturb_quadObj (ρ x : ℝ) : csSamPerturb quadObj (fun _ ↦ 1) ρ x = (1 + ρ) * x := by
  rw [csSamPerturb_apply, gradient_quadObj, smul_eq_mul]; ring

/-- On `quadObj` with unit curvature scale, `csSamStep` gives `(1 - γ * (1 + ρ)) * x`. -/
theorem csSamStep_quadObj (ρ γ x : ℝ) :
    csSamStep quadObj (fun _ ↦ 1) ρ γ x = (1 - γ * (1 + ρ)) * x := by
  rw [csSamStep_apply, csSamPerturb_quadObj, gradient_quadObj, smul_eq_mul]; ring

/-- Closed-form CS-SAM iterate `(1 - γ * (1 + ρ)) ^ t * x₀` on `quadObj`. -/
theorem csSamIter_quadObj (ρ γ x₀ : ℝ) (t : ℕ) :
    csSamIter quadObj (fun _ ↦ 1) ρ γ x₀ t = (1 - γ * (1 + ρ)) ^ t * x₀ := by
  induction t with
  | zero => simp [csSamIter_zero]
  | succ t ih => rw [csSamIter_succ, ih, csSamStep_quadObj]; ring

/-- At `ρ = γ = 1 / 8`, the CS-SAM trajectory on `quadObj` equals `(55 / 64) ^ t * x₀`. -/
theorem csSamIter_quadObj_one_eighth (x₀ : ℝ) (t : ℕ) :
    csSamIter quadObj (fun _ ↦ 1) (1 / 8) (1 / 8) x₀ t = (55 / 64 : ℝ) ^ t * x₀ := by
  rw [csSamIter_quadObj]; norm_num

/-- At `ρ = γ = 1 / 8`, CS-SAM on `quadObj` converges linearly to `0` from every `x₀ : ℝ`. -/
theorem tendsto_csSamIter_quadObj_one_eighth (x₀ : ℝ) :
    Tendsto (csSamIter quadObj (fun _ ↦ 1) (1 / 8) (1 / 8) x₀) atTop (nhds 0) := by
  rw [funext (csSamIter_quadObj_one_eighth x₀), show (0 : ℝ) = 0 * x₀ by ring]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const x₀

/-- On `quadObj` with unit scale, CS-SAM distortion equals `ρ` at every `x ≠ 0` (`ρ ≥ 0`). -/
theorem relGradDistortion_quadObj_csSamPerturb {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ≠ 0) :
    relGradDistortion quadObj x (csSamPerturb quadObj (fun _ ↦ 1) ρ x - x) = ρ := by
  rw [csSamPerturb_quadObj, relGradDistortion_apply, gradient_quadObj, gradient_quadObj,
    show x + ((1 + ρ) * x - x) - x = ρ * x by ring, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hρ, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hx)]

/-- On `quadObj` with unit scale, CS-SAM distortion is at most `Real.exp ρ - 1` (`x ≠ 0`). -/
theorem relGradDistortion_quadObj_csSamPerturb_le_exp {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : x ≠ 0) :
    relGradDistortion quadObj x (csSamPerturb quadObj (fun _ ↦ 1) ρ x - x) ≤ Real.exp ρ - 1 := by
  rw [relGradDistortion_quadObj_csSamPerturb hρ hx]; linarith [Real.add_one_le_exp ρ]

end QuadraticVerification

/-! ### Analytical verification on the one-dimensional quartic objective -/

section QuarticVerification

/-- On `quarticObj`, `gradCurvatureScale 4 1 quarticObj x = 4 + |x| ^ 3`. -/
theorem gradCurvatureScale_quarticObj (x : ℝ) :
    gradCurvatureScale 4 1 quarticObj x = 4 + |x| ^ 3 := by
  rw [gradCurvatureScale_apply, gradient_quarticObj, Real.norm_eq_abs, abs_pow, one_mul]

/-- On `quarticObj`, `lossCurvatureScale 3 3 quarticObj x = 3 + 3 * x ^ 4 / 4`. -/
theorem lossCurvatureScale_quarticObj (x : ℝ) :
    lossCurvatureScale 3 3 quarticObj x = 3 + 3 * x ^ 4 / 4 := by
  rw [lossCurvatureScale_apply, quarticObj_apply, infVal_quarticObj]; ring

/-- `quarticObj` is nonconstant on `ℝ`. -/
theorem exists_ne_quarticObj : ∃ x y : ℝ, quarticObj x ≠ quarticObj y :=
  ⟨0, 1, by simp [quarticObj_apply]⟩

/-- For `ρ = 1 / 8` and `η = 1 / 32`, `x₀ = 4` strictly exceeds `(2 / (η * ρ ^ 3)) ^ (1 / 8)`. -/
theorem usam_quarticObj_threshold_lt_four :
    (2 / ((1 / 32 : ℝ) * (1 / 8 : ℝ) ^ 3)) ^ (1 / 8 : ℝ) < |(4 : ℝ)| := by
  by_contra! hle
  have hpow := pow_le_pow_left₀ (abs_nonneg (4 : ℝ)) hle 8
  rw [← Real.rpow_mul_natCast (by norm_num), show (1 / 8 : ℝ) * (8 : ℕ) = 1 by norm_num,
    Real.rpow_one] at hpow
  norm_num at hpow

/-- Starting at `x₀ = 4` with `ρ = 1 / 8`, `usamPerturb quarticObj (1 / 8) 4 = 12`. -/
theorem usamPerturb_quarticObj_four : usamPerturb quarticObj (1 / 8) 4 = 12 := by
  rw [usamPerturb_quarticObj]; norm_num

/-- Starting at `x₀ = 4` with `ρ = 1 / 8` and `η = 1 / 32`, `usamIter quarticObj` at step `1`
equals `-50`. -/
theorem usamIter_quarticObj_four_one : usamIter quarticObj (1 / 8) (1 / 32) 4 1 = -50 := by
  rw [usamIter_succ, usamIter_zero, usamStep_quarticObj]; norm_num

/-- Starting at `x₀ = 4` with `ρ = 1 / 8` and `η = 1 / 32`, USAM on `quarticObj` diverges in
magnitude (`|x_t| → ∞`). -/
theorem tendsto_abs_usamIter_quarticObj_four :
    Tendsto (fun t ↦ |usamIter quarticObj (1 / 8) (1 / 32) 4 t|) atTop atTop :=
  tendsto_abs_usamIter_quarticObj_atTop (by norm_num) (by norm_num)
    usam_quarticObj_threshold_lt_four

/-- Under any `κ`-admissible curvature scale `M` on `quarticObj` with `ρ ≥ 0`, `γ > 0`,
`0 < csSamChi ρ γ`, and `0 ≤ csSamC0 ρ γ`, CS-SAM converges to `0` from every `x₀ : ℝ`. -/
theorem tendsto_csSamIter_quarticObj_zero {κ : ℝ} {M : ℝ → ℝ}
    (hM : IsAdmissibleCurvatureScale κ quarticObj M) {ρ γ : ℝ} (hρ : 0 ≤ ρ) (hγ : 0 < γ)
    (hχ : 0 < csSamChi ρ γ) (hc₀ : 0 ≤ csSamC0 ρ γ) (x₀ : ℝ) :
    Tendsto (csSamIter quarticObj M ρ γ x₀) atTop (nhds 0) := by
  rcases eq_or_ne x₀ 0 with rfl | hx₀
  · rw [show csSamIter quarticObj M ρ γ 0 = fun _ ↦ (0 : ℝ) from funext fun t ↦
      (csSamIter_eq_of_gradient_eq_zero (t₀ := 0) (by simp [csSamIter_zero, gradient_quarticObj])
        (Nat.zero_le t)).trans (csSamIter_zero ..)]
    exact tendsto_const_nhds
  · set x : ℕ → ℝ := csSamIter quarticObj M ρ γ x₀
    set B : ℝ := M 0 * Real.exp (κ * |x₀|)
    have hB_pos : 0 < B := mul_pos (hM.pos 0) (Real.exp_pos _)
    have hx0_sq : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀
    have habs_le : ∀ t : ℕ, |x t| ≤ |x₀| := fun t ↦ by
      simpa [x] using norm_csSamIter_sub_le convexOn_quarticObj isMinOn_quarticObj_zero hM hρ hγ
        hc₀ x₀ t
    have hM_le : ∀ t : ℕ, M (x t) ≤ B := fun t ↦ by
      have h1 := hM.apply_le_mul_exp 0 (x t); rw [sub_zero, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (habs_le t) hM.κ_nonneg)) (hM.nonneg 0))
    set c : ℝ := γ * Real.exp (-ρ) * csSamChi ρ γ
    have hc_pos : 0 < c := mul_pos (mul_pos hγ (Real.exp_pos (-ρ))) hχ
    set β : ℝ := c * (16 / (x₀ ^ 2 * B))
    have hβ_pos : 0 < β := mul_pos hc_pos (div_pos (by norm_num) (mul_pos hx0_sq hB_pos))
    have hrec : ∀ t : ℕ, quarticObj (x (t + 1)) - infVal quarticObj ≤
        (quarticObj (x t) - infVal quarticObj) -
          β * (quarticObj (x t) - infVal quarticObj) ^ 2 := fun t ↦ by
      have hd := (lem_descent hM hρ hγ hχ x₀ t).1.trans (lem_descent hM hρ hγ hχ x₀ t).2
      have hxt_sq : (x t) ^ 2 ≤ x₀ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x t)) (habs_le t) 2
      have hq_sq : (16 / x₀ ^ 2) * (quarticObj (x t)) ^ 2 ≤ ‖gradient quarticObj (x t)‖ ^ 2 := by
        rw [quarticObj_apply, gradient_quarticObj, Real.norm_eq_abs, sq_abs, div_mul_eq_mul_div,
          div_le_iff₀ hx0_sq]
        linarith [mul_le_mul_of_nonneg_right hxt_sq (by positivity : 0 ≤ (x t) ^ 6),
          show 16 * ((x t) ^ 4 / 4) ^ 2 = (x t) ^ 2 * (x t) ^ 6 by ring,
          show ((x t) ^ 3) ^ 2 * x₀ ^ 2 = x₀ ^ 2 * (x t) ^ 6 by ring]
      have hdiv_ge : (16 / (x₀ ^ 2 * B)) * (quarticObj (x t)) ^ 2 ≤
          ‖gradient quarticObj (x t)‖ ^ 2 / M (x t) :=
        ((show (16 / (x₀ ^ 2 * B)) * (quarticObj (x t)) ^ 2 =
          ((16 / x₀ ^ 2) * (quarticObj (x t)) ^ 2) / B by ring).trans_le
          (div_le_div_of_nonneg_right hq_sq hB_pos.le)).trans
          (div_le_div_of_nonneg_left (sq_nonneg _) (hM.pos (x t)) (hM_le t))
      rw [infVal_quarticObj, sub_zero]
      linarith [mul_le_mul_of_nonneg_left hdiv_ge hc_pos.le,
        show c * ((16 / (x₀ ^ 2 * B)) * (quarticObj (x t)) ^ 2) =
          β * (quarticObj (x t)) ^ 2 by dsimp [β]; ring]
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (4 / (β * ε ^ 4)))
    have hN1 : 1 ≤ N := by exact_mod_cast ((le_max_left _ _).trans_lt hN).le
    refine ⟨N, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := hN1.trans ht
    have hbound := lem_recursion (antitone_csSamIter_sub_infVal hM hρ hγ hχ x₀) hrec hβ_pos ht1
    rw [infVal_quarticObj, sub_zero, quarticObj_apply] at hbound
    have hgt : 4 / (β * ε ^ 4) < (t : ℝ) :=
      ((le_max_right _ _).trans_lt hN).trans_le (Nat.cast_le.mpr ht)
    have hlt_pow : |x t| ^ 4 < ε ^ 4 := by
      rw [Even.pow_abs (by decide : Even 4)]
      have h1 : 1 / (β * (t : ℝ)) < ε ^ 4 / 4 := by
        rw [div_lt_div_iff₀ (mul_pos hβ_pos (Nat.cast_pos.mpr ht1)) (by norm_num)]
        linarith [(div_lt_iff₀ (mul_pos hβ_pos (pow_pos hε 4))).mp hgt]
      linarith
    rw [Real.dist_eq, sub_zero]; by_contra! hge
    exact hlt_pow.not_ge (pow_le_pow_left₀ hε.le hge 4)

/-- At `ρ = γ = 1 / 8`, CS-SAM with `gradCurvatureScale 4 1 quarticObj` converges to `0` from
every `x₀ : ℝ`. -/
theorem tendsto_csSamIter_quarticObj_gradScale_one_eighth (x₀ : ℝ) :
    Tendsto (csSamIter quarticObj (gradCurvatureScale 4 1 quarticObj) (1 / 8) (1 / 8) x₀)
      atTop (nhds 0) :=
  tendsto_csSamIter_quarticObj_zero (prop_admissible_gradScale isL0L1Objective_quarticObj)
    (by norm_num) (by norm_num) csSamChi_one_eighth_pos csSamC0_one_eighth_nonneg x₀

/-- At `ρ = γ = 1 / 8`, CS-SAM with `lossCurvatureScale 3 3 quarticObj` converges to `0` from
every `x₀ : ℝ`. -/
theorem tendsto_csSamIter_quarticObj_lossScale_one_eighth (x₀ : ℝ) :
    Tendsto (csSamIter quarticObj (lossCurvatureScale 3 3 quarticObj) (1 / 8) (1 / 8) x₀)
      atTop (nhds 0) :=
  tendsto_csSamIter_quarticObj_zero
    (isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant isH0H1Objective_quarticObj
      exists_ne_quarticObj)
    (by norm_num) (by norm_num) csSamChi_one_eighth_pos csSamC0_one_eighth_nonneg x₀

/-- Closed-form CS-SAM relative gradient distortion `(1 + ρ * x ^ 2 / M x) ^ 3 - 1` on `quarticObj`
for any positive scale `M x > 0`, `ρ ≥ 0`, and `x ≠ 0`. -/
theorem relGradDistortion_quarticObj_csSamPerturb {M : ℝ → ℝ} {ρ x : ℝ}
    (hρ : 0 ≤ ρ) (hM : 0 < M x) (hx : x ≠ 0) :
    relGradDistortion quarticObj x (csSamPerturb quarticObj M ρ x - x) =
      (1 + ρ * x ^ 2 / M x) ^ 3 - 1 := by
  have hx3 : |x ^ 3| ≠ 0 := abs_ne_zero.mpr (pow_ne_zero 3 hx)
  have hratio : 0 ≤ ρ * x ^ 2 / M x := div_nonneg (mul_nonneg hρ (sq_nonneg x)) hM.le
  have hnonneg : 0 ≤ (1 + ρ * x ^ 2 / M x) ^ 3 - 1 := by
    linarith [pow_le_pow_left₀ zero_le_one (by linarith : 1 ≤ 1 + ρ * x ^ 2 / M x) 3]
  have hdiff : (x + ((x + (ρ / M x) • x ^ 3) - x)) ^ 3 - x ^ 3 =
      ((1 + ρ * x ^ 2 / M x) ^ 3 - 1) * x ^ 3 := by rw [smul_eq_mul]; field_simp [hM.ne']; ring
  rw [csSamPerturb_apply, gradient_quarticObj, relGradDistortion_apply, gradient_quarticObj,
    gradient_quarticObj, hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hnonneg, mul_div_cancel_right₀ _ hx3]

private lemma relGradDistortion_quarticObj_lt_exp_of_three_sq_le {M : ℝ → ℝ} {ρ x : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M x) (h3x2 : 3 * x ^ 2 ≤ M x) (hx : x ≠ 0) :
    relGradDistortion quarticObj x (csSamPerturb quarticObj M ρ x - x) ≤ (1 + ρ / 3) ^ 3 - 1 ∧
      relGradDistortion quarticObj x (csSamPerturb quarticObj M ρ x - x) < Real.exp ρ - 1 := by
  rw [relGradDistortion_quarticObj_csSamPerturb hρ.le hM hx]
  have hle : ρ * x ^ 2 / M x ≤ ρ / 3 := by rw [div_le_div_iff₀ hM (by norm_num)]; nlinarith
  have hpow : (1 + ρ * x ^ 2 / M x) ^ 3 ≤ (1 + ρ / 3) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (show 1 + ρ * x ^ 2 / M x ≤ 1 + ρ / 3 by linarith) 3
  have hexp : (1 + ρ / 3) ^ 3 < Real.exp ρ := by
    have hlt : 1 + ρ / 3 < Real.exp (ρ / 3) := by
      linarith [Real.add_one_lt_exp (by positivity : ρ / 3 ≠ 0)]
    exact (pow_lt_pow_left₀ hlt (by positivity) (by decide)).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf)
  exact ⟨by linarith, by linarith⟩

/-- On `quarticObj` with `gradCurvatureScale 4 1 quarticObj`, for every `ρ > 0` and `x ≠ 0`, the
CS-SAM distortion peaks at `(1 + ρ / 3) ^ 3 - 1` and stays strictly below `Real.exp ρ - 1`. -/
theorem relGradDistortion_quarticObj_gradScale_lt_exp {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ≠ 0) :
    relGradDistortion quarticObj x
        (csSamPerturb quarticObj (gradCurvatureScale 4 1 quarticObj) ρ x - x) ≤
      (1 + ρ / 3) ^ 3 - 1 ∧
    relGradDistortion quarticObj x
        (csSamPerturb quarticObj (gradCurvatureScale 4 1 quarticObj) ρ x - x) < Real.exp ρ - 1 := by
  refine relGradDistortion_quarticObj_lt_exp_of_three_sq_le hρ
    (gradCurvatureScale_pos (by norm_num) (by norm_num) quarticObj x) ?_ hx
  rw [gradCurvatureScale_quarticObj]
  linarith [mul_nonneg (by positivity : 0 ≤ |x| + 1) (sq_nonneg (|x| - 2)), sq_abs x,
    show (|x| + 1) * (|x| - 2) ^ 2 = 4 + |x| ^ 3 - 3 * |x| ^ 2 by ring]

/-- On `quarticObj` with `lossCurvatureScale 3 3 quarticObj`, for every `ρ > 0` and `x ≠ 0`, the
CS-SAM distortion peaks at `(1 + ρ / 3) ^ 3 - 1` and stays strictly below `Real.exp ρ - 1`. -/
theorem relGradDistortion_quarticObj_lossScale_lt_exp {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ≠ 0) :
    relGradDistortion quarticObj x
        (csSamPerturb quarticObj (lossCurvatureScale 3 3 quarticObj) ρ x - x) ≤
      (1 + ρ / 3) ^ 3 - 1 ∧
    relGradDistortion quarticObj x
        (csSamPerturb quarticObj (lossCurvatureScale 3 3 quarticObj) ρ x - x) < Real.exp ρ - 1 :=
  relGradDistortion_quarticObj_lt_exp_of_three_sq_le hρ
    (by rw [lossCurvatureScale_quarticObj]; positivity)
    (by rw [lossCurvatureScale_quarticObj]; nlinarith [sq_nonneg (x ^ 2 - 2)]) hx

private lemma tendsto_relGradDistortion_quarticObj_of_ratio {M : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : ∀ x, 0 < M x) {l : Filter ℝ} (hne : ∀ᶠ x in l, x ≠ 0)
    (hu : Tendsto (fun x ↦ ρ * x ^ 2 / M x) l (𝓝 0)) :
    Tendsto (fun x ↦ relGradDistortion quarticObj x (csSamPerturb quarticObj M ρ x - x))
      l (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ 3 - 1) 0 := by fun_prop
  have hcomp : Tendsto (fun x ↦ (1 + ρ * x ^ 2 / M x) ^ 3 - 1) l (𝓝 0) := by
    simpa [Function.comp_def] using hc.tendsto.comp hu
  exact hcomp.congr' (hne.mono fun x hx ↦
    (relGradDistortion_quarticObj_csSamPerturb hρ (hM x) hx).symm)

private lemma tendsto_ratio_gradScale_abs_atTop {ρ : ℝ} (hρ : 0 ≤ ρ) {l : Filter ℝ}
    (hl : Tendsto abs l atTop) :
    Tendsto (fun x : ℝ ↦ ρ * x ^ 2 / gradCurvatureScale 4 1 quarticObj x) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by
    rw [gradCurvatureScale_quarticObj]; positivity) ?_ ((tendsto_const_nhds (x := ρ)).div_atTop hl)
  filter_upwards [hl.eventually_ge_atTop 1] with x hx
  rw [gradCurvatureScale_quarticObj, div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hx)]
  have hx3 : x ^ 2 * |x| = |x| ^ 3 := by rw [← sq_abs]; ring
  nlinarith

private lemma tendsto_ratio_lossScale_abs_atTop {ρ : ℝ} (hρ : 0 ≤ ρ) {l : Filter ℝ}
    (hl : Tendsto abs l atTop) :
    Tendsto (fun x : ℝ ↦ ρ * x ^ 2 / lossCurvatureScale 3 3 quarticObj x) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by
    rw [lossCurvatureScale_quarticObj]; positivity) ?_
    ((tendsto_const_nhds (x := 4 * ρ / 3)).div_atTop hl)
  filter_upwards [hl.eventually_ge_atTop 1] with x hx
  rw [lossCurvatureScale_quarticObj, div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hx)]
  have hx3 : x ^ 2 * |x| = |x| ^ 3 := by rw [← sq_abs]; ring
  have hx4 : |x| ^ 3 ≤ x ^ 4 := by
    rw [← Even.pow_abs (by decide : Even 4), show |x| ^ 4 = |x| ^ 3 * |x| by ring]
    exact le_mul_of_one_le_right (by positivity) hx
  nlinarith

/-- As `x → 0` (`x ≠ 0`), CS-SAM distortion on `quarticObj` with `gradCurvatureScale 4 1`
tends to `0` (`ρ ≥ 0`). -/
theorem tendsto_relGradDistortion_quarticObj_gradScale_zero {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun x ↦ relGradDistortion quarticObj x
      (csSamPerturb quarticObj (gradCurvatureScale 4 1 quarticObj) ρ x - x)) (𝓝[≠] 0) (𝓝 0) := by
  refine tendsto_relGradDistortion_quarticObj_of_ratio hρ
    (gradCurvatureScale_pos (by norm_num) (by norm_num) quarticObj) self_mem_nhdsWithin ?_
  simp only [gradCurvatureScale_quarticObj]
  have hc : ContinuousAt (fun x : ℝ ↦ ρ * x ^ 2 / (4 + |x| ^ 3)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num

/-- As `x → +∞`, CS-SAM distortion on `quarticObj` with `gradCurvatureScale 4 1` tends to `0`. -/
theorem tendsto_relGradDistortion_quarticObj_gradScale_atTop {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun x ↦ relGradDistortion quarticObj x
      (csSamPerturb quarticObj (gradCurvatureScale 4 1 quarticObj) ρ x - x)) atTop (𝓝 0) :=
  tendsto_relGradDistortion_quarticObj_of_ratio hρ
    (gradCurvatureScale_pos (by norm_num) (by norm_num) quarticObj)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')
    (tendsto_ratio_gradScale_abs_atTop hρ tendsto_abs_atTop_atTop)

/-- As `x → -∞`, CS-SAM distortion on `quarticObj` with `gradCurvatureScale 4 1` tends to `0`. -/
theorem tendsto_relGradDistortion_quarticObj_gradScale_atBot {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun x ↦ relGradDistortion quarticObj x
      (csSamPerturb quarticObj (gradCurvatureScale 4 1 quarticObj) ρ x - x)) atBot (𝓝 0) :=
  tendsto_relGradDistortion_quarticObj_of_ratio hρ
    (gradCurvatureScale_pos (by norm_num) (by norm_num) quarticObj)
    ((eventually_lt_atBot (0 : ℝ)).mono fun _ hx ↦ hx.ne)
    (tendsto_ratio_gradScale_abs_atTop hρ tendsto_abs_atBot_atTop)

/-- As `x → 0` (`x ≠ 0`), CS-SAM distortion on `quarticObj` with `lossCurvatureScale 3 3`
tends to `0` (`ρ ≥ 0`). -/
theorem tendsto_relGradDistortion_quarticObj_lossScale_zero {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun x ↦ relGradDistortion quarticObj x
      (csSamPerturb quarticObj (lossCurvatureScale 3 3 quarticObj) ρ x - x)) (𝓝[≠] 0) (𝓝 0) := by
  refine tendsto_relGradDistortion_quarticObj_of_ratio hρ
    (fun x ↦ by rw [lossCurvatureScale_quarticObj]; positivity) self_mem_nhdsWithin ?_
  simp only [lossCurvatureScale_quarticObj]
  have hc : ContinuousAt (fun x : ℝ ↦ ρ * x ^ 2 / (3 + 3 * x ^ 4 / 4)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  convert hc.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num

/-- As `x → +∞`, CS-SAM distortion on `quarticObj` with `lossCurvatureScale 3 3` tends to `0`. -/
theorem tendsto_relGradDistortion_quarticObj_lossScale_atTop {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun x ↦ relGradDistortion quarticObj x
      (csSamPerturb quarticObj (lossCurvatureScale 3 3 quarticObj) ρ x - x)) atTop (𝓝 0) :=
  tendsto_relGradDistortion_quarticObj_of_ratio hρ
    (fun x ↦ by rw [lossCurvatureScale_quarticObj]; positivity)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')
    (tendsto_ratio_lossScale_abs_atTop hρ tendsto_abs_atTop_atTop)

/-- As `x → -∞`, CS-SAM distortion on `quarticObj` with `lossCurvatureScale 3 3` tends to `0`. -/
theorem tendsto_relGradDistortion_quarticObj_lossScale_atBot {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun x ↦ relGradDistortion quarticObj x
      (csSamPerturb quarticObj (lossCurvatureScale 3 3 quarticObj) ρ x - x)) atBot (𝓝 0) :=
  tendsto_relGradDistortion_quarticObj_of_ratio hρ
    (fun x ↦ by rw [lossCurvatureScale_quarticObj]; positivity)
    ((eventually_lt_atBot (0 : ℝ)).mono fun _ hx ↦ hx.ne)
    (tendsto_ratio_lossScale_abs_atTop hρ tendsto_abs_atBot_atTop)

end QuarticVerification

/-! ### Hilbert-space radial quartic-quadratic and joint non-vacuity beyond smoothness -/

section HilbertNonVacuity

/-- The radial quartic-quadratic objective $f(x) = \|x\|^2 / 2 + \|x\|^4 / 4$ on a normed space. -/
noncomputable def hilbertQuarticObj {H : Type*} [Norm H] (x : H) : ℝ := ‖x‖ ^ 2 / 2 + ‖x‖ ^ 4 / 4

/-- Definitional unfolding of `hilbertQuarticObj`. -/
theorem hilbertQuarticObj_def {H : Type*} [Norm H] :
    hilbertQuarticObj (H := H) = fun x ↦ ‖x‖ ^ 2 / 2 + ‖x‖ ^ 4 / 4 := by rfl

@[simp, grind =]
theorem hilbertQuarticObj_apply {H : Type*} [Norm H] (x : H) :
    hilbertQuarticObj x = ‖x‖ ^ 2 / 2 + ‖x‖ ^ 4 / 4 := by rfl

/-- On any nontrivial normed space, `hilbertQuarticObj` is nonconstant. -/
theorem exists_ne_hilbertQuarticObj {E : Type*} [NormedAddCommGroup E] [Nontrivial E] :
    ∃ x y : E, hilbertQuarticObj x ≠ hilbertQuarticObj y := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hpos : 0 < ‖v‖ ^ 2 / 2 + ‖v‖ ^ 4 / 4 := by positivity
  exact ⟨0, v, by rw [hilbertQuarticObj_apply, hilbertQuarticObj_apply, norm_zero]; linarith⟩

/-- Convexity of `hilbertQuarticObj` on `Set.univ` in any normed space over `ℝ`. -/
theorem convexOn_hilbertQuarticObj {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ univ (hilbertQuarticObj (H := E)) := by
  have hconv_1d : ConvexOn ℝ univ (fun t : ℝ ↦ t ^ 2 / 2 + t ^ 4 / 4) :=
    (((Even.convexOn_pow (𝕜 := ℝ) (n := 2) (by decide)).smul (by positivity : (0 : ℝ) ≤ 1 / 2)).add
      ((Even.convexOn_pow (𝕜 := ℝ) (n := 4) (by decide)).smul
        (by positivity : (0 : ℝ) ≤ 1 / 4))).congr fun t _ ↦ by
      simp only [Pi.add_apply, smul_eq_mul]; ring
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := (norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha, abs_of_nonneg hb])
  have hmono : hilbertQuarticObj (a • u + b • v) ≤
      (a * ‖u‖ + b * ‖v‖) ^ 2 / 2 + (a * ‖u‖ + b * ‖v‖) ^ 4 / 4 := by
    rw [hilbertQuarticObj_apply]
    linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, pow_le_pow_left₀ (norm_nonneg _) htri 4]
  have hc := hconv_1d.2 (mem_univ ‖u‖) (mem_univ ‖v‖) ha hb hab
  simp only [smul_eq_mul] at hc
  exact hmono.trans (hc.trans_eq (by simp only [hilbertQuarticObj_apply, smul_eq_mul]))

/-- Global minimality of `0` for `hilbertQuarticObj` on `Set.univ`. -/
theorem isMinOn_hilbertQuarticObj_zero {E : Type*} [SeminormedAddCommGroup E] :
    IsMinOn (hilbertQuarticObj (H := E)) univ 0 := fun x _ ↦ by
  change hilbertQuarticObj (0 : E) ≤ hilbertQuarticObj x
  rw [hilbertQuarticObj_apply, hilbertQuarticObj_apply, norm_zero]
  linarith [show 0 ≤ ‖x‖ ^ 2 / 2 + ‖x‖ ^ 4 / 4 by positivity]

/-- The global infimum of `hilbertQuarticObj` is `0`. -/
theorem infVal_hilbertQuarticObj {E : Type*} [SeminormedAddCommGroup E] :
    infVal (hilbertQuarticObj (H := E)) = 0 := by
  rw [infVal_eq_of_isMinOn isMinOn_hilbertQuarticObj_zero, hilbertQuarticObj_apply, norm_zero]
  norm_num

section GeneralHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma contDiff_hilbertQuarticObj : ContDiff ℝ 2 (hilbertQuarticObj (H := H)) := by
  rw [show hilbertQuarticObj (H := H) = fun x ↦ ‖x‖ ^ 2 / 2 + (‖x‖ ^ 2) ^ 2 / 4 from
    funext fun x ↦ by rw [hilbertQuarticObj_apply]; ring]
  exact (contDiff_norm_sq ℝ).div_const 2 |>.add (((contDiff_norm_sq ℝ).pow 2).div_const 4)

omit [CompleteSpace H] in
private lemma hasFDerivAt_norm_sq_id (x : H) :
    HasFDerivAt (fun y : H ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  simpa [two_smul] using (hasFDerivAt_id x).norm_sq

private lemma hasGradientAt_hilbertQuarticObj (x : H) :
    HasGradientAt hilbertQuarticObj ((1 + ‖x‖ ^ 2) • x) x := by
  have hsq := hasFDerivAt_norm_sq_id x
  have heq : hilbertQuarticObj (H := H) =
      fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 4 : ℝ) * (‖y‖ ^ 2 * ‖y‖ ^ 2) := by
    ext y; rw [hilbertQuarticObj_apply]; ring
  refine hasGradientAt_iff_hasFDerivAt.mpr (heq ▸ ?_)
  refine ((hsq.const_mul (1 / 2 : ℝ)).add ((hsq.mul hsq).const_mul (1 / 4 : ℝ))).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, real_inner_smul_left]; ring

/-- On any real Hilbert space `H`, `gradient hilbertQuarticObj x = (1 + ‖x‖ ^ 2) • x`. -/
theorem gradient_hilbertQuarticObj (x : H) :
    gradient hilbertQuarticObj x = (1 + ‖x‖ ^ 2) • x :=
  (hasGradientAt_hilbertQuarticObj x).gradient

/-- Explicit Fréchet derivative of `gradient hilbertQuarticObj` at `x : H`. -/
theorem fderiv_gradient_hilbertQuarticObj (x : H) :
    fderiv ℝ (gradient hilbertQuarticObj) x =
      (1 + ‖x‖ ^ 2) • ContinuousLinearMap.id ℝ H + ((2 : ℝ) • innerSL ℝ x).smulRight x := by
  rw [funext gradient_hilbertQuarticObj]
  have hsc : HasFDerivAt (fun y : H ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_norm_sq_id x).const_add 1
  exact (hsc.smul (hasFDerivAt_id x)).fderiv

/-- Pointwise Hessian operator-norm upper bound
`‖fderiv ℝ (gradient hilbertQuarticObj) x‖ ≤ 1 + 3 * ‖x‖ ^ 2`. -/
theorem norm_fderiv_gradient_hilbertQuarticObj_le (x : H) :
    ‖fderiv ℝ (gradient hilbertQuarticObj) x‖ ≤ 1 + 3 * ‖x‖ ^ 2 := by
  rw [fderiv_gradient_hilbertQuarticObj]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  calc ‖(1 + ‖x‖ ^ 2) • v + (2 * ⟪x, v⟫_ℝ) • x‖
      ≤ ‖(1 + ‖x‖ ^ 2) • v‖ + ‖(2 * ⟪x, v⟫_ℝ) • x‖ := norm_add_le _ _
    _ = (1 + ‖x‖ ^ 2) * ‖v‖ + 2 * |⟪x, v⟫_ℝ| * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 1 + ‖x‖ ^ 2), abs_mul, abs_of_pos two_pos]
    _ ≤ (1 + ‖x‖ ^ 2) * ‖v‖ + 2 * (‖x‖ * ‖v‖) * ‖x‖ := by gcongr; exact abs_real_inner_le_norm x v
    _ = (1 + 3 * ‖x‖ ^ 2) * ‖v‖ := by ring

/-- Pointwise Hessian operator-norm lower bound
`1 + 3 * ‖x‖ ^ 2 ≤ ‖fderiv ℝ (gradient hilbertQuarticObj) x‖` at every `x ≠ 0`. -/
theorem le_norm_fderiv_gradient_hilbertQuarticObj {x : H} (hx : x ≠ 0) :
    1 + 3 * ‖x‖ ^ 2 ≤ ‖fderiv ℝ (gradient hilbertQuarticObj) x‖ := by
  have happ : fderiv ℝ (gradient hilbertQuarticObj) x x = (1 + 3 * ‖x‖ ^ 2) • x := by
    rw [fderiv_gradient_hilbertQuarticObj]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul]; module
  have hop := (fderiv ℝ (gradient hilbertQuarticObj) x).le_opNorm x
  rw [happ, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hop
  exact le_of_mul_le_mul_right hop (norm_pos_iff.mpr hx)

/-- On any nontrivial real Hilbert space `H`, `hilbertQuarticObj` violates classical
$L$-smoothness for every `L : ℝ`. -/
theorem not_isSmoothObjective_hilbertQuarticObj [Nontrivial H] (L : ℝ) :
    ¬ IsSmoothObjective L (hilbertQuarticObj (H := H)) := by
  intro hL
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := (|L| + 1) / ‖v‖
  have ht_pos : 0 < t := div_pos (by positivity) hv_pos
  have hlo := le_norm_fderiv_gradient_hilbertQuarticObj (smul_ne_zero ht_pos.ne' hv)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, div_mul_cancel₀ _ hv_pos.ne'] at hlo
  nlinarith [hL.norm_fderiv_gradient_le (t • v), le_abs_self L]

/-- `hilbertQuarticObj` satisfies `(L₀, L₁)`-smoothness with `(L₀, L₁) = (5, 1)` on every real
Hilbert space `H`. -/
theorem isL0L1Objective_hilbertQuarticObj : IsL0L1Objective 5 1 (hilbertQuarticObj (H := H)) := by
  rw [isL0L1Objective_iff]
  refine ⟨by norm_num, by norm_num, bddBelow_range_of_isMinOn isMinOn_hilbertQuarticObj_zero,
    contDiff_hilbertQuarticObj, fun x ↦ (norm_fderiv_gradient_hilbertQuarticObj_le x).trans ?_⟩
  rw [gradCurvatureScale_apply, gradient_hilbertQuarticObj, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  linarith [add_nonneg (mul_nonneg (by positivity : 0 ≤ ‖x‖ + 1) (sq_nonneg (‖x‖ - 2)))
    (norm_nonneg x), show (‖x‖ + 1) * (‖x‖ - 2) ^ 2 + ‖x‖ =
      5 + 1 * ((1 + ‖x‖ ^ 2) * ‖x‖) - (1 + 3 * ‖x‖ ^ 2) by ring]

/-- `hilbertQuarticObj` satisfies `(H₀, H₁)`-smoothness with `(H₀, H₁) = (4, 3)` on every real
Hilbert space `H`. -/
theorem isH0H1Objective_hilbertQuarticObj : IsH0H1Objective 4 3 (hilbertQuarticObj (H := H)) := by
  rw [isH0H1Objective_iff]
  refine ⟨by norm_num, by norm_num, bddBelow_range_of_isMinOn isMinOn_hilbertQuarticObj_zero,
    contDiff_hilbertQuarticObj, fun x ↦ (norm_fderiv_gradient_hilbertQuarticObj_le x).trans ?_⟩
  rw [lossCurvatureScale_apply, hilbertQuarticObj_apply, infVal_hilbertQuarticObj]
  nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]

/-- `hilbertQuarticObj` satisfies the `μ`-Polyak–Łojasiewicz condition with `μ = 1` on every real
Hilbert space `H`. -/
theorem isPLObjective_hilbertQuarticObj : IsPLObjective 1 (hilbertQuarticObj (H := H)) := by
  rw [isPLObjective_iff]
  refine ⟨by norm_num, fun x ↦
    ⟨infVal_le (bddBelow_range_of_isMinOn isMinOn_hilbertQuarticObj_zero) x, ?_⟩⟩
  rw [hilbertQuarticObj_apply, infVal_hilbertQuarticObj, gradient_hilbertQuarticObj, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  nlinarith [pow_nonneg (norm_nonneg x) 4, pow_nonneg (norm_nonneg x) 6]

end GeneralHilbert

/-- Intended-domain joint non-vacuity on any nontrivial real Hilbert space `H`: at `ρ = γ = 1 / 8`,
`hilbertQuarticObj` simultaneously satisfies convexity, global minimality at `0`,
`(5, 1)`-gradient smoothness, `(4, 3)`-loss smoothness, nonconstancy, `1`-Polyak–Łojasiewicz
growth, admissibility of both curvature scales, and positivity of `csSamChi` and `csSamC0`, while
violating classical $L$-smoothness for every `L : ℝ`. -/
theorem joint_nonvacuity_beyond_smoothness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    (∀ L : ℝ, ¬ IsSmoothObjective L (hilbertQuarticObj (H := H))) ∧
      ConvexOn ℝ univ (hilbertQuarticObj (H := H)) ∧
      IsMinOn (hilbertQuarticObj (H := H)) univ (0 : H) ∧
      IsL0L1Objective 5 1 (hilbertQuarticObj (H := H)) ∧
      IsH0H1Objective 4 3 (hilbertQuarticObj (H := H)) ∧
      (∃ x y : H, hilbertQuarticObj x ≠ hilbertQuarticObj y) ∧
      IsPLObjective 1 (hilbertQuarticObj (H := H)) ∧
      IsAdmissibleCurvatureScale 1 (hilbertQuarticObj (H := H))
        (gradCurvatureScale 5 1 hilbertQuarticObj) ∧
      IsAdmissibleCurvatureScale (Real.sqrt 3) (hilbertQuarticObj (H := H))
        (lossCurvatureScale 4 3 hilbertQuarticObj) ∧
      0 < csSamChi (1 / 8) (1 / 8) ∧ 0 < csSamC0 (1 / 8) (1 / 8) :=
  ⟨not_isSmoothObjective_hilbertQuarticObj, convexOn_hilbertQuarticObj,
    isMinOn_hilbertQuarticObj_zero, isL0L1Objective_hilbertQuarticObj,
    isH0H1Objective_hilbertQuarticObj, exists_ne_hilbertQuarticObj, isPLObjective_hilbertQuarticObj,
    prop_admissible_gradScale isL0L1Objective_hilbertQuarticObj,
    isAdmissibleCurvatureScale_lossCurvatureScale_of_nonconstant isH0H1Objective_hilbertQuarticObj
      exists_ne_hilbertQuarticObj, csSamChi_one_eighth_pos, csSamC0_one_eighth_pos⟩

/-- Concrete two-dimensional Euclidean specialization of `joint_nonvacuity_beyond_smoothness`. -/
theorem joint_nonvacuity_euclideanFin2 :
    (∀ L : ℝ, ¬ IsSmoothObjective L (hilbertQuarticObj (H := EuclideanSpace ℝ (Fin 2)))) ∧
      ConvexOn ℝ univ (hilbertQuarticObj (H := EuclideanSpace ℝ (Fin 2))) ∧
      IsMinOn (hilbertQuarticObj (H := EuclideanSpace ℝ (Fin 2))) univ 0 ∧
      IsL0L1Objective 5 1 (hilbertQuarticObj (H := EuclideanSpace ℝ (Fin 2))) ∧
      IsH0H1Objective 4 3 (hilbertQuarticObj (H := EuclideanSpace ℝ (Fin 2))) ∧
      (∃ x y : EuclideanSpace ℝ (Fin 2), hilbertQuarticObj x ≠ hilbertQuarticObj y) ∧
      IsPLObjective 1 (hilbertQuarticObj (H := EuclideanSpace ℝ (Fin 2))) ∧
      IsAdmissibleCurvatureScale 1 (hilbertQuarticObj (H := EuclideanSpace ℝ (Fin 2)))
        (gradCurvatureScale 5 1 hilbertQuarticObj) ∧
      IsAdmissibleCurvatureScale (Real.sqrt 3) (hilbertQuarticObj (H := EuclideanSpace ℝ (Fin 2)))
        (lossCurvatureScale 4 3 hilbertQuarticObj) ∧
      0 < csSamChi (1 / 8) (1 / 8) ∧ 0 < csSamC0 (1 / 8) (1 / 8) :=
  joint_nonvacuity_beyond_smoothness (EuclideanSpace ℝ (Fin 2))

/-- Concrete end-to-end instantiation of uniform distortion control and both gradient-scale and
loss-scale CS-SAM convergence rates (convex and PL) on `hilbertQuarticObj` at `ρ = γ = 1 / 8` over
any nontrivial real Hilbert space `H` for every `x₀ : H` and `T ≥ 1`. -/
theorem hilbertQuarticObj_csSam_rates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] (x₀ : H) {T : ℕ} (hT : 1 ≤ T) :
    (∀ t : ℕ,
      gradient hilbertQuarticObj
          (csSamIter hilbertQuarticObj (gradCurvatureScale 5 1 hilbertQuarticObj)
            (1 / 8) (1 / 8) x₀ t) ≠ 0 →
        relGradDistortion hilbertQuarticObj
          (csSamIter hilbertQuarticObj (gradCurvatureScale 5 1 hilbertQuarticObj)
            (1 / 8) (1 / 8) x₀ t)
          (csSamPerturb hilbertQuarticObj (gradCurvatureScale 5 1 hilbertQuarticObj) (1 / 8)
            (csSamIter hilbertQuarticObj (gradCurvatureScale 5 1 hilbertQuarticObj)
              (1 / 8) (1 / 8) x₀ t) -
            csSamIter hilbertQuarticObj (gradCurvatureScale 5 1 hilbertQuarticObj)
              (1 / 8) (1 / 8) x₀ t) ≤ Real.exp (1 / 8) - 1) ∧
    hilbertQuarticObj
        (csSamIter hilbertQuarticObj (gradCurvatureScale 5 1 hilbertQuarticObj)
          (1 / 8) (1 / 8) x₀ T) ≤
      Real.exp (1 / 8) * (5 * ‖x₀‖ ^ 2 + 1 * ‖x₀‖ * hilbertQuarticObj x₀) /
        ((1 / 8) * csSamChi (1 / 8) (1 / 8) * (T : ℝ)) ∧
    hilbertQuarticObj
        (csSamIter hilbertQuarticObj (gradCurvatureScale 5 1 hilbertQuarticObj)
          (1 / 8) (1 / 8) x₀ T) ≤
      (1 - 2 * 1 * (1 / 8) * Real.exp (-(1 / 8)) * csSamChi (1 / 8) (1 / 8) /
        (5 + 1 * Real.sqrt (2 * 1 * hilbertQuarticObj x₀))) ^ T * hilbertQuarticObj x₀ ∧
    hilbertQuarticObj
        (csSamIter hilbertQuarticObj (lossCurvatureScale 4 3 hilbertQuarticObj)
          (1 / 8) (1 / 8) x₀ T) ≤
      Real.exp (1 / 8) * (4 + 3 * hilbertQuarticObj x₀) * ‖x₀‖ ^ 2 /
        ((1 / 8) * csSamChi (1 / 8) (1 / 8) * (T : ℝ)) ∧
    hilbertQuarticObj
        (csSamIter hilbertQuarticObj (lossCurvatureScale 4 3 hilbertQuarticObj)
          (1 / 8) (1 / 8) x₀ T) ≤
      (1 - 2 * 1 * (1 / 8) * Real.exp (-(1 / 8)) * csSamChi (1 / 8) (1 / 8) /
        (4 + 3 * hilbertQuarticObj x₀)) ^ T * hilbertQuarticObj x₀ := by
  have hL := isL0L1Objective_hilbertQuarticObj (H := H)
  have hH := isH0H1Objective_hilbertQuarticObj (H := H)
  have hnc := exists_ne_hilbertQuarticObj (E := H)
  have hcvx := convexOn_hilbertQuarticObj (E := H)
  have hmin := isMinOn_hilbertQuarticObj_zero (E := H)
  have hPL := isPLObjective_hilbertQuarticObj (H := H)
  have hLcvx := thm_L_rates_convex hL hcvx hmin (by norm_num) (by norm_num)
    csSamChi_one_eighth_pos csSamC0_one_eighth_nonneg x₀ hT
  have hLpl := thm_L_rates_pl hL hPL (by norm_num) (by norm_num)
    csSamChi_one_eighth_pos x₀ T
  have hHcvx := thm_H_rates_convex hH hnc hcvx hmin (by norm_num) (by norm_num)
    csSamChi_one_eighth_pos csSamC0_one_eighth_nonneg x₀ hT
  have hHpl := thm_H_rates_pl hH hnc hPL (by norm_num) (by norm_num)
    csSamChi_one_eighth_pos x₀ T
  simp only [infVal_hilbertQuarticObj, sub_zero] at hLcvx hLpl hHcvx hHpl
  exact ⟨fun t hg ↦ (thm_relative_control (prop_admissible_gradScale hL) (by norm_num) (1 / 8) x₀ t
    hg).2.2, hLcvx, hLpl, hHcvx, hHpl⟩

end HilbertNonVacuity
end Papers.arxiv_2610_29192
