module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO-Assisted SWIPT Using Stacked Intelligent
   Metasurfaces", arXiv:2602.20983 (v1), https://arxiv.org/abs/2602.20983. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_20983.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# JAPPA Successive Convex Approximation Reformulations

Successive convex approximation (SCA) reformulations, `/ 0`-guarded AM-GM linear upper bounds,
inner-approximation soundness for arbitrary pilot-sharing sets, and source-discrepancy
counterexamples for Section V-B of SIM-assisted CF-mMIMO SWIPT (JAPPA), under standard Lean
axioms. Subproblem convexity, Algorithm 2 convergence, complexity counts, and intended-domain joint
feasibility are developed downstream in `Papers.«arxiv-2602.20983».JappaAlgorithm`.

## Main declarations

* `tildeGamma`, `nlehInverse`, `nlehInverseUpper`, `nlehLogistic_nlehInverse`,
  `he_ge_iff_rf_ge_nlehInverse`, `nlehInverse_le_nlehInverseUpper`, `convexOn_nlehInverseUpper`.
* `mem_zero_one_iff_Icc_and_sub_sq_nonpos`, `tangent_quad_le_sq`, `jappaPenalizedObj`,
  `jappaSurrogateObj`, `power_budget_of_relaxed_power_constraints`,
  `power_budget_of_jappa_power_constraints`.
* `heAuxLinearZ`, `heBaseESum`, `heConstraintEq41`, `heConstraintEq43`, `heConstraintConvexEq44`,
  `heConstraintConvexEq44_imp_heConstraintEq41`, `heConstraintConvexEq44_imp_he_ge`.
* `sinrThreshold`, `qTerm`, `etaISum`, `etaESum`, `omegaDiff`, `closedFormSINR_nonneg`,
  `sinrConstraintConvexEq47`, `amgmSqrtLinearUpper`, `qTermLinearUpper`,
  `sinrConstraintConvexRepaired`, `sinrConstraintConvexGeneral`,
  `sinrConstraintConvexEq47_imp_closedFormSINR_ge`,
  `sinrConstraintConvexRepaired_imp_closedFormSINR_ge`,
  `sinrConstraintConvexGeneral_imp_closedFormSINR_ge`.

## Source correspondence (`arXiv:2602.20983v1`)

* Section V-B (`\label{subsec:ppa}`), `\label{eq:am:continuous}`,
  `\label{eq:ProblemFormulationP2}`, `\label{eq:CvxUBINV}`, `\label{eq:44}`, `\label{eq:46}`,
  `\label{ct:auxilaryvariable2a_convex}`, `\label{eq:ctSINR1}`, `\label{eq:ctSINR3}`.
* `_accepted__main.tex` L1842 omits $\ln$ in $\Xi(\tilde{\Gamma}_{k_e})$ (cf. L1915,
  `counterexample_nlehInverse_missing_log`); L1854 writes $a_m - a_m^2 \geq 0$ on $[0,1]$ instead
  of $\leq 0$ (`counterexample_binary_relaxation_sign`); L2095–2114 omit $\eta_m^{\mathtt{E}}$,
  retain the duplicate $\sum_{k'_i} a_m \eta^{\mathtt{I}}_{m k'_i} \bar{e}_{m k_i}$ term, and
  insert a spurious inner $\sum_{k_e}$ factor multiplying $a_m \omega_m \bar{e}_{m k_i}$ by
  $K_{\mathtt{E}}$ (`counterexample_eq45b_missing_etaE`); L2189 omits the square on $q_{k'_i}$
  (`counterexample_eq47_missing_sq`), which vanishes only under orthogonal IR pilots and is
  repaired for arbitrary pilot sharing in `sinrConstraintConvexRepaired` and
  `sinrConstraintConvexGeneral`.
-/

public section

namespace Papers.arxiv_2602_20983

/-! ### 1. Logistic Inverse and Convex SCA Upper Bound -/

/-- Calibrated logistic target $\tilde{\gamma} = (1 - \Omega)\gamma + \phi \Omega$. -/
noncomputable def tildeGamma (phi xi chi gamma : ℝ) : ℝ :=
  (1 - nlehOmega xi chi) * gamma + phi * nlehOmega xi chi

theorem tildeGamma_def (phi xi chi : ℝ) :
    tildeGamma phi xi chi = fun g ↦ (1 - nlehOmega xi chi) * g + phi * nlehOmega xi chi := by
  rfl

@[simp]
theorem tildeGamma_apply (phi xi chi gamma : ℝ) :
    tildeGamma phi xi chi gamma = (1 - nlehOmega xi chi) * gamma + phi * nlehOmega xi chi := by
  rfl

/-- Exact inverse $\Xi(y) = \chi - \frac{1}{\xi} \ln\frac{\phi - y}{y}$ on $(0, \phi)$. -/
noncomputable def nlehInverse (phi xi chi y : ℝ) : ℝ :=
  chi - (1 / xi) * Real.log ((phi - y) / y)

theorem nlehInverse_def (phi xi chi : ℝ) :
    nlehInverse phi xi chi = fun y ↦ chi - (1 / xi) * Real.log ((phi - y) / y) := by rfl

@[simp]
theorem nlehInverse_apply (phi xi chi y : ℝ) :
    nlehInverse phi xi chi y = chi - (1 / xi) * Real.log ((phi - y) / y) := by rfl

/-- Convex tangent upper bound $\tilde{\Xi}(y; y_0)$ of the logistic inverse around $y_0$. -/
noncomputable def nlehInverseUpper (phi xi chi y0 y : ℝ) : ℝ :=
  chi - (1 / xi) * (Real.log ((phi - y) / y0) - (y - y0) / y0)

theorem nlehInverseUpper_def (phi xi chi y0 : ℝ) :
    nlehInverseUpper phi xi chi y0 =
      fun y ↦ chi - (1 / xi) * (Real.log ((phi - y) / y0) - (y - y0) / y0) := by rfl

@[simp]
theorem nlehInverseUpper_apply (phi xi chi y0 y : ℝ) :
    nlehInverseUpper phi xi chi y0 y =
      chi - (1 / xi) * (Real.log ((phi - y) / y0) - (y - y0) / y0) := by rfl

/-- Zero-input logistic offset $\Omega = (1 + e^{\xi\chi})^{-1}$ lies strictly inside $(0, 1)$. -/
theorem nlehOmega_mem_Ioo (xi chi : ℝ) : nlehOmega xi chi ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [nlehOmega_apply]
  have := Real.exp_pos (xi * chi)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Calibrated target $\tilde{\gamma} \in (0, \phi)$ for $\gamma \in [0, \phi)$. -/
theorem tildeGamma_mem_Ioo {phi : ℝ} (xi chi : ℝ) {gamma : ℝ}
    (h0 : 0 ≤ gamma) (hphi : gamma < phi) : tildeGamma phi xi chi gamma ∈ Set.Ioo 0 phi := by
  rw [tildeGamma_apply]
  obtain ⟨hOm0, hOm1⟩ := nlehOmega_mem_Ioo xi chi
  have h1m : 0 < 1 - nlehOmega xi chi := sub_pos.mpr hOm1
  exact ⟨by linarith [mul_nonneg h1m.le h0, mul_pos (lt_of_le_of_lt h0 hphi) hOm0],
    by linarith [mul_lt_mul_of_pos_left hphi h1m]⟩

/-- Counterexample: $\chi - \frac{1}{\xi}\frac{\phi-y}{y}$ without $\ln$ fails to invert
`nlehLogistic` at positive parameters $\phi = 2, \xi = 1, \chi = 1, y = 1 \in (0, 2)$. -/
theorem counterexample_nlehInverse_missing_log :
    (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 ∧
      nlehLogistic 2 1 1 (1 - (1 / (1 : ℝ)) * ((2 - (1 : ℝ)) / 1)) ≠ 1 := by
  refine ⟨by norm_num, fun hEq ↦ ?_⟩
  rw [nlehLogistic_apply,
    show -(1 : ℝ) * (1 - 1 / (1 : ℝ) * ((2 - 1) / 1) - 1) = 1 by ring] at hEq
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  rw [div_eq_iff (by linarith : (1 : ℝ) + Real.exp 1 ≠ 0)] at hEq
  linarith

/-- `nlehInverse` is a right inverse of `nlehLogistic` on $(0, \phi)$ whenever $\xi \neq 0$. -/
theorem nlehLogistic_nlehInverse {phi xi : ℝ} (chi : ℝ) {y : ℝ}
    (hxi : xi ≠ 0) (hy : y ∈ Set.Ioo 0 phi) :
    nlehLogistic phi xi chi (nlehInverse phi xi chi y) = y := by
  rw [nlehLogistic_apply, nlehInverse_apply,
    show -xi * (chi - 1 / xi * Real.log ((phi - y) / y) - chi) =
      Real.log ((phi - y) / y) by field_simp [hxi]; ring,
    Real.exp_log (div_pos (sub_pos.mpr hy.2) hy.1)]
  field_simp [hy.1.ne', (lt_trans hy.1 hy.2).ne']
  ring

/-- Order equivalence of `nlehLogistic` for positive saturation `phi` and slope `xi`. -/
theorem nlehLogistic_le_nlehLogistic_iff {phi xi : ℝ} (chi : ℝ) {x y : ℝ}
    (hphi : 0 < phi) (hxi : 0 < xi) :
    nlehLogistic phi xi chi x ≤ nlehLogistic phi xi chi y ↔ x ≤ y := by
  rw [nlehLogistic_apply, nlehLogistic_apply,
    div_le_div_iff_of_pos_left hphi (by positivity) (by positivity)]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    have := Real.exp_le_exp.mpr (by nlinarith : -xi * (y - chi) ≤ -xi * (x - chi))
    linarith⟩
  have := Real.exp_le_exp.mp
    (by linarith : Real.exp (-xi * (y - chi)) ≤ Real.exp (-xi * (x - chi)))
  nlinarith

/-- Monotonicity equivalence between harvested DC energy and input RF energy via `nlehInverse`. -/
theorem he_ge_iff_rf_ge_nlehInverse {phi xi : ℝ} (chi : ℝ) {eps q : ℝ}
    (hxi : 0 < xi) (heps0 : 0 ≤ eps) (heps : eps < phi) :
    eps ≤ nlehHarvestedEnergy phi xi chi q ↔
      nlehInverse phi xi chi (tildeGamma phi xi chi eps) ≤ q := by
  have h1m : 0 < 1 - nlehOmega xi chi := sub_pos.mpr (nlehOmega_mem_Ioo xi chi).2
  rw [nlehHarvestedEnergy_apply, le_div_iff₀ h1m]
  have hlin :
      eps * (1 - nlehOmega xi chi) ≤ nlehLogistic phi xi chi q - phi * nlehOmega xi chi ↔
        tildeGamma phi xi chi eps ≤ nlehLogistic phi xi chi q := by
    rw [tildeGamma_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hiff := nlehLogistic_le_nlehLogistic_iff chi (lt_of_le_of_lt heps0 heps) hxi
    (x := nlehInverse phi xi chi (tildeGamma phi xi chi eps)) (y := q)
  rw [nlehLogistic_nlehInverse chi hxi.ne' (tildeGamma_mem_Ioo xi chi heps0 heps)] at hiff
  exact hlin.trans hiff

/-- Tightness of the convex upper bound `nlehInverseUpper` at the expansion point $y_0$. -/
theorem nlehInverseUpper_self (phi xi chi y0 : ℝ) :
    nlehInverseUpper phi xi chi y0 y0 = nlehInverse phi xi chi y0 := by
  simp [nlehInverseUpper_apply, nlehInverse_apply]

/-- Global upper-bound property $\Xi(y) \leq \tilde{\Xi}(y; y_0)$ on $(0, \phi)$. -/
theorem nlehInverse_le_nlehInverseUpper {phi xi : ℝ} (chi : ℝ) {y0 y : ℝ}
    (hxi : 0 < xi) (hy0 : y0 ∈ Set.Ioo 0 phi) (hy : y ∈ Set.Ioo 0 phi) :
    nlehInverse phi xi chi y ≤ nlehInverseUpper phi xi chi y0 y := by
  rw [nlehInverse_apply, nlehInverseUpper_apply]
  have hsub := sub_pos.mpr hy.2
  linarith [Real.log_div hsub.ne' hy.1.ne', Real.log_div hsub.ne' hy0.1.ne',
    Real.log_div hy.1.ne' hy0.1.ne', Real.log_le_sub_one_of_pos (div_pos hy.1 hy0.1),
    show (y - y0) / y0 = y / y0 - 1 by field_simp [hy0.1.ne'], mul_le_mul_of_nonneg_left (by
      linarith [Real.log_div hy.1.ne' hy0.1.ne', Real.log_le_sub_one_of_pos (div_pos hy.1 hy0.1),
        show (y - y0) / y0 = y / y0 - 1 by field_simp [hy0.1.ne'],
        Real.log_div hsub.ne' hy.1.ne', Real.log_div hsub.ne' hy0.1.ne'] :
      Real.log ((phi - y) / y0) - (y - y0) / y0 ≤ Real.log ((phi - y) / y))
      (by positivity : 0 ≤ 1 / xi)]

/-- Convexity of `nlehInverseUpper` in $y$ across $(0, \phi)$ for $\xi > 0$ and $y_0 > 0$. -/
theorem convexOn_nlehInverseUpper (phi : ℝ) {xi : ℝ} (chi : ℝ) {y0 : ℝ}
    (hxi : 0 < xi) (hy0 : 0 < y0) :
    ConvexOn ℝ (Set.Ioo 0 phi) (fun y ↦ nlehInverseUpper phi xi chi y0 y) := by
  refine ⟨convex_Ioo 0 phi, fun x hx z hz a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, nlehInverseUpper_apply]
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (div_pos (sub_pos.mpr hx.2) hy0) (div_pos (sub_pos.mpr hz.2) hy0) ha hb hab
  simp only [smul_eq_mul] at hconc
  rw [show a * ((phi - x) / y0) + b * ((phi - z) / y0) = (phi - (a * x + b * z)) / y0 by
    field_simp [hy0.ne']; linear_combination phi * hab] at hconc
  have hlin : (a * x + b * z - y0) / y0 = a * ((x - y0) / y0) + b * ((z - y0) / y0) := by
    rw [show a * x + b * z - y0 = a * (x - y0) + b * (z - y0) by linear_combination y0 * hab]
    ring
  linarith [show a * chi + b * chi = chi by linear_combination chi * hab,
    mul_le_mul_of_nonneg_left (by linarith :
      a * (Real.log ((phi - x) / y0) - (x - y0) / y0) +
        b * (Real.log ((phi - z) / y0) - (z - y0) / y0) ≤
        Real.log ((phi - (a * x + b * z)) / y0) - (a * x + b * z - y0) / y0)
      (by positivity : 0 ≤ 1 / xi)]

/-! ### 2. Binary Mode Relaxation, Penalized Surrogate Objective, and Power Constraints -/

/-- Counterexample: $a \in [0, 1]$ and $a - a^2 \geq 0$ hold at $a = 1/2 \notin \{0, 1\}$. -/
theorem counterexample_binary_relaxation_sign :
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 ∧
      (1 / 2 : ℝ) ≠ 0 ∧ (1 / 2 : ℝ) ≠ 1 := by norm_num

/-- Exact continuous characterization $a \in \{0, 1\} \iff a \in [0, 1] \wedge a - a^2 \leq 0$. -/
theorem mem_zero_one_iff_Icc_and_sub_sq_nonpos (a : ℝ) :
    (a = 0 ∨ a = 1) ↔ a ∈ Set.Icc (0 : ℝ) 1 ∧ a - a ^ 2 ≤ 0 := by
  refine ⟨by rintro (rfl | rfl) <;> norm_num, fun ⟨⟨ha0, ha1⟩, hsq⟩ ↦ ?_⟩
  exact (mul_eq_zero.mp (by linarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)] :
    a * (1 - a) = 0)).imp id fun h1 ↦ by linarith

/-- First-order tangent lower bound $x_0 (2x - x_0) \leq x^2$ on $\mathbb{R}$. -/
theorem tangent_quad_le_sq (x x0 : ℝ) : x0 * (2 * x - x0) ≤ x ^ 2 := by
  linarith [sq_nonneg (x - x0)]

/-- Tightness characterization $x_0 (2x - x_0) = x^2 \iff x = x_0$. -/
theorem tangent_quad_eq_sq_iff (x x0 : ℝ) : x0 * (2 * x - x0) = x ^ 2 ↔ x = x0 :=
  ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h ↦ by subst h; ring⟩

/-- Relaxed binary-penalized objective $\sum_{k_e} \epsilon_{k_e} - \lambda^{\mathrm{pen}}
\sum_m (a_m - a_m^2)$. -/
def jappaPenalizedObj {M K_E : ℕ} (lamPen : ℝ) (a : Fin M → ℝ) (eps : Fin K_E → ℝ) : ℝ :=
  (∑ ke : Fin K_E, eps ke) - lamPen * ∑ m : Fin M, (a m - a m ^ 2)

theorem jappaPenalizedObj_def {M K_E : ℕ} (lamPen : ℝ) :
    jappaPenalizedObj (M := M) (K_E := K_E) lamPen =
      fun a eps ↦ (∑ ke : Fin K_E, eps ke) - lamPen * ∑ m : Fin M, (a m - a m ^ 2) := by rfl

@[simp]
theorem jappaPenalizedObj_apply {M K_E : ℕ} (lamPen : ℝ) (a : Fin M → ℝ) (eps : Fin K_E → ℝ) :
    jappaPenalizedObj lamPen a eps =
      (∑ ke : Fin K_E, eps ke) - lamPen * ∑ m : Fin M, (a m - a m ^ 2) := by rfl

/-- Linearized SCA surrogate objective around $a_0$. -/
def jappaSurrogateObj {M K_E : ℕ} (lamPen : ℝ) (a0 a : Fin M → ℝ) (eps : Fin K_E → ℝ) : ℝ :=
  (∑ ke : Fin K_E, eps ke) - lamPen * ∑ m : Fin M, (a m - a0 m * (2 * a m - a0 m))

theorem jappaSurrogateObj_def {M K_E : ℕ} (lamPen : ℝ) (a0 : Fin M → ℝ) :
    jappaSurrogateObj (M := M) (K_E := K_E) lamPen a0 =
      fun a eps ↦ (∑ ke : Fin K_E, eps ke) -
        lamPen * ∑ m : Fin M, (a m - a0 m * (2 * a m - a0 m)) := by rfl

@[simp]
theorem jappaSurrogateObj_apply {M K_E : ℕ} (lamPen : ℝ)
    (a0 a : Fin M → ℝ) (eps : Fin K_E → ℝ) :
    jappaSurrogateObj lamPen a0 a eps =
      (∑ ke : Fin K_E, eps ke) - lamPen * ∑ m : Fin M, (a m - a0 m * (2 * a m - a0 m)) := by
  rfl

/-- For $\lambda^{\mathrm{pen}} \geq 0$, `jappaSurrogateObj` globally lower-bounds
`jappaPenalizedObj`. -/
theorem jappaSurrogateObj_le_jappaPenalizedObj {M K_E : ℕ} {lamPen : ℝ}
    (a0 a : Fin M → ℝ) (eps : Fin K_E → ℝ) (hlam : 0 ≤ lamPen) :
    jappaSurrogateObj lamPen a0 a eps ≤ jappaPenalizedObj lamPen a eps := by
  rw [jappaSurrogateObj_apply, jappaPenalizedObj_apply]
  have hsum : (∑ m : Fin M, (a m - a m ^ 2)) ≤ ∑ m : Fin M, (a m - a0 m * (2 * a m - a0 m)) :=
    Finset.sum_le_sum fun m _ ↦ by linarith [tangent_quad_le_sq (a m) (a0 m)]
  linarith [mul_le_mul_of_nonneg_left hsum hlam]

/-- Tightness of `jappaSurrogateObj` at $a = a_0$. -/
theorem jappaSurrogateObj_self {M K_E : ℕ} (lamPen : ℝ) (a0 : Fin M → ℝ) (eps : Fin K_E → ℝ) :
    jappaSurrogateObj lamPen a0 a0 eps = jappaPenalizedObj lamPen a0 eps := by
  rw [jappaSurrogateObj_apply, jappaPenalizedObj_apply]
  congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Relaxed per-mode power bounds on $a_m \in [0, 1]$ imply the joint AP transmit power budget. -/
theorem power_budget_of_relaxed_power_constraints {M K_I K_E : ℕ}
    {a : Fin M → ℝ} {etaI : Fin M → Fin K_I → ℝ} {etaE : Fin M → Fin K_E → ℝ} {m : Fin M}
    (ha : a m ∈ Set.Icc (0 : ℝ) 1) (hI : (∑ ki : Fin K_I, etaI m ki) ≤ a m ^ 2)
    (hE : (∑ ke : Fin K_E, etaE m ke) ≤ 1 - a m ^ 2) :
    a m * (∑ ki : Fin K_I, etaI m ki) + (1 - a m) * (∑ ke : Fin K_E, etaE m ke) ≤ 1 := by
  linarith [mul_le_mul_of_nonneg_left hI ha.1,
    mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr ha.2),
    mul_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr ha.2)) (by linarith [ha.1] : 0 ≤ 1 + 2 * a m)]

/-- Linearized SCA power constraints on $a_m \in [0, 1]$ imply the joint AP transmit power
budget. -/
theorem power_budget_of_jappa_power_constraints {M K_I K_E : ℕ}
    {a0 a : Fin M → ℝ} {etaI : Fin M → Fin K_I → ℝ} {etaE : Fin M → Fin K_E → ℝ} {m : Fin M}
    (ha : a m ∈ Set.Icc (0 : ℝ) 1) (hI : (∑ ki : Fin K_I, etaI m ki) ≤ a0 m * (2 * a m - a0 m))
    (hE : (∑ ke : Fin K_E, etaE m ke) ≤ 1 - a m ^ 2) :
    a m * (∑ ki : Fin K_I, etaI m ki) + (1 - a m) * (∑ ke : Fin K_E, etaE m ke) ≤ 1 :=
  power_budget_of_relaxed_power_constraints ha (hI.trans (tangent_quad_le_sq (a m) (a0 m))) hE

/-! ### 3. Harvested-Energy Bilinear-to-Convex Reformulation -/

/-- Auxiliary linear functional $\mathcal{Z}_{m, k_e}$ for mode-switching RF power difference. -/
noncomputable def heAuxLinearZ {M K_I K_E : ℕ} (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (hBar : Fin M → Fin K_E → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (m : Fin M) (ke : Fin K_E) : ℝ :=
  (∑ ki : Fin K_I, etaI m ki * (1 / (N : ℝ)) * hBar m ke) - etaE m ke * dBar m ke -
    (∑ ke' ∈ (PsetE ke).erase ke, etaE m ke' * eBar m ke ke') -
    (∑ ke' ∈ Finset.univ \ PsetE ke, etaE m ke' * fBar m ke ke')

theorem heAuxLinearZ_def {M K_I K_E : ℕ} (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (hBar : Fin M → Fin K_E → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) :
    heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE = fun m ke ↦
      (∑ ki : Fin K_I, etaI m ki * (1 / (N : ℝ)) * hBar m ke) - etaE m ke * dBar m ke -
        (∑ ke' ∈ (PsetE ke).erase ke, etaE m ke' * eBar m ke ke') -
        (∑ ke' ∈ Finset.univ \ PsetE ke, etaE m ke' * fBar m ke ke') := by rfl

@[simp]
theorem heAuxLinearZ_apply {M K_I K_E : ℕ} (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (hBar : Fin M → Fin K_E → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (m : Fin M) (ke : Fin K_E) :
    heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke =
      (∑ ki : Fin K_I, etaI m ki * (1 / (N : ℝ)) * hBar m ke) - etaE m ke * dBar m ke -
        (∑ ke' ∈ (PsetE ke).erase ke, etaE m ke' * eBar m ke ke') -
        (∑ ke' ∈ Finset.univ \ PsetE ke, etaE m ke' * fBar m ke ke') := by rfl

/-- Baseline pure-energy-mode RF gain sum at energy receiver `ke` across all access points. -/
def heBaseESum {M K_E : ℕ} (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (ke : Fin K_E) : ℝ :=
  ∑ m : Fin M, (etaE m ke * dBar m ke +
    (∑ ke' ∈ (PsetE ke).erase ke, etaE m ke' * eBar m ke ke') +
    (∑ ke' ∈ Finset.univ \ PsetE ke, etaE m ke' * fBar m ke ke'))

theorem heBaseESum_def {M K_E : ℕ} (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) :
    heBaseESum PsetE dBar eBar fBar = fun etaE ke ↦ ∑ m : Fin M, (etaE m ke * dBar m ke +
      (∑ ke' ∈ (PsetE ke).erase ke, etaE m ke' * eBar m ke ke') +
      (∑ ke' ∈ Finset.univ \ PsetE ke, etaE m ke' * fBar m ke ke')) := by rfl

@[simp]
theorem heBaseESum_apply {M K_E : ℕ} (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (ke : Fin K_E) :
    heBaseESum PsetE dBar eBar fBar etaE ke = ∑ m : Fin M, (etaE m ke * dBar m ke +
      (∑ ke' ∈ (PsetE ke).erase ke, etaE m ke' * eBar m ke ke') +
      (∑ ke' ∈ Finset.univ \ PsetE ke, etaE m ke' * fBar m ke ke')) := by rfl

/-- Bilinear harvested-energy constraint bounding decomposed RF energy below by
`nlehInverseUpper`. -/
def heConstraintEq41 {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ) (ke : Fin K_E) : Prop :=
  nlehInverseUpper phi xi chi (tildeGamma phi xi chi (eps0 ke)) (tildeGamma phi xi chi (eps ke)) ≤
    (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
      (tauC - tau) * sigmaSq * rhoD *
        (∑ m : Fin M, a m * heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) +
      (tauC - tau) * sigmaSq

theorem heConstraintEq41_def {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) :
    heConstraintEq41 (K_I := K_I) tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar eps0 =
      fun a etaI etaE eps ke ↦
        nlehInverseUpper phi xi chi (tildeGamma phi xi chi (eps0 ke))
            (tildeGamma phi xi chi (eps ke)) ≤
          (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
            (tauC - tau) * sigmaSq * rhoD *
              (∑ m : Fin M, a m * heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) +
            (tauC - tau) * sigmaSq := by rfl

@[simp]
theorem heConstraintEq41_iff {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ) (ke : Fin K_E) :
    heConstraintEq41 tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar eps0 a etaI etaE eps ke ↔
      nlehInverseUpper phi xi chi (tildeGamma phi xi chi (eps0 ke))
          (tildeGamma phi xi chi (eps ke)) ≤
        (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
          (tauC - tau) * sigmaSq * rhoD *
            (∑ m : Fin M, a m * heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) +
          (tauC - tau) * sigmaSq := by rfl

/-- Exact algebraic identity between the RF energy side of `heConstraintEq41` and
`averageRfEnergy` for nonzero downlink power `rhoD`. -/
theorem heEq41_lhs_eq_averageRfEnergy {M K_I K_E : ℕ} {tau tauC sigmaSq rhoD : ℝ} (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (ke : Fin K_E)
    (hRhoD : rhoD ≠ 0) :
    (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
        (tauC - tau) * sigmaSq * rhoD *
          (∑ m : Fin M, a m * heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) +
        (tauC - tau) * sigmaSq =
      averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE ke := by
  rw [heBaseESum_apply, averageRfEnergy_apply]
  have hsum :
      (∑ m : Fin M, (etaE m ke * dBar m ke +
          (∑ ke' ∈ (PsetE ke).erase ke, etaE m ke' * eBar m ke ke') +
          (∑ ke' ∈ Finset.univ \ PsetE ke, etaE m ke' * fBar m ke ke'))) +
        (∑ m : Fin M, a m * heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) =
      (∑ m : Fin M, (1 - a m) * etaE m ke * dBar m ke) +
        (∑ m : Fin M, ∑ ke' ∈ (PsetE ke).erase ke, (1 - a m) * etaE m ke' * eBar m ke ke') +
        (∑ m : Fin M, ∑ ke' ∈ Finset.univ \ PsetE ke, (1 - a m) * etaE m ke' * fBar m ke ke') +
        (∑ m : Fin M, ∑ ki : Fin K_I, a m * etaI m ki * (1 / (N : ℝ)) * hBar m ke) := by
    simp only [heAuxLinearZ_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Finset.mul_sum, sub_mul, one_mul, mul_sub, Finset.sum_sub_distrib,
      mul_assoc, mul_left_comm (a m)]
    ring
  have hnoise : (tauC - tau) * sigmaSq * rhoD * (1 / rhoD) = (tauC - tau) * sigmaSq := by
    field_simp [hRhoD]
  linear_combination (tauC - tau) * sigmaSq * rhoD * hsum - hnoise

/-- Difference-of-squares reformulation of `heConstraintEq41`. -/
def heConstraintEq43 {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ) (ke : Fin K_E) : Prop :=
  4 * nlehInverseUpper phi xi chi
        (tildeGamma phi xi chi (eps0 ke)) (tildeGamma phi xi chi (eps ke)) +
      (tauC - tau) * sigmaSq * rhoD *
        (∑ m : Fin M, (a m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) ≤
    4 * (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
      (tauC - tau) * sigmaSq * rhoD *
        (∑ m : Fin M, (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) +
      4 * (tauC - tau) * sigmaSq

theorem heConstraintEq43_def {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) :
    heConstraintEq43 (K_I := K_I) tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar eps0 =
      fun a etaI etaE eps ke ↦
        4 * nlehInverseUpper phi xi chi
              (tildeGamma phi xi chi (eps0 ke)) (tildeGamma phi xi chi (eps ke)) +
            (tauC - tau) * sigmaSq * rhoD *
              (∑ m : Fin M,
                (a m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) ≤
          4 * (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
            (tauC - tau) * sigmaSq * rhoD *
              (∑ m : Fin M,
                (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) +
            4 * (tauC - tau) * sigmaSq := by rfl

@[simp]
theorem heConstraintEq43_iff {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ) (ke : Fin K_E) :
    heConstraintEq43 tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar eps0 a etaI etaE eps ke ↔
      4 * nlehInverseUpper phi xi chi
            (tildeGamma phi xi chi (eps0 ke)) (tildeGamma phi xi chi (eps ke)) +
          (tauC - tau) * sigmaSq * rhoD *
            (∑ m : Fin M,
              (a m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) ≤
        4 * (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
          (tauC - tau) * sigmaSq * rhoD *
            (∑ m : Fin M,
              (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) +
          4 * (tauC - tau) * sigmaSq := by rfl

/-- Exact equivalence between `heConstraintEq41` and `heConstraintEq43`. -/
theorem heConstraintEq41_iff_heConstraintEq43 {M K_I K_E : ℕ}
    (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (hBar : Fin M → Fin K_E → ℝ) (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ)
    (ke : Fin K_E) :
    heConstraintEq41 tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar eps0 a etaI etaE eps ke ↔
      heConstraintEq43 tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar eps0 a etaI etaE eps ke := by
  rw [heConstraintEq41_iff, heConstraintEq43_iff]
  have hmul := congrArg ((tauC - tau) * sigmaSq * rhoD * ·) (show
    (∑ m : Fin M, (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) -
      (∑ m : Fin M, (a m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) =
    4 * ∑ m : Fin M, a m * heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Convexified SCA harvested-energy constraint linearizing $(a_m + \mathcal{Z}_{m, k_e})^2$
around $(a_0, \eta^{\mathtt{I}}_0, \eta^{\mathtt{E}}_0, \epsilon_0)$. -/
def heConstraintConvexEq44 {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ) (ke : Fin K_E) : Prop :=
  4 * nlehInverseUpper phi xi chi
        (tildeGamma phi xi chi (eps0 ke)) (tildeGamma phi xi chi (eps ke)) +
      (tauC - tau) * sigmaSq * rhoD *
        (∑ m : Fin M, (a m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) ≤
    4 * (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
      4 * (tauC - tau) * sigmaSq +
      (tauC - tau) * sigmaSq * rhoD *
        (∑ m : Fin M, (a0 m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke) *
          (2 * (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) -
            a0 m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke))

theorem heConstraintConvexEq44_def {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) :
    heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar a0 etaI0 etaE0 eps0 =
      fun a etaI etaE eps ke ↦
        4 * nlehInverseUpper phi xi chi
              (tildeGamma phi xi chi (eps0 ke)) (tildeGamma phi xi chi (eps ke)) +
            (tauC - tau) * sigmaSq * rhoD *
              (∑ m : Fin M,
                (a m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) ≤
          4 * (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
            4 * (tauC - tau) * sigmaSq +
            (tauC - tau) * sigmaSq * rhoD *
              (∑ m : Fin M,
                (a0 m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke) *
                  (2 * (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) -
                    a0 m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke)) := by rfl

@[simp]
theorem heConstraintConvexEq44_iff {M K_I K_E : ℕ} (tau tauC sigmaSq rhoD phi xi chi : ℝ) (N : ℕ)
    (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ) (ke : Fin K_E) :
    heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar a0 etaI0 etaE0 eps0 a etaI etaE eps ke ↔
      4 * nlehInverseUpper phi xi chi
            (tildeGamma phi xi chi (eps0 ke)) (tildeGamma phi xi chi (eps ke)) +
          (tauC - tau) * sigmaSq * rhoD *
            (∑ m : Fin M,
              (a m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2) ≤
        4 * (tauC - tau) * sigmaSq * rhoD * heBaseESum PsetE dBar eBar fBar etaE ke +
          4 * (tauC - tau) * sigmaSq +
          (tauC - tau) * sigmaSq * rhoD *
            (∑ m : Fin M,
              (a0 m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke) *
                (2 * (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) -
                  a0 m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke)) := by rfl

/-- Inner-approximation soundness: `heConstraintConvexEq44` implies `heConstraintEq41`. -/
theorem heConstraintConvexEq44_imp_heConstraintEq41 {M K_I K_E : ℕ} {tau tauC sigmaSq rhoD : ℝ}
    (phi xi chi : ℝ) (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (hBar : Fin M → Fin K_E → ℝ) (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ)
    (etaE0 : Fin M → Fin K_E → ℝ) (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ)
    (ke : Fin K_E) (htau : tau ≤ tauC) (hSig : 0 ≤ sigmaSq) (hRho : 0 ≤ rhoD)
    (h44 : heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N
      PsetE dBar eBar fBar hBar a0 etaI0 etaE0 eps0 a etaI etaE eps ke) :
    heConstraintEq41 tau tauC sigmaSq rhoD phi xi chi N
      PsetE dBar eBar fBar hBar eps0 a etaI etaE eps ke := by
  rw [heConstraintEq41_iff_heConstraintEq43, heConstraintEq43_iff]
  rw [heConstraintConvexEq44_iff] at h44
  have htan :
      (∑ m : Fin M, (a0 m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke) *
        (2 * (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) -
          a0 m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke)) ≤
      ∑ m : Fin M, (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke) ^ 2 :=
    Finset.sum_le_sum fun m _ ↦ by
      linarith [tangent_quad_le_sq
        (a m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI etaE m ke)
        (a0 m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke)]
  linarith [mul_le_mul_of_nonneg_left htan
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr htau) hSig) hRho)]

/-- Soundness of `heConstraintConvexEq44` for $\epsilon_{k_e} \leq
\mathcal{E}^{\mathrm{NL}}_{k_e}$. -/
theorem heConstraintConvexEq44_imp_he_ge {M K_I K_E : ℕ} {tau tauC sigmaSq rhoD phi xi : ℝ}
    (chi : ℝ) (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E)) (dBar : Fin M → Fin K_E → ℝ)
    (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ) (hBar : Fin M → Fin K_E → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (eps0 : Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (eps : Fin K_E → ℝ) (ke : Fin K_E)
    (htau : tau ≤ tauC) (hSig : 0 ≤ sigmaSq) (hRho : 0 < rhoD) (hxi : 0 < xi)
    (heps0 : 0 ≤ eps0 ke) (heps0_lt : eps0 ke < phi) (heps : 0 ≤ eps ke) (heps_lt : eps ke < phi)
    (h44 : heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N
      PsetE dBar eBar fBar hBar a0 etaI0 etaE0 eps0 a etaI etaE eps ke) :
    eps ke ≤ nlehHarvestedEnergy phi xi chi
      (averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a etaI etaE ke) := by
  have h41 := heConstraintConvexEq44_imp_heConstraintEq41 phi xi chi N PsetE
    dBar eBar fBar hBar a0 etaI0 etaE0 eps0 a etaI etaE eps ke htau hSig hRho.le h44
  rw [heConstraintEq41_iff,
    heEq41_lhs_eq_averageRfEnergy N PsetE dBar eBar fBar hBar a etaI etaE ke hRho.ne'] at h41
  exact (he_ge_iff_rf_ge_nlehInverse chi hxi heps heps_lt).mpr ((nlehInverse_le_nlehInverseUpper
    chi hxi (tildeGamma_mem_Ioo xi chi heps0 heps0_lt)
    (tildeGamma_mem_Ioo xi chi heps heps_lt)).trans h41)

/-- Tightness of `heConstraintConvexEq44` at $(a_0, \eta^{\mathtt{I}}_0, \eta^{\mathtt{E}}_0,
\epsilon_0)$. -/
theorem heConstraintConvexEq44_self_iff {M K_I K_E : ℕ} {tau tauC sigmaSq rhoD : ℝ}
    (phi xi chi : ℝ) (N : ℕ) (PsetE : Fin K_E → Finset (Fin K_E))
    (dBar : Fin M → Fin K_E → ℝ) (eBar fBar : Fin M → Fin K_E → Fin K_E → ℝ)
    (hBar : Fin M → Fin K_E → ℝ) (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ)
    (etaE0 : Fin M → Fin K_E → ℝ) (eps0 : Fin K_E → ℝ) (ke : Fin K_E) (hRho : rhoD ≠ 0) :
    heConstraintConvexEq44 tau tauC sigmaSq rhoD phi xi chi N
        PsetE dBar eBar fBar hBar a0 etaI0 etaE0 eps0 a0 etaI0 etaE0 eps0 ke ↔
      nlehInverse phi xi chi (tildeGamma phi xi chi (eps0 ke)) ≤
        averageRfEnergy tau tauC sigmaSq rhoD N PsetE dBar eBar fBar hBar a0 etaI0 etaE0 ke := by
  have htan_self :
      (∑ m : Fin M, (a0 m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke) *
        (2 * (a0 m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke) -
          a0 m - heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke)) =
      ∑ m : Fin M, (a0 m + heAuxLinearZ N PsetE dBar eBar fBar hBar etaI0 etaE0 m ke) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heConstraintConvexEq44_iff, htan_self]
  trans heConstraintEq43 tau tauC sigmaSq rhoD phi xi chi N PsetE
      dBar eBar fBar hBar eps0 a0 etaI0 etaE0 eps0 ke
  · rw [heConstraintEq43_iff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [← heConstraintEq41_iff_heConstraintEq43, heConstraintEq41_iff, nlehInverseUpper_self,
      heEq41_lhs_eq_averageRfEnergy N PsetE dBar eBar fBar hBar a0 etaI0 etaE0 ke hRho]

/-! ### 4. Spectral-Efficiency and SINR Constraint SCA Reformulation -/

/-- Equivalent SINR threshold $\mathcal{T}_{k_i} = 2^{\mathcal{S}_{k_i} /
(1 - \tau / \tau_c)} - 1$. -/
noncomputable def sinrThreshold (tau tauC sTh : ℝ) : ℝ :=
  (2 : ℝ) ^ (sTh / (1 - tau / tauC)) - 1

theorem sinrThreshold_def (tau tauC : ℝ) :
    sinrThreshold tau tauC = fun sTh ↦ (2 : ℝ) ^ (sTh / (1 - tau / tauC)) - 1 := by rfl

@[simp]
theorem sinrThreshold_apply (tau tauC sTh : ℝ) :
    sinrThreshold tau tauC sTh = (2 : ℝ) ^ (sTh / (1 - tau / tauC)) - 1 := by rfl

/-- Exact equivalence between $\mathrm{SE} \geq \mathcal{S}$ and $\mathrm{SINR} \geq \mathcal{T}$
for $0 \leq \tau < \tau_c$ and $\mathrm{SINR} > -1$. -/
theorem spectralEfficiency_ge_iff_sinr_ge {tau tauC sinr : ℝ} (sTh : ℝ)
    (htau0 : 0 ≤ tau) (htau : tau < tauC) (hsinr : -1 < sinr) :
    sTh ≤ spectralEfficiency tau tauC sinr ↔ sinrThreshold tau tauC sTh ≤ sinr := by
  have hfrac : 0 < 1 - tau / tauC :=
    sub_pos.mpr ((div_lt_one (lt_of_le_of_lt htau0 htau)).mpr htau)
  rw [spectralEfficiency_apply, sinrThreshold_apply, ← div_le_iff₀' hfrac,
    Real.logb, le_div_iff₀ (Real.log_pos one_lt_two),
    Real.le_log_iff_exp_le (by linarith : 0 < 1 + sinr),
    show Real.exp (sTh / (1 - tau / tauC) * Real.log 2) =
        (2 : ℝ) ^ (sTh / (1 - tau / tauC)) by
      rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict positivity of `sinrThreshold` when $0 \leq \tau < \tau_c$ and $\mathcal{S} > 0$. -/
theorem sinrThreshold_pos {tau tauC sTh : ℝ} (htau0 : 0 ≤ tau) (htau : tau < tauC) (hs : 0 < sTh) :
    0 < sinrThreshold tau tauC sTh := by
  rw [sinrThreshold_apply]
  linarith [Real.one_lt_rpow one_lt_two
    (div_pos hs (sub_pos.mpr ((div_lt_one (lt_of_le_of_lt htau0 htau)).mpr htau)))]

/-- Coherent ZF array-amplitude sum $q_{k_i} = \sum_m \alpha^{\mathrm{PZF}}_{m k_i}
\sqrt{a_m \eta^{\mathtt{I}}_{m k_i}}$. -/
noncomputable def qTerm {M K_I : ℕ} (alphaZF : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (ki : Fin K_I) : ℝ :=
  ∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * etaI m ki)

theorem qTerm_def {M K_I : ℕ} (alphaZF : Fin M → Fin K_I → ℝ) :
    qTerm alphaZF = fun a etaI ki ↦ ∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * etaI m ki) := by
  rfl

@[simp]
theorem qTerm_apply {M K_I : ℕ} (alphaZF : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (ki : Fin K_I) :
    qTerm alphaZF a etaI ki = ∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * etaI m ki) := by rfl

/-- Nonnegativity of `qTerm` when all precoder normalization coefficients are nonnegative. -/
theorem qTerm_nonneg {M K_I : ℕ} {alphaZF : Fin M → Fin K_I → ℝ}
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) {ki : Fin K_I}
    (hAlpha : ∀ m : Fin M, 0 ≤ alphaZF m ki) : 0 ≤ qTerm alphaZF a etaI ki := by
  rw [qTerm_apply]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hAlpha m) (Real.sqrt_nonneg _)

/-- Total per-AP information power coefficient sum $\eta^{\mathtt{I}}_m$. -/
def etaISum {M K_I : ℕ} (etaI : Fin M → Fin K_I → ℝ) (m : Fin M) : ℝ :=
  ∑ ki : Fin K_I, etaI m ki

theorem etaISum_def {M K_I : ℕ} :
    etaISum (M := M) (K_I := K_I) = fun etaI m ↦ ∑ ki : Fin K_I, etaI m ki := by rfl

@[simp]
theorem etaISum_apply {M K_I : ℕ} (etaI : Fin M → Fin K_I → ℝ) (m : Fin M) :
    etaISum etaI m = ∑ ki : Fin K_I, etaI m ki := by rfl

/-- Total per-AP energy power coefficient sum $\eta^{\mathtt{E}}_m$. -/
def etaESum {M K_E : ℕ} (etaE : Fin M → Fin K_E → ℝ) (m : Fin M) : ℝ :=
  ∑ ke : Fin K_E, etaE m ke

theorem etaESum_def {M K_E : ℕ} :
    etaESum (M := M) (K_E := K_E) = fun etaE m ↦ ∑ ke : Fin K_E, etaE m ke := by rfl

@[simp]
theorem etaESum_apply {M K_E : ℕ} (etaE : Fin M → Fin K_E → ℝ) (m : Fin M) :
    etaESum etaE m = ∑ ke : Fin K_E, etaE m ke := by rfl

/-- Per-AP power-sum difference $\omega_m = \eta^{\mathtt{I}}_m - \eta^{\mathtt{E}}_m$. -/
def omegaDiff {M K_I K_E : ℕ} (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (m : Fin M) : ℝ := etaISum etaI m - etaESum etaE m

theorem omegaDiff_def {M K_I K_E : ℕ} :
    omegaDiff (M := M) (K_I := K_I) (K_E := K_E) =
      fun etaI etaE m ↦ etaISum etaI m - etaESum etaE m := by rfl

@[simp]
theorem omegaDiff_apply {M K_I K_E : ℕ} (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (m : Fin M) : omegaDiff etaI etaE m = etaISum etaI m - etaESum etaE m := by rfl

private theorem interferenceError_eq_omegaDiff {M K_I K_E : ℕ} (rhoD : ℝ)
    (barE : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (ki : Fin K_I) :
    interferenceErrorSINRTerm rhoD barE a etaI etaE ki =
      rhoD * (∑ m : Fin M, a m * omegaDiff etaI etaE m * barE m ki) +
        rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) := by
  rw [interferenceErrorSINRTerm_apply, Finset.sum_comm,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin K_E)))]
  simp only [omegaDiff_apply, etaISum_apply, etaESum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [mul_sub, sub_mul, one_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc,
    mul_left_comm (a m), Finset.sum_sub_distrib]
  ring

private theorem interferenceError_nonneg {M K_I K_E : ℕ} {rhoD : ℝ}
    {barE : Fin M → Fin K_I → ℝ} {a : Fin M → ℝ} {etaI : Fin M → Fin K_I → ℝ}
    {etaE : Fin M → Fin K_E → ℝ} {ki : Fin K_I} (hRhoD : 0 ≤ rhoD)
    (hBarE : ∀ m : Fin M, 0 ≤ barE m ki) (ha : ∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1)
    (hEtaI : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ etaI m ki')
    (hEtaE : ∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE m ke) :
    0 ≤ interferenceErrorSINRTerm rhoD barE a etaI etaE ki := by
  rw [interferenceErrorSINRTerm_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun ki' _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (ha m).1 hRhoD) (hEtaI m ki')) (hBarE m))
    (Finset.sum_nonneg fun ke _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha m).2) hRhoD) (hEtaE m ke))
        (hBarE m))

/-- Nonnegativity of `closedFormSINR` on valid power allocations and error variances. -/
theorem closedFormSINR_nonneg {M K_I K_E : ℕ} {rhoD : ℝ}
    {PsetI : Fin K_I → Finset (Fin K_I)} {alphaZF barE : Fin M → Fin K_I → ℝ}
    {a : Fin M → ℝ} {etaI : Fin M → Fin K_I → ℝ} {etaE : Fin M → Fin K_E → ℝ}
    {ki : Fin K_I} (hRhoD : 0 ≤ rhoD) (hBarE : ∀ m : Fin M, 0 ≤ barE m ki)
    (ha : ∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1)
    (hEtaI : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ etaI m ki')
    (hEtaE : ∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE m ke) :
    0 ≤ closedFormSINR rhoD PsetI alphaZF barE a etaI etaE ki := by
  rw [closedFormSINR_apply]
  have hPC : 0 ≤ pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a etaI ki := by
    rw [pilotContaminationSINRTerm_apply]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hIE := interferenceError_nonneg hRhoD hBarE ha hEtaI hEtaE
  exact div_nonneg (sq_nonneg _) (by linarith)

private theorem sinrNumerator_eq_rhoD_mul_qTerm_sq {M K_I : ℕ} {rhoD : ℝ} (hRhoD : 0 ≤ rhoD)
    (alphaZF : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (ki : Fin K_I) :
    (∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki)) ^ 2 =
      rhoD * qTerm alphaZF a etaI ki ^ 2 := by
  have hsum : (∑ m : Fin M, alphaZF m ki * Real.sqrt (a m * rhoD * etaI m ki)) =
      Real.sqrt rhoD * qTerm alphaZF a etaI ki := by
    rw [qTerm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show a m * rhoD * etaI m ki = rhoD * (a m * etaI m ki) by ring, Real.sqrt_mul hRhoD]
    ring
  rw [hsum, mul_pow, Real.sq_sqrt hRhoD]

/-- Counterexample refuting the intermediate SINR denominator expression with $K_{\mathtt{E}} = 2$,
demonstrating all three discrepancies: (1) omitting $\eta^{\mathtt{E}}_m \bar{e}_{m k_i}$ causes
strict underestimation in the pure-ER ($a = 0$) regime ($1 < 2$); (2) retaining the duplicate IR
sum $\sum_{k'_i} a_m \eta^{\mathtt{I}}_{m k'_i} \bar{e}_{m k_i}$ and (3) inserting the spurious
inner $\sum_{k_e \in \mathcal{K}_{\mathtt{E}}}$ multiplying $a_m \omega_m \bar{e}_{m k_i}$ by
$K_{\mathtt{E}} = 2$ both cause strict overestimation in the pure-IR ($a = 1$) regime ($2 < 3$
from the spurious $\sum_{k_e}$ alone, and $2 < 4$ literally). -/
theorem counterexample_eq45b_missing_etaE :
    let rhoD : ℝ := 1
    let barE : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let aE : Fin 1 → ℝ := fun _ ↦ 0
    let etaIE : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let etaEE : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let aI : Fin 1 → ℝ := fun _ ↦ 1
    let etaII : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let etaEI : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 0
    (rhoD * (∑ m : Fin 1, ∑ ki' : Fin 1, aE m * etaIE m ki' * barE m 0) +
        rhoD * (∑ m : Fin 1, ∑ _ke : Fin 2, aE m * omegaDiff etaIE etaEE m * barE m 0) + 1 <
      interferenceErrorSINRTerm rhoD barE aE etaIE etaEE 0 + 1) ∧
    (interferenceErrorSINRTerm rhoD barE aI etaII etaEI 0 + 1 <
      rhoD * (∑ m : Fin 1, ∑ _ke : Fin 2, aI m * omegaDiff etaII etaEI m * barE m 0) +
        rhoD * (∑ m : Fin 1, etaESum etaEI m * barE m 0) + 1) ∧
    (interferenceErrorSINRTerm rhoD barE aI etaII etaEI 0 + 1 <
      rhoD * (∑ m : Fin 1, ∑ ki' : Fin 1, aI m * etaII m ki' * barE m 0) +
        rhoD * (∑ m : Fin 1, ∑ _ke : Fin 2, aI m * omegaDiff etaII etaEI m * barE m 0) + 1) := by
  simp [interferenceErrorSINRTerm_apply, omegaDiff_apply, etaISum_apply, etaESum_apply]

/-- Convexified SINR constraint around $(a_0, \eta^{\mathtt{I}}_0, \eta^{\mathtt{E}}_0)$, written
literally with linear $q_{k'_i}$ in the pilot-contamination sum; sound only when IR pilots are
orthogonal (`(PsetI ki).erase ki = ∅`). -/
def sinrConstraintConvexEq47 {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (ki : Fin K_I) : Prop :=
  4 + 4 * rhoD * (∑ ki' ∈ (PsetI ki).erase ki, qTerm alphaZF a etaI ki') +
      rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
      4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
    (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
        (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
      rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
        (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m))

theorem sinrConstraintConvexEq47_def {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ) :
    sinrConstraintConvexEq47 rhoD sinrTh PsetI alphaZF barE a0 etaI0 etaE0 =
      fun a etaI etaE ki ↦
        4 + 4 * rhoD * (∑ ki' ∈ (PsetI ki).erase ki, qTerm alphaZF a etaI ki') +
            rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
            4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
          (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
              (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
            rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
              (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m)) := by rfl

@[simp]
theorem sinrConstraintConvexEq47_iff {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (ki : Fin K_I) :
    sinrConstraintConvexEq47 rhoD sinrTh PsetI alphaZF barE a0 etaI0 etaE0 a etaI etaE ki ↔
      4 + 4 * rhoD * (∑ ki' ∈ (PsetI ki).erase ki, qTerm alphaZF a etaI ki') +
          rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
          4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
        (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
            (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
          rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
            (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m)) := by rfl

/-- Counterexample showing `sinrConstraintConvexEq47` without $q_{k'_i}^2$ fails when pilot
sharing holds and $q_{k'_i} > 1$. -/
theorem counterexample_eq47_missing_sq :
    let PsetI : Fin 2 → Finset (Fin 2) := fun _ ↦ {0, 1}
    let alphaZF : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 5
    let barE : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let etaI : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 9 / 25
    let etaE : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    ((PsetI 0).erase 0).Nonempty ∧ (∀ m : Fin 1, a m = 0 ∨ a m = 1) ∧
      (∀ m : Fin 1, (∑ ki : Fin 2, etaI m ki) ≤ 1) ∧
      sinrConstraintConvexEq47 1 1 PsetI alphaZF barE a etaI etaE a etaI etaE 0 ∧
      closedFormSINR 1 PsetI alphaZF barE a etaI etaE 0 < 1 := by
  have hs9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hs25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have herase : (({0, 1} : Finset (Fin 2)).erase 0) = {1} := by decide
  refine ⟨⟨1, by decide⟩, fun _ ↦ Or.inr rfl, fun _ ↦ by simp; norm_num, ?_, ?_⟩
  · rw [sinrConstraintConvexEq47_iff, herase]
    simp [qTerm_apply, omegaDiff_apply, etaISum_apply, etaESum_apply, hs9, hs25]
    norm_num
  · rw [closedFormSINR_apply, pilotContaminationSINRTerm_apply, interferenceErrorSINRTerm_apply,
      herase]
    simp [hs9, hs25]
    norm_num

private theorem sinr_tangent_rhs_le {M K_I K_E : ℕ} {rhoD sinrTh : ℝ}
    (alphaZF barE : Fin M → Fin K_I → ℝ) (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ)
    (etaE0 : Fin M → Fin K_E → ℝ) (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ)
    (etaE : Fin M → Fin K_E → ℝ) (ki : Fin K_I) (hRhoD : 0 ≤ rhoD) (hT : 0 < sinrTh)
    (hBarE : ∀ m : Fin M, 0 ≤ barE m ki) :
    (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
          (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
        rhoD * (∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
          (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m))) -
        rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) -
        4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
      4 * (rhoD * qTerm alphaZF a etaI ki ^ 2 / sinrTh) -
        4 * interferenceErrorSINRTerm rhoD barE a etaI etaE ki := by
  have hq := mul_le_mul_of_nonneg_left
    (tangent_quad_le_sq (qTerm alphaZF a etaI ki) (qTerm alphaZF a0 etaI0 ki))
    (by positivity : 0 ≤ 4 * rhoD / sinrTh)
  have hom_mul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ by
    linarith [mul_le_mul_of_nonneg_left
      (tangent_quad_le_sq (a m - omegaDiff etaI etaE m) (a0 m - omegaDiff etaI0 etaE0 m))
      (hBarE m)] :
    (∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
      (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m))) ≤
      ∑ m : Fin M, barE m ki * (a m - omegaDiff etaI etaE m) ^ 2) hRhoD
  have hpol_mul := congrArg (rhoD * ·) (show
    (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) -
      (∑ m : Fin M, barE m ki * (a m - omegaDiff etaI etaE m) ^ 2) =
    4 * ∑ m : Fin M, a m * omegaDiff etaI etaE m * barE m ki by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [interferenceError_eq_omegaDiff]
  linarith [show (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
      (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) =
      (4 * rhoD / sinrTh) *
        (qTerm alphaZF a0 etaI0 ki *
          (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki)) by ring,
    show 4 * (rhoD * qTerm alphaZF a etaI ki ^ 2 / sinrTh) =
      (4 * rhoD / sinrTh) * qTerm alphaZF a etaI ki ^ 2 by ring]

/-- Under orthogonal IR pilots `(PsetI ki).erase ki = ∅`, `sinrConstraintConvexEq47` is an
exact sound inner approximation of `closedFormSINR ≥ sinrTh`. -/
theorem sinrConstraintConvexEq47_imp_closedFormSINR_ge {M K_I K_E : ℕ} {rhoD sinrTh : ℝ}
    {PsetI : Fin K_I → Finset (Fin K_I)} {alphaZF barE : Fin M → Fin K_I → ℝ}
    {a0 : Fin M → ℝ} {etaI0 : Fin M → Fin K_I → ℝ} {etaE0 : Fin M → Fin K_E → ℝ}
    {a : Fin M → ℝ} {etaI : Fin M → Fin K_I → ℝ} {etaE : Fin M → Fin K_E → ℝ}
    {ki : Fin K_I} (hOrth : (PsetI ki).erase ki = ∅) (hRhoD : 0 ≤ rhoD) (hT : 0 < sinrTh)
    (hBarE : ∀ m : Fin M, 0 ≤ barE m ki) (ha : ∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1)
    (hEtaI : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ etaI m ki')
    (hEtaE : ∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE m ke)
    (h47 : sinrConstraintConvexEq47 rhoD sinrTh PsetI alphaZF barE a0 etaI0 etaE0 a etaI etaE ki) :
    sinrTh ≤ closedFormSINR rhoD PsetI alphaZF barE a etaI etaE ki := by
  rw [sinrConstraintConvexEq47_iff, hOrth, Finset.sum_empty, mul_zero, add_zero] at h47
  have htr := sinr_tangent_rhs_le alphaZF barE a0 etaI0 etaE0 a etaI etaE ki hRhoD hT hBarE
  have hden_pos : 0 < interferenceErrorSINRTerm rhoD barE a etaI etaE ki + 1 := by
    linarith [interferenceError_nonneg hRhoD hBarE ha hEtaI hEtaE]
  rw [closedFormSINR_apply, sinrNumerator_eq_rhoD_mul_qTerm_sq hRhoD,
    pilotContaminationSINRTerm_apply, hOrth, Finset.sum_empty, zero_add, le_div_iff₀ hden_pos]
  exact (le_div_iff₀' hT).mp (by linarith)

/-- Tightness of `sinrConstraintConvexEq47` at $(a_0, \eta^{\mathtt{I}}_0, \eta^{\mathtt{E}}_0)$
under orthogonal information-receiver pilots. -/
theorem sinrConstraintConvexEq47_self_iff {M K_I K_E : ℕ} {rhoD sinrTh : ℝ}
    {PsetI : Fin K_I → Finset (Fin K_I)} {alphaZF barE : Fin M → Fin K_I → ℝ}
    {a0 : Fin M → ℝ} {etaI0 : Fin M → Fin K_I → ℝ} {etaE0 : Fin M → Fin K_E → ℝ}
    {ki : Fin K_I} (hOrth : (PsetI ki).erase ki = ∅) (hRhoD : 0 ≤ rhoD) (hT : 0 < sinrTh)
    (hBarE : ∀ m : Fin M, 0 ≤ barE m ki) (ha0 : ∀ m : Fin M, a0 m ∈ Set.Icc (0 : ℝ) 1)
    (hEtaI0 : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ etaI0 m ki')
    (hEtaE0 : ∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE0 m ke) :
    sinrConstraintConvexEq47 rhoD sinrTh PsetI alphaZF barE a0 etaI0 etaE0 a0 etaI0 etaE0 ki ↔
      sinrTh ≤ closedFormSINR rhoD PsetI alphaZF barE a0 etaI0 etaE0 ki := by
  refine ⟨sinrConstraintConvexEq47_imp_closedFormSINR_ge hOrth hRhoD hT hBarE ha0 hEtaI0 hEtaE0,
    fun hsinr ↦ ?_⟩
  have hden_pos : 0 < interferenceErrorSINRTerm rhoD barE a0 etaI0 etaE0 ki + 1 := by
    linarith [interferenceError_nonneg hRhoD hBarE ha0 hEtaI0 hEtaE0]
  rw [closedFormSINR_apply, sinrNumerator_eq_rhoD_mul_qTerm_sq hRhoD,
    pilotContaminationSINRTerm_apply, hOrth, Finset.sum_empty, zero_add,
    le_div_iff₀ hden_pos] at hsinr
  have hdiv := (le_div_iff₀' hT).mpr hsinr
  rw [interferenceError_eq_omegaDiff] at hdiv
  rw [sinrConstraintConvexEq47_iff, hOrth, Finset.sum_empty, mul_zero, add_zero]
  have hom_mul := congrArg (rhoD * ·) (show
    (∑ m : Fin M, barE m ki * (a0 m + omegaDiff etaI0 etaE0 m) ^ 2) -
      (∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
        (2 * (a0 m - omegaDiff etaI0 etaE0 m) - (a0 m - omegaDiff etaI0 etaE0 m))) =
    4 * ∑ m : Fin M, a0 m * omegaDiff etaI0 etaE0 m * barE m ki by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  linarith [show (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
      (2 * qTerm alphaZF a0 etaI0 ki - qTerm alphaZF a0 etaI0 ki) =
    4 * (rhoD * qTerm alphaZF a0 etaI0 ki ^ 2 / sinrTh) by ring]

/-- Division-guarded AM-GM linear upper bound on $\sqrt{a e}$ around $(a_0, e_0)$: uses the
weighted AM-GM tangent $\frac{1}{2}(\sqrt{e_0 / a_0}\,a + \sqrt{a_0 / e_0}\,e)$ when $a_0 > 0$
and $e_0 > 0$, and the symmetric unweighted AM-GM bound $(a + e) / 2$ otherwise (eliminating `/ 0`
at energy-harvesting access points $a_0 = 0$ while remaining exact at $(0, 0)$). -/
noncomputable def amgmSqrtLinearUpper (a0 e0 a e : ℝ) : ℝ :=
  if 0 < a0 ∧ 0 < e0 then
    (1 / 2) * (Real.sqrt (e0 / a0) * a + Real.sqrt (a0 / e0) * e)
  else (a + e) / 2

theorem amgmSqrtLinearUpper_def (a0 e0 : ℝ) :
    amgmSqrtLinearUpper a0 e0 = fun a e ↦
      if 0 < a0 ∧ 0 < e0 then
        (1 / 2) * (Real.sqrt (e0 / a0) * a + Real.sqrt (a0 / e0) * e)
      else (a + e) / 2 := by rfl

@[simp]
theorem amgmSqrtLinearUpper_apply (a0 e0 a e : ℝ) :
    amgmSqrtLinearUpper a0 e0 a e =
      if 0 < a0 ∧ 0 < e0 then
        (1 / 2) * (Real.sqrt (e0 / a0) * a + Real.sqrt (a0 / e0) * e)
      else (a + e) / 2 := by rfl

private theorem sqrt_mul_le_amgm_tangent {a0 eta0 a eta : ℝ}
    (ha0 : 0 < a0) (heta0 : 0 < eta0) (ha : 0 ≤ a) (heta : 0 ≤ eta) :
    Real.sqrt (a * eta) ≤
      (1 / 2) * (Real.sqrt (eta0 / a0) * a + Real.sqrt (a0 / eta0) * eta) := by
  have hprod : Real.sqrt (eta0 / a0) * Real.sqrt (a0 / eta0) = 1 := by
    rw [← Real.sqrt_mul (div_pos heta0 ha0).le,
      show eta0 / a0 * (a0 / eta0) = 1 by field_simp [ha0.ne', heta0.ne'], Real.sqrt_one]
  have hid : ((1 / 2) * (Real.sqrt (eta0 / a0) * a + Real.sqrt (a0 / eta0) * eta)) ^ 2 -
        ((1 / 2) * (Real.sqrt (eta0 / a0) * a - Real.sqrt (a0 / eta0) * eta)) ^ 2 =
      (Real.sqrt (eta0 / a0) * Real.sqrt (a0 / eta0)) * (a * eta) := by ring
  rw [hprod, one_mul] at hid
  refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
  rw [Real.sq_sqrt (mul_nonneg ha heta)]
  linarith [sq_nonneg ((1 / 2) * (Real.sqrt (eta0 / a0) * a - Real.sqrt (a0 / eta0) * eta))]

/-- Universal AM-GM linear upper bound $\sqrt{a e} \leq \mathrm{amgmSqrtLinearUpper}(a_0, e_0, a,
e)$ for all `a0, e0 : ℝ` and nonnegative `a, e` with no positivity restriction on `(a0, e0)`. -/
theorem sqrt_mul_le_amgmSqrtLinearUpper (a0 e0 a e : ℝ) (ha : 0 ≤ a) (he : 0 ≤ e) :
    Real.sqrt (a * e) ≤ amgmSqrtLinearUpper a0 e0 a e := by
  rw [amgmSqrtLinearUpper_apply]
  split_ifs with h
  · exact sqrt_mul_le_amgm_tangent h.1 h.2 ha he
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith [sq_nonneg (a - e)]

/-- Exactness of `amgmSqrtLinearUpper` at $(0, 0)$ and on the strictly positive quadrant. -/
theorem amgmSqrtLinearUpper_self {a0 e0 : ℝ} (h : (a0 = 0 ∧ e0 = 0) ∨ (0 < a0 ∧ 0 < e0)) :
    amgmSqrtLinearUpper a0 e0 a0 e0 = Real.sqrt (a0 * e0) := by
  rw [amgmSqrtLinearUpper_apply]
  rcases h with ⟨rfl, rfl⟩ | ⟨ha0, he0⟩
  · simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨ha0, he0⟩).elim)]
    have h1 : Real.sqrt (e0 / a0) * a0 = Real.sqrt (a0 * e0) := by
      calc Real.sqrt (e0 / a0) * a0
          = Real.sqrt (e0 / a0) * Real.sqrt (a0 ^ 2) := by rw [Real.sqrt_sq ha0.le]
        _ = Real.sqrt (e0 / a0 * a0 ^ 2) := (Real.sqrt_mul (div_pos he0 ha0).le _).symm
        _ = Real.sqrt (a0 * e0) := by congr 1; field_simp [ha0.ne']
    have h2 : Real.sqrt (a0 / e0) * e0 = Real.sqrt (a0 * e0) := by
      calc Real.sqrt (a0 / e0) * e0
          = Real.sqrt (a0 / e0) * Real.sqrt (e0 ^ 2) := by rw [Real.sqrt_sq he0.le]
        _ = Real.sqrt (a0 / e0 * e0 ^ 2) := (Real.sqrt_mul (div_pos ha0 he0).le _).symm
        _ = Real.sqrt (a0 * e0) := by congr 1; field_simp [he0.ne']
    rw [h1, h2]
    ring

/-- Nonnegativity of `amgmSqrtLinearUpper` whenever `0 ≤ a` and `0 ≤ e`. -/
theorem amgmSqrtLinearUpper_nonneg (a0 e0 : ℝ) {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) :
    0 ≤ amgmSqrtLinearUpper a0 e0 a e :=
  (Real.sqrt_nonneg (a * e)).trans (sqrt_mul_le_amgmSqrtLinearUpper a0 e0 a e ha he)

/-- Linearity of `amgmSqrtLinearUpper a0 e0` in `(a, e)`. -/
theorem amgmSqrtLinearUpper_linear (a0 e0 t s a₁ e₁ a₂ e₂ : ℝ) :
    amgmSqrtLinearUpper a0 e0 (t * a₁ + s * a₂) (t * e₁ + s * e₂) =
      t * amgmSqrtLinearUpper a0 e0 a₁ e₁ + s * amgmSqrtLinearUpper a0 e0 a₂ e₂ := by
  simp only [amgmSqrtLinearUpper_apply]
  split_ifs <;> ring

/-- Division-safe AM-GM linear upper bound on `qTerm` around any expansion point `(a0,
etaI0)`. -/
noncomputable def qTermLinearUpper {M K_I : ℕ} (alphaZF : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (ki : Fin K_I) : ℝ :=
  ∑ m : Fin M, alphaZF m ki * amgmSqrtLinearUpper (a0 m) (etaI0 m ki) (a m) (etaI m ki)

theorem qTermLinearUpper_def {M K_I : ℕ} (alphaZF : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) :
    qTermLinearUpper alphaZF a0 etaI0 = fun a etaI ki ↦
      ∑ m : Fin M, alphaZF m ki * amgmSqrtLinearUpper (a0 m) (etaI0 m ki) (a m) (etaI m ki) := by
  rfl

@[simp]
theorem qTermLinearUpper_apply {M K_I : ℕ} (alphaZF : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (a : Fin M → ℝ)
    (etaI : Fin M → Fin K_I → ℝ) (ki : Fin K_I) :
    qTermLinearUpper alphaZF a0 etaI0 a etaI ki =
      ∑ m : Fin M, alphaZF m ki * amgmSqrtLinearUpper (a0 m) (etaI0 m ki) (a m) (etaI m ki) := by
  rfl

/-- `qTermLinearUpper` globally upper-bounds `qTerm` for any expansion point `(a0, etaI0)`. -/
theorem qTerm_le_qTermLinearUpper {M K_I : ℕ} {alphaZF : Fin M → Fin K_I → ℝ}
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) {a : Fin M → ℝ}
    {etaI : Fin M → Fin K_I → ℝ} {ki : Fin K_I} (hAlpha : ∀ m : Fin M, 0 ≤ alphaZF m ki)
    (ha : ∀ m : Fin M, 0 ≤ a m) (hEtaI : ∀ m : Fin M, 0 ≤ etaI m ki) :
    qTerm alphaZF a etaI ki ≤ qTermLinearUpper alphaZF a0 etaI0 a etaI ki := by
  rw [qTerm_apply, qTermLinearUpper_apply]
  exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
    (sqrt_mul_le_amgmSqrtLinearUpper (a0 m) (etaI0 m ki) (a m) (etaI m ki) (ha m) (hEtaI m))
    (hAlpha m)

/-- Nonnegativity of `qTermLinearUpper` on nonnegative `(a, etaI)` and `alphaZF`. -/
theorem qTermLinearUpper_nonneg {M K_I : ℕ} {alphaZF : Fin M → Fin K_I → ℝ}
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) {a : Fin M → ℝ}
    {etaI : Fin M → Fin K_I → ℝ} {ki : Fin K_I} (hAlpha : ∀ m : Fin M, 0 ≤ alphaZF m ki)
    (ha : ∀ m : Fin M, 0 ≤ a m) (hEtaI : ∀ m : Fin M, 0 ≤ etaI m ki) :
    0 ≤ qTermLinearUpper alphaZF a0 etaI0 a etaI ki :=
  (qTerm_nonneg a etaI hAlpha).trans (qTerm_le_qTermLinearUpper a0 etaI0 hAlpha ha hEtaI)

/-- Tightness of `qTermLinearUpper` at `(a0, etaI0)` whenever each AP is either silent `(0, 0)`
or strictly positive in both `a0 m` and `etaI0 m ki`. -/
theorem qTermLinearUpper_self {M K_I : ℕ} {alphaZF : Fin M → Fin K_I → ℝ}
    {a0 : Fin M → ℝ} {etaI0 : Fin M → Fin K_I → ℝ} {ki : Fin K_I}
    (h : ∀ m : Fin M, (a0 m = 0 ∧ etaI0 m ki = 0) ∨ (0 < a0 m ∧ 0 < etaI0 m ki)) :
    qTermLinearUpper alphaZF a0 etaI0 a0 etaI0 ki = qTerm alphaZF a0 etaI0 ki := by
  rw [qTermLinearUpper_apply, qTerm_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [amgmSqrtLinearUpper_self (h m)]

/-- Linearity of `qTermLinearUpper alphaZF a0 etaI0` in `(a, etaI)`. -/
theorem qTermLinearUpper_linear {M K_I : ℕ} (alphaZF : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (t s : ℝ)
    (a₁ a₂ : Fin M → ℝ) (etaI₁ etaI₂ : Fin M → Fin K_I → ℝ) (ki : Fin K_I) :
    qTermLinearUpper alphaZF a0 etaI0 (t • a₁ + s • a₂) (t • etaI₁ + s • etaI₂) ki =
      t * qTermLinearUpper alphaZF a0 etaI0 a₁ etaI₁ ki +
        s * qTermLinearUpper alphaZF a0 etaI0 a₂ etaI₂ ki := by
  simp only [qTermLinearUpper_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    amgmSqrtLinearUpper_linear, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Repaired convex SINR constraint for arbitrary pilot-sharing sets `PsetI` without extra slack
variables: replaces each pilot-contamination square $q_{k'_i}^2$ by the squared `/ 0`-safe AM-GM
linear upper bound `(qTermLinearUpper alphaZF a0 etaI0 a etaI ki') ^ 2`. -/
def sinrConstraintConvexRepaired {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (ki : Fin K_I) : Prop :=
  4 + 4 * rhoD *
        (∑ ki' ∈ (PsetI ki).erase ki, (qTermLinearUpper alphaZF a0 etaI0 a etaI ki') ^ 2) +
      rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
      4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
    (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
        (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
      rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
        (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m))

theorem sinrConstraintConvexRepaired_def {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ) :
    sinrConstraintConvexRepaired rhoD sinrTh PsetI alphaZF barE a0 etaI0 etaE0 =
      fun a etaI etaE ki ↦
        4 + 4 * rhoD *
              (∑ ki' ∈ (PsetI ki).erase ki, (qTermLinearUpper alphaZF a0 etaI0 a etaI ki') ^ 2) +
            rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
            4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
          (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
              (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
            rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
              (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m)) := by rfl

@[simp]
theorem sinrConstraintConvexRepaired_iff {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (ki : Fin K_I) :
    sinrConstraintConvexRepaired rhoD sinrTh PsetI alphaZF barE a0 etaI0 etaE0 a etaI etaE ki ↔
      4 + 4 * rhoD *
            (∑ ki' ∈ (PsetI ki).erase ki, (qTermLinearUpper alphaZF a0 etaI0 a etaI ki') ^ 2) +
          rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
          4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
        (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
            (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
          rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
            (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m)) := by rfl

/-- Soundness of `sinrConstraintConvexRepaired` for arbitrary pilot-sharing sets `PsetI` and
arbitrary expansion points `(a0, etaI0, etaE0)` without positivity or orthogonality guards. -/
theorem sinrConstraintConvexRepaired_imp_closedFormSINR_ge {M K_I K_E : ℕ} {rhoD sinrTh : ℝ}
    {PsetI : Fin K_I → Finset (Fin K_I)} {alphaZF barE : Fin M → Fin K_I → ℝ}
    {a0 : Fin M → ℝ} {etaI0 : Fin M → Fin K_I → ℝ} {etaE0 : Fin M → Fin K_E → ℝ}
    {a : Fin M → ℝ} {etaI : Fin M → Fin K_I → ℝ} {etaE : Fin M → Fin K_E → ℝ}
    {ki : Fin K_I} (hRhoD : 0 ≤ rhoD) (hT : 0 < sinrTh)
    (hAlpha : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ alphaZF m ki')
    (hBarE : ∀ m : Fin M, 0 ≤ barE m ki) (ha : ∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1)
    (hEtaI : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ etaI m ki')
    (hEtaE : ∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE m ke)
    (hRep : sinrConstraintConvexRepaired rhoD sinrTh PsetI alphaZF barE
      a0 etaI0 etaE0 a etaI etaE ki) :
    sinrTh ≤ closedFormSINR rhoD PsetI alphaZF barE a etaI etaE ki := by
  rw [sinrConstraintConvexRepaired_iff] at hRep
  have hpc : pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a etaI ki ≤
      rhoD * ∑ ki' ∈ (PsetI ki).erase ki, (qTermLinearUpper alphaZF a0 etaI0 a etaI ki') ^ 2 := by
    rw [pilotContaminationSINRTerm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun ki' _ ↦ ?_
    rw [sinrNumerator_eq_rhoD_mul_qTerm_sq hRhoD]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (qTerm_nonneg a etaI fun m ↦ hAlpha m ki')
        (qTerm_le_qTermLinearUpper a0 etaI0 (fun m ↦ hAlpha m ki') (fun m ↦ (ha m).1)
          (fun m ↦ hEtaI m ki')) 2)
      hRhoD
  have htr := sinr_tangent_rhs_le alphaZF barE a0 etaI0 etaE0 a etaI etaE ki hRhoD hT hBarE
  have hPC_nn : 0 ≤ pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a etaI ki := by
    rw [pilotContaminationSINRTerm_apply]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_pos : 0 < pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a etaI ki +
      interferenceErrorSINRTerm rhoD barE a etaI etaE ki + 1 := by
    linarith [interferenceError_nonneg hRhoD hBarE ha hEtaI hEtaE]
  rw [closedFormSINR_apply, sinrNumerator_eq_rhoD_mul_qTerm_sq hRhoD, le_div_iff₀ hden_pos]
  exact (le_div_iff₀' hT).mp (by linarith)

/-- Tightness of `sinrConstraintConvexRepaired` at `(a0, etaI0, etaE0)` for arbitrary `PsetI`
whenever every AP is either silent `(0, 0)` or active with positive co-pilot power. -/
theorem sinrConstraintConvexRepaired_self_iff {M K_I K_E : ℕ} {rhoD sinrTh : ℝ}
    {PsetI : Fin K_I → Finset (Fin K_I)} {alphaZF barE : Fin M → Fin K_I → ℝ}
    {a0 : Fin M → ℝ} {etaI0 : Fin M → Fin K_I → ℝ} {etaE0 : Fin M → Fin K_E → ℝ}
    {ki : Fin K_I} (hRhoD : 0 ≤ rhoD) (hT : 0 < sinrTh)
    (hAlpha : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ alphaZF m ki')
    (hBarE : ∀ m : Fin M, 0 ≤ barE m ki) (ha0 : ∀ m : Fin M, a0 m ∈ Set.Icc (0 : ℝ) 1)
    (hEtaI0 : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ etaI0 m ki')
    (hEtaE0 : ∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE0 m ke)
    (hSelf : ∀ ki' ∈ (PsetI ki).erase ki, ∀ m : Fin M,
      (a0 m = 0 ∧ etaI0 m ki' = 0) ∨ (0 < a0 m ∧ 0 < etaI0 m ki')) :
    sinrConstraintConvexRepaired rhoD sinrTh PsetI alphaZF barE
        a0 etaI0 etaE0 a0 etaI0 etaE0 ki ↔
      sinrTh ≤ closedFormSINR rhoD PsetI alphaZF barE a0 etaI0 etaE0 ki := by
  refine ⟨sinrConstraintConvexRepaired_imp_closedFormSINR_ge
    hRhoD hT hAlpha hBarE ha0 hEtaI0 hEtaE0, fun hsinr ↦ ?_⟩
  have hPC_nn : 0 ≤ pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a0 etaI0 ki := by
    rw [pilotContaminationSINRTerm_apply]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_pos : 0 < pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a0 etaI0 ki +
      interferenceErrorSINRTerm rhoD barE a0 etaI0 etaE0 ki + 1 := by
    linarith [interferenceError_nonneg hRhoD hBarE ha0 hEtaI0 hEtaE0]
  rw [closedFormSINR_apply, sinrNumerator_eq_rhoD_mul_qTerm_sq hRhoD,
    le_div_iff₀ hden_pos] at hsinr
  have hdiv := (le_div_iff₀' hT).mpr hsinr
  rw [interferenceError_eq_omegaDiff] at hdiv
  have hpc_eq : rhoD * ∑ ki' ∈ (PsetI ki).erase ki,
        (qTermLinearUpper alphaZF a0 etaI0 a0 etaI0 ki') ^ 2 =
      pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a0 etaI0 ki := by
    rw [pilotContaminationSINRTerm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ki' hki' ↦ ?_
    rw [sinrNumerator_eq_rhoD_mul_qTerm_sq hRhoD, qTermLinearUpper_self (hSelf ki' hki')]
  have hom_mul := congrArg (rhoD * ·) (show
    (∑ m : Fin M, barE m ki * (a0 m + omegaDiff etaI0 etaE0 m) ^ 2) -
      (∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
        (2 * (a0 m - omegaDiff etaI0 etaE0 m) - (a0 m - omegaDiff etaI0 etaE0 m))) =
    4 * ∑ m : Fin M, a0 m * omegaDiff etaI0 etaE0 m * barE m ki by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [sinrConstraintConvexRepaired_iff]
  linarith [show (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
      (2 * qTerm alphaZF a0 etaI0 ki - qTerm alphaZF a0 etaI0 ki) =
    4 * (rhoD * qTerm alphaZF a0 etaI0 ki ^ 2 / sinrTh) by ring]

/-- Epigraph slack variant of the repaired convex SINR constraint for arbitrary pilot-sharing sets
`PsetI` using auxiliary variables $u_{k'_i}$ with restored squares $u_{k'_i}^2$. -/
def sinrConstraintConvexGeneral {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (u : Fin K_I → ℝ) (ki : Fin K_I) : Prop :=
  (∀ ki' ∈ (PsetI ki).erase ki, qTermLinearUpper alphaZF a0 etaI0 a etaI ki' ≤ u ki') ∧
    4 + 4 * rhoD * (∑ ki' ∈ (PsetI ki).erase ki, u ki' ^ 2) +
        rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
        4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
      (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
          (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
        rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
          (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m))

theorem sinrConstraintConvexGeneral_def {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ) :
    sinrConstraintConvexGeneral rhoD sinrTh PsetI alphaZF barE a0 etaI0 etaE0 =
      fun a etaI etaE u ki ↦
        (∀ ki' ∈ (PsetI ki).erase ki, qTermLinearUpper alphaZF a0 etaI0 a etaI ki' ≤ u ki') ∧
          4 + 4 * rhoD * (∑ ki' ∈ (PsetI ki).erase ki, u ki' ^ 2) +
              rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
              4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
            (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
                (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
              rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
                (2 * (a m - omegaDiff etaI etaE m) -
                  (a0 m - omegaDiff etaI0 etaE0 m)) := by rfl

@[simp]
theorem sinrConstraintConvexGeneral_iff {M K_I K_E : ℕ} (rhoD sinrTh : ℝ)
    (PsetI : Fin K_I → Finset (Fin K_I)) (alphaZF barE : Fin M → Fin K_I → ℝ)
    (a0 : Fin M → ℝ) (etaI0 : Fin M → Fin K_I → ℝ) (etaE0 : Fin M → Fin K_E → ℝ)
    (a : Fin M → ℝ) (etaI : Fin M → Fin K_I → ℝ) (etaE : Fin M → Fin K_E → ℝ)
    (u : Fin K_I → ℝ) (ki : Fin K_I) :
    sinrConstraintConvexGeneral rhoD sinrTh PsetI alphaZF barE
        a0 etaI0 etaE0 a etaI etaE u ki ↔
      (∀ ki' ∈ (PsetI ki).erase ki, qTermLinearUpper alphaZF a0 etaI0 a etaI ki' ≤ u ki') ∧
        4 + 4 * rhoD * (∑ ki' ∈ (PsetI ki).erase ki, u ki' ^ 2) +
            rhoD * (∑ m : Fin M, barE m ki * (a m + omegaDiff etaI etaE m) ^ 2) +
            4 * rhoD * (∑ m : Fin M, etaESum etaE m * barE m ki) ≤
          (4 * rhoD * qTerm alphaZF a0 etaI0 ki / sinrTh) *
              (2 * qTerm alphaZF a etaI ki - qTerm alphaZF a0 etaI0 ki) +
            rhoD * ∑ m : Fin M, barE m ki * (a0 m - omegaDiff etaI0 etaE0 m) *
              (2 * (a m - omegaDiff etaI etaE m) - (a0 m - omegaDiff etaI0 etaE0 m)) := by rfl

/-- Soundness of `sinrConstraintConvexGeneral` for arbitrary pilot-sharing sets `PsetI` and
arbitrary expansion points `(a0, etaI0, etaE0)`. -/
theorem sinrConstraintConvexGeneral_imp_closedFormSINR_ge {M K_I K_E : ℕ} {rhoD sinrTh : ℝ}
    {PsetI : Fin K_I → Finset (Fin K_I)} {alphaZF barE : Fin M → Fin K_I → ℝ}
    {a0 : Fin M → ℝ} {etaI0 : Fin M → Fin K_I → ℝ} {etaE0 : Fin M → Fin K_E → ℝ}
    {a : Fin M → ℝ} {etaI : Fin M → Fin K_I → ℝ} {etaE : Fin M → Fin K_E → ℝ}
    {u : Fin K_I → ℝ} {ki : Fin K_I} (hRhoD : 0 ≤ rhoD) (hT : 0 < sinrTh)
    (hAlpha : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ alphaZF m ki')
    (hBarE : ∀ m : Fin M, 0 ≤ barE m ki) (ha : ∀ m : Fin M, a m ∈ Set.Icc (0 : ℝ) 1)
    (hEtaI : ∀ m : Fin M, ∀ ki' : Fin K_I, 0 ≤ etaI m ki')
    (hEtaE : ∀ m : Fin M, ∀ ke : Fin K_E, 0 ≤ etaE m ke)
    (hGen : sinrConstraintConvexGeneral rhoD sinrTh PsetI alphaZF barE
      a0 etaI0 etaE0 a etaI etaE u ki) :
    sinrTh ≤ closedFormSINR rhoD PsetI alphaZF barE a etaI etaE ki := by
  obtain ⟨hu, h47⟩ := (sinrConstraintConvexGeneral_iff rhoD sinrTh PsetI alphaZF barE
    a0 etaI0 etaE0 a etaI etaE u ki).mp hGen
  have hpc : pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a etaI ki ≤
      rhoD * ∑ ki' ∈ (PsetI ki).erase ki, u ki' ^ 2 := by
    rw [pilotContaminationSINRTerm_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun ki' hki' ↦ ?_
    rw [sinrNumerator_eq_rhoD_mul_qTerm_sq hRhoD]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (qTerm_nonneg a etaI fun m ↦ hAlpha m ki')
        ((qTerm_le_qTermLinearUpper a0 etaI0 (fun m ↦ hAlpha m ki') (fun m ↦ (ha m).1)
          (fun m ↦ hEtaI m ki')).trans (hu ki' hki')) 2)
      hRhoD
  have htr := sinr_tangent_rhs_le alphaZF barE a0 etaI0 etaE0 a etaI etaE ki hRhoD hT hBarE
  have hPC_nn : 0 ≤ pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a etaI ki := by
    rw [pilotContaminationSINRTerm_apply]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden_pos : 0 < pilotContaminationSINRTerm rhoD (PsetI ki) alphaZF a etaI ki +
      interferenceErrorSINRTerm rhoD barE a etaI etaE ki + 1 := by
    linarith [interferenceError_nonneg hRhoD hBarE ha hEtaI hEtaE]
  rw [closedFormSINR_apply, sinrNumerator_eq_rhoD_mul_qTerm_sq hRhoD, le_div_iff₀ hden_pos]
  exact (le_div_iff₀' hT).mp (by linarith)

end Papers.arxiv_2602_20983
