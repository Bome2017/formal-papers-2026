/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rahimi Baghbadorani, Peyman Mohajerin
   Esfahani, Sergio Grammatico, "A Hybrid Algorithm for Monotone Variational Inequalities",
   arXiv:2604.03658 (v1), https://arxiv.org/abs/2604.03658. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03658.Defs

/-!
# Adaptive Step-Size Rules, Variable-Momentum Step Inequality, and Switching Algorithms

Adaptive golden-ratio step-size rules, Malitsky's positive step-size lower bound, the switching
dissipation functionals, the main one-step descent inequality for variable-momentum adaptive
golden-ratio iterations, and the formal models and invariants of Algorithms 1 and 2.

## Main declarations

- **Golden ratio and adaptive step-size rule**: `goldenRatio`, `goldenRatio_def`,
  `one_lt_goldenRatio`, `goldenRatio_sq`, `one_le_inv_add_inv_sq_of_le_goldenRatio`,
  `adaptiveStepSize`, `adaptiveStepSize_def`, `adaptiveStepSize_of_eq`, `adaptiveStepSize_of_ne`,
  `adaptiveStepSize_pos`, `adaptiveStepSize_le_rho_mul`, `adaptiveStepSize_le_lamBar`,
  `four_mul_sq_adaptiveStepSize_norm_sub_le`, `two_mul_inner_sub_le_half_theta_norm_sq`,
  `lamLowerBound`, `lamLowerBound_def`, `lamLowerBound_pos`, `adaptiveStepSize_seq_bounds`.
- **Switching functionals and golden-ratio dissipation**: `alg2Term13`, `alg2Term13_def`,
  `alg2Term13_apply`, `alg2Term12`, `alg2Term12_def`, `alg2Term12_apply`,
  `alg2Term12_eq_add_alg2Term13`, `alg2Term13_le_neg_theta_norm_sq`, `alg2Term13_nonpos`.
- **Variable-momentum adaptive golden-ratio inequality**: `variableMomentum_agraal_step_ineq`,
  `variableMomentum_agraal_step_ineq_expanded`.
- **Algorithm 1 (residual-based switching)**: `ResidualSwitchState`, `alg1Init`, `alg1Init_def`,
  `alg1UseMomentum`, `alg1UseMomentum_eq_true_iff`, `alg1Step`, `alg1Step_def`, `alg1Orbit`,
  `alg1Orbit_def`, `alg1Orbit_zero`, `alg1Orbit_succ`, `alg1Orbit_lamPrev_pos`,
  `alg1Orbit_thetaPrev_pos`, `alg1Orbit_kBar_pos`, `alg1Orbit_xCurr_mem_effectiveDom`,
  `alg1Orbit_momentum_step_ineq`, `alg1Orbit_lam_bounds`.
- **Algorithm 2 (dissipation-based switching)**: `MomentumSwitchState`, `alg2Init`,
  `alg2Init_def`, `alg2ResetCondition`, `alg2ResetCondition_eq_true_iff`, `alg2OuterStep`,
  `alg2OuterStep_def`, `alg2AcceptedStep`, `alg2AcceptedStep_def`, `alg2AcceptedPhi`,
  `alg2AcceptedPhi_def`, `alg2AcceptedOrbit`, `alg2AcceptedOrbit_def`, `alg2AcceptedOrbit_zero`,
  `alg2AcceptedOrbit_succ`, `alg2AcceptedStep_eq_outerStep_or_twice`, `alg2AcceptedStep_fields`,
  `alg2AcceptedOrbit_evalCount_bounds`, `alg2AcceptedOrbit_evalCount_eq_of_no_reset`,
  `alg2AcceptedOrbit_invariants`, `alg2AcceptedOrbit_step_ineq`, `alg2AcceptedOrbit_lam_bounds`.

## Source correspondence

Read against `main.tex` (`arXiv:2604.03658v1`):

- Introduction and adaptive step-size rule (lines 181–205, 228, 365–372, Appendix line 883):
  `goldenRatio`, `adaptiveStepSize`, `four_mul_sq_adaptiveStepSize_norm_sub_le`, Eq. (12)
  (`two_mul_inner_sub_le_half_theta_norm_sq`), and Malitsky's step-size lower bound
  (`lamLowerBound`, `adaptiveStepSize_seq_bounds`).
- Theorem 2.1 and Eq. (4) (Section II, lines 302–384): `variableMomentum_agraal_step_ineq`,
  `variableMomentum_agraal_step_ineq_expanded`.
- Algorithm 1 (lines 197–218): `ResidualSwitchState`, `alg1Init`, `alg1Step`, `alg1Orbit`,
  `alg1Orbit_momentum_step_ineq`, `alg1Orbit_lam_bounds`.
- Algorithm 2, Eq. (13), Eq. (14), and evaluation count bound (lines 221–255, 456–470, 521, 593):
  `alg2Term12`, `alg2Term13`, `alg2Term12_eq_add_alg2Term13`, `alg2Term13_le_neg_theta_norm_sq`,
  `alg2Term13_nonpos`, `MomentumSwitchState`, `alg2Init`, `alg2OuterStep`, `alg2AcceptedStep`,
  `alg2AcceptedOrbit`, `alg2AcceptedStep_eq_outerStep_or_twice`,
  `alg2AcceptedOrbit_evalCount_bounds`, `alg2AcceptedOrbit_invariants`,
  `alg2AcceptedOrbit_step_ineq`, `alg2AcceptedOrbit_lam_bounds`.

## Formalization notes

- In Algorithm 1 (line 201), $\bar{x}^0$ is not explicitly listed in `REQUIRE` though used at
  $k = 1$ in line 207, and line 216 writes $J_{k+1} = x^k - \mathrm{prox}_g(x^k - F(x^k))$
  without norm bars at $x^k$ while line 403 defines the scalar residual norm
  $J_k = \|x^k - \mathrm{prox}_g(x^k - F(x^k))\|$; `alg1Init` and `alg1Step` take an explicit
  initial `xBar0` and track the scalar `proxResidualNorm F g 1 xCurr`.
- In Algorithm 2 (line 225), `REQUIRE` writes $\phi_0 = \bar{\phi}$ while the loop starts at
  $k = 1$ using $\phi_k$ on line 230, and $\bar{x}^0$ is omitted from `REQUIRE`; in lines 241–246,
  the pseudocode overwrites indices in-place during restart while lines 457 and 593 clarify that
  the tentative iterate is discarded and recomputed with $\phi_k = \alpha$ (`alg2OuterStep` and
  `alg2AcceptedStep`).
- In Theorem 2.1 (lines 302–312), local Lipschitz continuity of $F$ is stated in the theorem
  header, while the one-step inequality Eq. (4) requires only the adaptive step-size bound
  Eq. (12) and monotonicity of $F$ on `effectiveDom g`.
-/

@[expose] public section

open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2604_03658

open VariationalAnalysis

/-! ### 1. Golden ratio and adaptive step-size rule -/

section GoldenRatioAndStepSize

/-- The golden ratio $\varphi = \frac{1 + \sqrt{5}}{2}$. -/
noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Definitional unfolding of `goldenRatio`. -/
theorem goldenRatio_def : goldenRatio = (1 + Real.sqrt 5) / 2 := rfl

/-- The golden ratio satisfies $1 < \varphi$. -/
theorem one_lt_goldenRatio : 1 < goldenRatio := by
  rw [goldenRatio_def]
  have hsqrt : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- The quadratic identity $\varphi^2 = \varphi + 1$ satisfied by `goldenRatio`. -/
theorem goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  rw [goldenRatio_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linarith [show ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 by ring]

/-- For $1 < \alpha \le \varphi$, the step-size growth factor satisfies
$1 \le \frac{1}{\alpha} + \frac{1}{\alpha^2}$. -/
theorem one_le_inv_add_inv_sq_of_le_goldenRatio {α : ℝ} (h1 : 1 < α) (h2 : α ≤ goldenRatio) :
    1 ≤ 1 / α + 1 / α ^ 2 := by
  have hα_pos : 0 < α := zero_lt_one.trans h1
  have hφ_pos : 0 < goldenRatio := zero_lt_one.trans one_lt_goldenRatio
  have hinv1 : 1 / goldenRatio ≤ 1 / α := one_div_le_one_div_of_le hα_pos h2
  have hinv2 : 1 / goldenRatio ^ 2 ≤ 1 / α ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hα_pos) (pow_le_pow_left₀ hα_pos.le h2 2)
  have hid : 1 / goldenRatio + 1 / goldenRatio ^ 2 = 1 := by
    field_simp [hφ_pos.ne']; linarith [goldenRatio_sq]
  linarith

/-- Adaptive golden-ratio step size with division-by-zero guard at $F(x^{\mathrm{curr}}) =
F(x^{\mathrm{prev}})$. -/
noncomputable def adaptiveStepSize {V : Type*} [NormedAddCommGroup V] (F : V → V)
    (phi thetaPrev lamPrev lamBar : ℝ) (xPrev xCurr : V) : ℝ := by
  classical
  exact if F xCurr = F xPrev then min ((1 / phi + 1 / phi ^ 2) * lamPrev) lamBar
  else min ((1 / phi + 1 / phi ^ 2) * lamPrev)
    (min ((phi * thetaPrev / (4 * lamPrev)) * (‖xCurr - xPrev‖ ^ 2 / ‖F xCurr - F xPrev‖ ^ 2))
      lamBar)

/-- Definitional unfolding of `adaptiveStepSize`. -/
theorem adaptiveStepSize_def {V : Type*} [NormedAddCommGroup V] (F : V → V)
    (phi thetaPrev lamPrev lamBar : ℝ) (xPrev xCurr : V) :
    adaptiveStepSize F phi thetaPrev lamPrev lamBar xPrev xCurr = by
      classical
      exact if F xCurr = F xPrev then min ((1 / phi + 1 / phi ^ 2) * lamPrev) lamBar
      else min ((1 / phi + 1 / phi ^ 2) * lamPrev)
        (min ((phi * thetaPrev / (4 * lamPrev)) * (‖xCurr - xPrev‖ ^ 2 / ‖F xCurr - F xPrev‖ ^ 2))
          lamBar) := rfl

/-- Evaluation of `adaptiveStepSize` when $F(x^{\mathrm{curr}}) = F(x^{\mathrm{prev}})$. -/
@[simp] theorem adaptiveStepSize_of_eq {V : Type*} [NormedAddCommGroup V] {F : V → V}
    (phi thetaPrev lamPrev lamBar : ℝ) {xPrev xCurr : V} (h : F xCurr = F xPrev) :
    adaptiveStepSize F phi thetaPrev lamPrev lamBar xPrev xCurr =
      min ((1 / phi + 1 / phi ^ 2) * lamPrev) lamBar := by
  classical
  simp [adaptiveStepSize_def, h]

/-- Evaluation of `adaptiveStepSize` when $F(x^{\mathrm{curr}}) \neq F(x^{\mathrm{prev}})$. -/
@[simp] theorem adaptiveStepSize_of_ne {V : Type*} [NormedAddCommGroup V] {F : V → V}
    (phi thetaPrev lamPrev lamBar : ℝ) {xPrev xCurr : V} (h : F xCurr ≠ F xPrev) :
    adaptiveStepSize F phi thetaPrev lamPrev lamBar xPrev xCurr =
      min ((1 / phi + 1 / phi ^ 2) * lamPrev)
        (min ((phi * thetaPrev / (4 * lamPrev)) *
          (‖xCurr - xPrev‖ ^ 2 / ‖F xCurr - F xPrev‖ ^ 2)) lamBar) := by
  classical
  simp [adaptiveStepSize_def, h]

/-- Positivity of `adaptiveStepSize` whenever $\phi > 0$, $\theta_{\mathrm{prev}} > 0$,
$\lambda_{\mathrm{prev}} > 0$, and $\bar{\lambda} > 0$. -/
theorem adaptiveStepSize_pos {V : Type*} [NormedAddCommGroup V] (F : V → V)
    {phi thetaPrev lamPrev lamBar : ℝ} (hphi : 0 < phi) (htheta : 0 < thetaPrev)
    (hlam : 0 < lamPrev) (hlamBar : 0 < lamBar) (xPrev xCurr : V) :
    0 < adaptiveStepSize F phi thetaPrev lamPrev lamBar xPrev xCurr := by
  have hrho : 0 < (1 / phi + 1 / phi ^ 2) * lamPrev := by positivity
  by_cases hF : F xCurr = F xPrev
  · rw [adaptiveStepSize_of_eq _ _ _ _ hF]; exact lt_min hrho hlamBar
  · rw [adaptiveStepSize_of_ne _ _ _ _ hF]
    have hdx_pos : 0 < ‖xCurr - xPrev‖ := norm_sub_pos_iff.mpr fun h ↦ hF (congrArg F h)
    have hdF_pos : 0 < ‖F xCurr - F xPrev‖ := norm_sub_pos_iff.mpr hF
    exact lt_min hrho (lt_min (by positivity) hlamBar)

/-- Upper bound `adaptiveStepSize ... ≤ (1 / phi + 1 / phi ^ 2) * lamPrev`. -/
theorem adaptiveStepSize_le_rho_mul {V : Type*} [NormedAddCommGroup V] (F : V → V)
    (phi thetaPrev lamPrev lamBar : ℝ) (xPrev xCurr : V) :
    adaptiveStepSize F phi thetaPrev lamPrev lamBar xPrev xCurr ≤
      (1 / phi + 1 / phi ^ 2) * lamPrev := by
  by_cases hF : F xCurr = F xPrev
  · rw [adaptiveStepSize_of_eq _ _ _ _ hF]; exact min_le_left _ _
  · rw [adaptiveStepSize_of_ne _ _ _ _ hF]; exact min_le_left _ _

/-- Upper bound `adaptiveStepSize ... ≤ lamBar`. -/
theorem adaptiveStepSize_le_lamBar {V : Type*} [NormedAddCommGroup V] (F : V → V)
    (phi thetaPrev lamPrev lamBar : ℝ) (xPrev xCurr : V) :
    adaptiveStepSize F phi thetaPrev lamPrev lamBar xPrev xCurr ≤ lamBar := by
  by_cases hF : F xCurr = F xPrev
  · rw [adaptiveStepSize_of_eq _ _ _ _ hF]; exact min_le_right _ _
  · rw [adaptiveStepSize_of_ne _ _ _ _ hF]; exact (min_le_right _ _).trans (min_le_right _ _)

/-- Fundamental quadratic adaptive step-size bound:
$4 \lambda^2 \|F(x^{\mathrm{curr}}) - F(x^{\mathrm{prev}})\|^2 \le
\theta \theta_{\mathrm{prev}} \|x^{\mathrm{curr}} - x^{\mathrm{prev}}\|^2$. -/
theorem four_mul_sq_adaptiveStepSize_norm_sub_le {V : Type*} [NormedAddCommGroup V] (F : V → V)
    {phi thetaPrev lamPrev lamBar : ℝ} (hphi : 0 < phi) (htheta : 0 ≤ thetaPrev)
    (hlam : 0 < lamPrev) (hlamBar : 0 < lamBar) (xPrev xCurr : V) :
    let lam := adaptiveStepSize F phi thetaPrev lamPrev lamBar xPrev xCurr
    let theta := phi * lam / lamPrev
    4 * lam ^ 2 * ‖F xCurr - F xPrev‖ ^ 2 ≤ theta * thetaPrev * ‖xCurr - xPrev‖ ^ 2 := by
  intro lam theta
  have hrho_nonneg : 0 ≤ (1 / phi + 1 / phi ^ 2) * lamPrev := by positivity
  by_cases hF : F xCurr = F xPrev
  · have hlam_nonneg : 0 ≤ lam := by
      dsimp only [lam]; rw [adaptiveStepSize_of_eq _ _ _ _ hF]; exact le_min hrho_nonneg hlamBar.le
    have htheta_nonneg : 0 ≤ theta := by dsimp only [theta]; positivity
    rw [hF, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  · have hlam_nonneg : 0 ≤ lam := by
      dsimp only [lam]; rw [adaptiveStepSize_of_ne _ _ _ _ hF]
      exact le_min hrho_nonneg (le_min (by positivity) hlamBar.le)
    have hlam_le : lam ≤ (phi * thetaPrev / (4 * lamPrev)) *
        (‖xCurr - xPrev‖ ^ 2 / ‖F xCurr - F xPrev‖ ^ 2) := by
      dsimp only [lam]; rw [adaptiveStepSize_of_ne _ _ _ _ hF]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hdF_ne : ‖F xCurr - F xPrev‖ ≠ 0 := (norm_sub_pos_iff.mpr hF).ne'
    have hdF_pos : 0 < ‖F xCurr - F xPrev‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hF)
    have hmul : 4 * lam * ‖F xCurr - F xPrev‖ ^ 2 ≤
        (phi * thetaPrev / lamPrev) * ‖xCurr - xPrev‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hlam_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hdF_pos.le)
      have heq : (phi * thetaPrev / (4 * lamPrev)) *
          (‖xCurr - xPrev‖ ^ 2 / ‖F xCurr - F xPrev‖ ^ 2) * (4 * ‖F xCurr - F xPrev‖ ^ 2) =
          (phi * thetaPrev / lamPrev) * ‖xCurr - xPrev‖ ^ 2 := by field_simp [hlam.ne', hdF_ne]
      linarith
    have h2 := mul_le_mul_of_nonneg_left hmul hlam_nonneg
    have htheta_eq : lam * ((phi * thetaPrev / lamPrev) * ‖xCurr - xPrev‖ ^ 2) =
        theta * thetaPrev * ‖xCurr - xPrev‖ ^ 2 := by dsimp only [theta]; ring
    linarith [show 4 * lam ^ 2 * ‖F xCurr - F xPrev‖ ^ 2 =
      lam * (4 * lam * ‖F xCurr - F xPrev‖ ^ 2) by ring]

/-- Cauchy–Schwarz and AM–GM step-size upper bound for the operator difference inner product. -/
theorem two_mul_inner_sub_le_half_theta_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : V → V} {lam theta thetaPrev : ℝ} {xPrev xCurr : V}
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hthetaPrev : 0 ≤ thetaPrev)
    (hstep : 4 * lam ^ 2 * ‖F xCurr - F xPrev‖ ^ 2 ≤ theta * thetaPrev * ‖xCurr - xPrev‖ ^ 2)
    (xNext : V) :
    2 * lam * ⟪F xCurr - F xPrev, xCurr - xNext⟫_ℝ ≤
      (theta / 2) * ‖xNext - xCurr‖ ^ 2 + (thetaPrev / 2) * ‖xCurr - xPrev‖ ^ 2 := by
  have hcs : 2 * lam * ⟪F xCurr - F xPrev, xCurr - xNext⟫_ℝ ≤
      2 * lam * ‖F xCurr - F xPrev‖ * ‖xNext - xCurr‖ := by
    rw [norm_sub_rev xNext xCurr, mul_assoc (2 * lam)]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm (F xCurr - F xPrev) (xCurr - xNext))
      (by positivity)
  set a : ℝ := 2 * lam * ‖F xCurr - F xPrev‖
  set b : ℝ := ‖xNext - xCurr‖
  set c : ℝ := ‖xCurr - xPrev‖
  have ha_sq : a ^ 2 ≤ theta * thetaPrev * c ^ 2 := by
    dsimp only [a, c]
    linarith [show (2 * lam * ‖F xCurr - F xPrev‖) ^ 2 =
      4 * lam ^ 2 * ‖F xCurr - F xPrev‖ ^ 2 by ring]
  have hprod_sq : (2 * (a * b)) ^ 2 ≤ (theta * b ^ 2 + thetaPrev * c ^ 2) ^ 2 := by
    have hmul : (a * b) ^ 2 ≤ (theta * b ^ 2) * (thetaPrev * c ^ 2) := by
      calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
        _ ≤ (theta * thetaPrev * c ^ 2) * b ^ 2 := mul_le_mul_of_nonneg_right ha_sq (sq_nonneg b)
        _ = (theta * b ^ 2) * (thetaPrev * c ^ 2) := by ring
    have hamgm : 4 * ((theta * b ^ 2) * (thetaPrev * c ^ 2)) ≤
        (theta * b ^ 2 + thetaPrev * c ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (theta * b ^ 2 - thetaPrev * c ^ 2)]
    linarith [show (2 * (a * b)) ^ 2 = 4 * (a * b) ^ 2 by ring]
  have hrhs_nonneg : 0 ≤ theta * b ^ 2 + thetaPrev * c ^ 2 :=
    add_nonneg (mul_nonneg htheta.le (sq_nonneg b)) (mul_nonneg hthetaPrev (sq_nonneg c))
  have h2ab : 2 * (a * b) ≤ theta * b ^ 2 + thetaPrev * c ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ a by dsimp only [a]; positivity) (norm_nonneg (xNext - xCurr))]
  linarith

/-- Uniform lower-bound constant for adaptive golden-ratio step sizes under Lipschitz bound `L`. -/
noncomputable def lamLowerBound (alpha theta0 lam0 lamBar L : ℝ) : ℝ :=
  min (min lam0 lamBar)
    (min (alpha * theta0 / (4 * lam0 * L ^ 2)) (alpha ^ 2 / (4 * max lam0 lamBar * L ^ 2)))

/-- Definitional unfolding of `lamLowerBound`. -/
theorem lamLowerBound_def (alpha theta0 lam0 lamBar L : ℝ) :
    lamLowerBound alpha theta0 lam0 lamBar L = min (min lam0 lamBar)
      (min (alpha * theta0 / (4 * lam0 * L ^ 2)) (alpha ^ 2 / (4 * max lam0 lamBar * L ^ 2))) := rfl

/-- Positivity of `lamLowerBound` when all parameters are positive. -/
theorem lamLowerBound_pos {alpha theta0 lam0 lamBar L : ℝ} (halpha : 0 < alpha)
    (htheta0 : 0 < theta0) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (hL : 0 < L) :
    0 < lamLowerBound alpha theta0 lam0 lamBar L := by
  rw [lamLowerBound_def]; have hmax : 0 < max lam0 lamBar := lt_max_of_lt_left hlam0
  exact lt_min (lt_min hlam0 hlamBar) (lt_min (by positivity) (by positivity))

/-- **Malitsky's step-size lower and upper bounds**: for any adaptive step-size sequence with
$1 < \alpha \le \varphi$ and Lipschitz constant $L > 0$, both $\lambda_k$ and $\theta_k$ remain
uniformly bounded away from $0$ and uniformly bounded above. -/
theorem adaptiveStepSize_seq_bounds {V : Type*} [NormedAddCommGroup V] (F : V → V)
    (x : ℕ → V) (lam theta : ℕ → ℝ) {alpha lamBar L : ℝ}
    (hlam0 : 0 < lam 0) (htheta0 : 0 < theta 0) (hlamBar : 0 < lamBar)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ goldenRatio)
    (hlam_rec : ∀ k, 1 ≤ k →
      lam k = adaptiveStepSize F alpha (theta (k - 1)) (lam (k - 1)) lamBar (x (k - 1)) (x k))
    (htheta_rec : ∀ k, 1 ≤ k → theta k = alpha * lam k / lam (k - 1))
    (hL : 0 < L) (hlip : ∀ k, 1 ≤ k → ‖F (x k) - F (x (k - 1))‖ ≤ L * ‖x k - x (k - 1)‖) :
    (∀ k : ℕ, lamLowerBound alpha (theta 0) (lam 0) lamBar L ≤ lam k) ∧
      (∀ k : ℕ, 1 ≤ k → lam k ≤ lamBar) ∧ (∀ k : ℕ, lam k ≤ max (lam 0) lamBar) ∧
      (∀ k : ℕ, 1 ≤ k →
        alpha * lamLowerBound alpha (theta 0) (lam 0) lamBar L / max (lam 0) lamBar ≤ theta k) ∧
      (∀ k : ℕ, 1 ≤ k → theta k ≤ 1 + 1 / alpha) := by
  have halpha_pos : 0 < alpha := zero_lt_one.trans halpha1
  have hrho_ge_one : 1 ≤ 1 / alpha + 1 / alpha ^ 2 :=
    one_le_inv_add_inv_sq_of_le_goldenRatio halpha1 halpha2
  have hpos : ∀ k : ℕ, 0 < lam k ∧ 0 < theta k := by
    intro k; induction k with
    | zero => exact ⟨hlam0, htheta0⟩
    | succ k ih =>
      have hlk : 0 < lam (k + 1) := by
        rw [hlam_rec (k + 1) (Nat.le_add_left 1 k)]
        exact adaptiveStepSize_pos F halpha_pos ih.2 ih.1 hlamBar _ _
      exact ⟨hlk, by
        rw [htheta_rec (k + 1) (Nat.le_add_left 1 k), Nat.add_sub_cancel]
        exact div_pos (mul_pos halpha_pos hlk) ih.1⟩
  have hlam_le_bar : ∀ k : ℕ, 1 ≤ k → lam k ≤ lamBar := fun k hk ↦ by
    rw [hlam_rec k hk]; exact adaptiveStepSize_le_lamBar _ _ _ _ _ _ _
  have hlam_le_max : ∀ k : ℕ, lam k ≤ max (lam 0) lamBar := fun k ↦ match k with
    | 0 => le_max_left _ _
    | k + 1 => (hlam_le_bar (k + 1) (Nat.le_add_left 1 k)).trans (le_max_right _ _)
  set M : ℝ := lamLowerBound alpha (theta 0) (lam 0) lamBar L
  have hM_le_lam0 : M ≤ lam 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hM_le_lamBar : M ≤ lamBar := (min_le_left _ _).trans (min_le_right _ _)
  have hM_le_init : M ≤ alpha * theta 0 / (4 * lam 0 * L ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hM_le_step : M ≤ alpha ^ 2 / (4 * max (lam 0) lamBar * L ^ 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlam_ge : ∀ k : ℕ, M ≤ lam k := by
    intro k; induction k with
    | zero => exact hM_le_lam0
    | succ k ih =>
      rw [hlam_rec (k + 1) (Nat.le_add_left 1 k), Nat.add_sub_cancel]
      have hrho_ge : M ≤ (1 / alpha + 1 / alpha ^ 2) * lam k :=
        ih.trans (le_mul_of_one_le_left (hpos k).1.le hrho_ge_one)
      by_cases hF : F (x (k + 1)) = F (x k)
      · rw [adaptiveStepSize_of_eq _ _ _ _ hF]; exact le_min hrho_ge hM_le_lamBar
      · rw [adaptiveStepSize_of_ne _ _ _ _ hF]
        have hdF_pos : 0 < ‖F (x (k + 1)) - F (x k)‖ := norm_sub_pos_iff.mpr hF
        have hlip_k := hlip (k + 1) (Nat.le_add_left 1 k); simp only [Nat.add_sub_cancel] at hlip_k
        have hsq_le : ‖F (x (k + 1)) - F (x k)‖ ^ 2 ≤ L ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ hdF_pos.le hlip_k 2
        have hratio : 1 / L ^ 2 ≤ ‖x (k + 1) - x k‖ ^ 2 / ‖F (x (k + 1)) - F (x k)‖ ^ 2 := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hL) (sq_pos_of_pos hdF_pos), one_mul]; linarith
        have hmid : alpha * theta k / (4 * lam k * L ^ 2) ≤ (alpha * theta k / (4 * lam k)) *
            (‖x (k + 1) - x k‖ ^ 2 / ‖F (x (k + 1)) - F (x k)‖ ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left hratio (show 0 ≤ alpha * theta k / (4 * lam k) from
            div_nonneg (mul_nonneg halpha_pos.le (hpos k).2.le) (by linarith [(hpos k).1]))
          rwa [show (alpha * theta k / (4 * lam k)) * (1 / L ^ 2) =
            alpha * theta k / (4 * lam k * L ^ 2) by ring] at hmul
        have hM_mid : M ≤ alpha * theta k / (4 * lam k * L ^ 2) := by
          cases k with
          | zero => exact hM_le_init
          | succ m =>
            have htm := htheta_rec (m + 1) (Nat.le_add_left 1 m)
            simp only [Nat.add_sub_cancel] at htm
            have heq : alpha * theta (m + 1) / (4 * lam (m + 1) * L ^ 2) =
                alpha ^ 2 / (4 * lam m * L ^ 2) := by
              rw [htm]; field_simp [(hpos m).1.ne', (hpos (m + 1)).1.ne', hL.ne']
            rw [heq]
            exact hM_le_step.trans (div_le_div_of_nonneg_left (sq_nonneg alpha)
              (mul_pos (mul_pos (by norm_num) (hpos m).1) (sq_pos_of_pos hL))
              (by have := hlam_le_max m; nlinarith [sq_pos_of_pos hL]))
        exact le_min hrho_ge (le_min (hM_mid.trans hmid) hM_le_lamBar)
  refine ⟨hlam_ge, hlam_le_bar, hlam_le_max, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [htheta_rec k hk]; have hlp : 0 < lam (k - 1) := (hpos (k - 1)).1
    have hM_pos : 0 < M := lamLowerBound_pos halpha_pos htheta0 hlam0 hlamBar hL
    have h1 := div_le_div_of_nonneg_left
      (mul_nonneg halpha_pos.le hM_pos.le) hlp (hlam_le_max (k - 1))
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hlam_ge k) halpha_pos.le) hlp.le)
  · rw [htheta_rec k hk]; have hlp : 0 < lam (k - 1) := (hpos (k - 1)).1
    have hrho := (hlam_rec k hk) ▸ adaptiveStepSize_le_rho_mul F alpha (theta (k - 1))
      (lam (k - 1)) lamBar (x (k - 1)) (x k)
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrho halpha_pos.le) hlp.le
    rwa [show alpha * ((1 / alpha + 1 / alpha ^ 2) * lam (k - 1)) / lam (k - 1) = 1 + 1 / alpha by
      field_simp [halpha_pos.ne', hlp.ne']] at hdiv

end GoldenRatioAndStepSize

/-! ### 2. Switching quantities and golden-ratio dissipation -/

section SwitchingTerms

variable {V : Type*} [NormedAddCommGroup V]

/-- Three-term dissipation expression used in Algorithm 2's switching test. -/
noncomputable def alg2Term13 (lamPrev lamCurr thetaCurr phiCurr phiNext : ℝ)
    (xCurr xNext xBarCurr : V) : ℝ :=
  -(lamCurr * phiCurr / lamPrev) * ‖xCurr - xBarCurr‖ ^ 2 +
    (lamCurr * phiCurr / lamPrev - 1 - 1 / phiNext) * ‖xNext - xBarCurr‖ ^ 2 -
    (lamCurr * phiCurr / lamPrev - thetaCurr) * ‖xNext - xCurr‖ ^ 2

/-- Definitional unfolding of `alg2Term13`. -/
theorem alg2Term13_def (lamPrev lamCurr thetaCurr phiCurr phiNext : ℝ)
    (xCurr xNext xBarCurr : V) :
    alg2Term13 lamPrev lamCurr thetaCurr phiCurr phiNext xCurr xNext xBarCurr =
      -(lamCurr * phiCurr / lamPrev) * ‖xCurr - xBarCurr‖ ^ 2 +
        (lamCurr * phiCurr / lamPrev - 1 - 1 / phiNext) * ‖xNext - xBarCurr‖ ^ 2 -
        (lamCurr * phiCurr / lamPrev - thetaCurr) * ‖xNext - xCurr‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `alg2Term13`. -/
@[grind =] theorem alg2Term13_apply (lamPrev lamCurr thetaCurr phiCurr phiNext : ℝ)
    (xCurr xNext xBarCurr : V) :
    alg2Term13 lamPrev lamCurr thetaCurr phiCurr phiNext xCurr xNext xBarCurr =
      -(lamCurr * phiCurr / lamPrev) * ‖xCurr - xBarCurr‖ ^ 2 +
        (lamCurr * phiCurr / lamPrev - 1 - 1 / phiNext) * ‖xNext - xBarCurr‖ ^ 2 -
        (lamCurr * phiCurr / lamPrev - thetaCurr) * ‖xNext - xCurr‖ ^ 2 := rfl

/-- Five-term telescoping expression used in Algorithm 2's large-momentum test. -/
noncomputable def alg2Term12 (lamPrev lamCurr thetaPrev thetaCurr phiCurr phiNext : ℝ)
    (xPrev xCurr xNext xBarCurr : V) : ℝ :=
  (thetaPrev / 2) * ‖xCurr - xPrev‖ ^ 2 -
    (lamCurr * phiCurr / lamPrev) * ‖xCurr - xBarCurr‖ ^ 2 +
    (lamCurr * phiCurr / lamPrev - 1 - 1 / phiNext) * ‖xNext - xBarCurr‖ ^ 2 -
    (lamCurr * phiCurr / lamPrev - thetaCurr) * ‖xNext - xCurr‖ ^ 2 -
    (thetaCurr / 2) * ‖xNext - xCurr‖ ^ 2

/-- Definitional unfolding of `alg2Term12`. -/
theorem alg2Term12_def (lamPrev lamCurr thetaPrev thetaCurr phiCurr phiNext : ℝ)
    (xPrev xCurr xNext xBarCurr : V) :
    alg2Term12 lamPrev lamCurr thetaPrev thetaCurr phiCurr phiNext xPrev xCurr xNext xBarCurr =
      (thetaPrev / 2) * ‖xCurr - xPrev‖ ^ 2 -
        (lamCurr * phiCurr / lamPrev) * ‖xCurr - xBarCurr‖ ^ 2 +
        (lamCurr * phiCurr / lamPrev - 1 - 1 / phiNext) * ‖xNext - xBarCurr‖ ^ 2 -
        (lamCurr * phiCurr / lamPrev - thetaCurr) * ‖xNext - xCurr‖ ^ 2 -
        (thetaCurr / 2) * ‖xNext - xCurr‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `alg2Term12`. -/
@[grind =] theorem alg2Term12_apply (lamPrev lamCurr thetaPrev thetaCurr phiCurr phiNext : ℝ)
    (xPrev xCurr xNext xBarCurr : V) :
    alg2Term12 lamPrev lamCurr thetaPrev thetaCurr phiCurr phiNext xPrev xCurr xNext xBarCurr =
      (thetaPrev / 2) * ‖xCurr - xPrev‖ ^ 2 -
        (lamCurr * phiCurr / lamPrev) * ‖xCurr - xBarCurr‖ ^ 2 +
        (lamCurr * phiCurr / lamPrev - 1 - 1 / phiNext) * ‖xNext - xBarCurr‖ ^ 2 -
        (lamCurr * phiCurr / lamPrev - thetaCurr) * ‖xNext - xCurr‖ ^ 2 -
        (thetaCurr / 2) * ‖xNext - xCurr‖ ^ 2 := rfl

/-- Exact algebraic decomposition linking `alg2Term12` and `alg2Term13`. -/
theorem alg2Term12_eq_add_alg2Term13 (lamPrev lamCurr thetaPrev thetaCurr phiCurr phiNext : ℝ)
    (xPrev xCurr xNext xBarCurr : V) :
    alg2Term12 lamPrev lamCurr thetaPrev thetaCurr phiCurr phiNext xPrev xCurr xNext xBarCurr =
      (thetaPrev / 2) * ‖xCurr - xPrev‖ ^ 2 - (thetaCurr / 2) * ‖xNext - xCurr‖ ^ 2 +
        alg2Term13 lamPrev lamCurr thetaCurr phiCurr phiNext xCurr xNext xBarCurr := by
  rw [alg2Term12_apply, alg2Term13_apply]; ring

/-- **Golden-ratio dissipation bound**: when $\phi_k = \phi_{k+1} = \alpha > 0$,
$\lambda_k \le (\frac{1}{\alpha} + \frac{1}{\alpha^2})\lambda_{k-1}$, and
$\theta_k = \alpha\lambda_k/\lambda_{k-1}$, `alg2Term13 ≤ -thetaCurr * ‖xCurr - xBarCurr‖ ^ 2`. -/
theorem alg2Term13_le_neg_theta_norm_sq {alpha lamPrev lamCurr thetaCurr : ℝ}
    (halpha : 0 < alpha) (hlamPrev : 0 < lamPrev)
    (hlamCurr : lamCurr ≤ (1 / alpha + 1 / alpha ^ 2) * lamPrev)
    (hthetaCurr : thetaCurr = alpha * lamCurr / lamPrev) (xCurr xNext xBarCurr : V) :
    alg2Term13 lamPrev lamCurr thetaCurr alpha alpha xCurr xNext xBarCurr ≤
      -thetaCurr * ‖xCurr - xBarCurr‖ ^ 2 := by
  rw [alg2Term13_apply]
  have hcoef1 : lamCurr * alpha / lamPrev = thetaCurr := by rw [hthetaCurr]; ring
  have hcoef2 : lamCurr * alpha / lamPrev - 1 - 1 / alpha ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hlamCurr (div_nonneg halpha.le hlamPrev.le)
    have hrhs : (1 / alpha + 1 / alpha ^ 2) * lamPrev * (alpha / lamPrev) = 1 + 1 / alpha := by
      field_simp [halpha.ne', hlamPrev.ne']
    have hlhs : lamCurr * (alpha / lamPrev) = lamCurr * alpha / lamPrev := by ring
    linarith
  have hmid : (lamCurr * alpha / lamPrev - 1 - 1 / alpha) * ‖xNext - xBarCurr‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoef2 (sq_nonneg _)
  rw [hcoef1] at hmid ⊢; rw [sub_self, zero_mul, sub_zero]; linarith

/-- Nonpositivity of `alg2Term13` under the golden-ratio step-size bound when $\lambda_k \ge 0$. -/
theorem alg2Term13_nonpos {alpha lamPrev lamCurr thetaCurr : ℝ}
    (halpha : 0 < alpha) (hlamPrev : 0 < lamPrev) (hlamCurr_nonneg : 0 ≤ lamCurr)
    (hlamCurr : lamCurr ≤ (1 / alpha + 1 / alpha ^ 2) * lamPrev)
    (hthetaCurr : thetaCurr = alpha * lamCurr / lamPrev) (xCurr xNext xBarCurr : V) :
    alg2Term13 lamPrev lamCurr thetaCurr alpha alpha xCurr xNext xBarCurr ≤ 0 := by
  have hle := alg2Term13_le_neg_theta_norm_sq halpha hlamPrev hlamCurr hthetaCurr
    xCurr xNext xBarCurr
  have htheta_nonneg : 0 ≤ thetaCurr := by rw [hthetaCurr]; positivity
  exact hle.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htheta_nonneg) (sq_nonneg _))

end SwitchingTerms

/-! ### 3. Main one-step inequality for variable-momentum aGRAAL -/

section VariableMomentumStepIneq

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma inner_prox_sub_add_inner_prev_le {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {phi_k : ℝ} (hphi_k : 1 < phi_k) {lam_prev lam_k : ℝ≥0} (hlam_prev : 0 < lam_prev)
    (hlam_k : 0 < lam_k) {x_prev xBar_prev x_k xBar_k x_next x : V}
    (hx_k : x_k = proximalOp g lam_prev (xBar_prev - (lam_prev : ℝ) • F x_prev))
    (hxBar_k : xBar_k = phi_k⁻¹ • ((phi_k - 1) • x_k + xBar_prev))
    (hx_next : x_next = proximalOp g lam_k (xBar_k - (lam_k : ℝ) • F x_k)) (hx : g x ≠ ⊤) :
    (lam_k : ℝ) * meritPsi F g x x_k ≤
      ⟪x_next - xBar_k, x - x_next⟫_ℝ +
        ((lam_k : ℝ) * phi_k / (lam_prev : ℝ)) * ⟪x_k - xBar_k, x_next - x_k⟫_ℝ +
        (lam_k : ℝ) * ⟪F x_k - F x_prev, x_k - x_next⟫_ℝ := by
  have hlam_prev_pos : (0 : ℝ) < lam_prev := NNReal.coe_pos.2 hlam_prev
  have hlam_k_pos : (0 : ℝ) < lam_k := NNReal.coe_pos.2 hlam_k
  have hphi_ne : phi_k ≠ 0 := by linarith
  have hxk_dom : g x_k ≠ ⊤ := hx_k ▸ proximalOp_mem_effectiveDom hg hlam_prev _
  have h4 := ((eq_proximalOp_iff_inner_ge_sub hg hlam_k).mp hx_next).2 x hx
  have h5 := ((eq_proximalOp_iff_inner_ge_sub hg hlam_prev).mp hx_k).2 x_next
    (hx_next ▸ proximalOp_mem_effectiveDom hg hlam_k _)
  have h4_exp : (lam_k : ℝ) * ((g x_next).toReal - (g x).toReal) ≤
      ⟪x_next - xBar_k, x - x_next⟫_ℝ + (lam_k : ℝ) * ⟪F x_k, x - x_next⟫_ℝ := by
    rwa [show x_next - (xBar_k - (lam_k : ℝ) • F x_k) =
      (x_next - xBar_k) + (lam_k : ℝ) • F x_k by abel,
      inner_add_left, real_inner_smul_left] at h4
  have hdiff_bar : x_k - xBar_prev = phi_k • (x_k - xBar_k) := by
    rw [hxBar_k, smul_sub, smul_smul, mul_inv_cancel₀ hphi_ne, one_smul]; module
  have h5_exp : (lam_prev : ℝ) * ((g x_k).toReal - (g x_next).toReal) ≤
      phi_k * ⟪x_k - xBar_k, x_next - x_k⟫_ℝ + (lam_prev : ℝ) * ⟪F x_prev, x_next - x_k⟫_ℝ := by
    rwa [show x_k - (xBar_prev - (lam_prev : ℝ) • F x_prev) =
      (x_k - xBar_prev) + (lam_prev : ℝ) • F x_prev by abel,
      hdiff_bar, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h5
  have h6 := mul_le_mul_of_nonneg_left h5_exp (div_nonneg hlam_k_pos.le hlam_prev_pos.le)
  have h6_simp : (lam_k : ℝ) * ((g x_k).toReal - (g x_next).toReal) ≤
      ((lam_k : ℝ) * phi_k / (lam_prev : ℝ)) * ⟪x_k - xBar_k, x_next - x_k⟫_ℝ +
        (lam_k : ℝ) * ⟪F x_prev, x_next - x_k⟫_ℝ := by
    have hL : (lam_k : ℝ) / (lam_prev : ℝ) *
        ((lam_prev : ℝ) * ((g x_k).toReal - (g x_next).toReal)) =
        (lam_k : ℝ) * ((g x_k).toReal - (g x_next).toReal) := by field_simp [hlam_prev_pos.ne']
    have hR : (lam_k : ℝ) / (lam_prev : ℝ) * (phi_k * ⟪x_k - xBar_k, x_next - x_k⟫_ℝ +
        (lam_prev : ℝ) * ⟪F x_prev, x_next - x_k⟫_ℝ) = ((lam_k : ℝ) * phi_k / (lam_prev : ℝ)) *
        ⟪x_k - xBar_k, x_next - x_k⟫_ℝ + (lam_k : ℝ) * ⟪F x_prev, x_next - x_k⟫_ℝ := by
      field_simp [hlam_prev_pos.ne']
    linarith
  have hinner_split : ⟪F x_k, x - x_next⟫_ℝ + ⟪F x_prev, x_next - x_k⟫_ℝ =
      ⟪F x_k - F x_prev, x_k - x_next⟫_ℝ + ⟪F x_k, x - x_k⟫_ℝ := by
    rw [inner_sub_left, show x - x_next = (x - x_k) + (x_k - x_next) by abel,
      show x_next - x_k = -(x_k - x_next) by abel, inner_add_right, inner_neg_right]; ring
  have hmono := mul_le_mul_of_nonneg_left
    (meritPsi_le_inner_add_sub_of_monotone hF hx hxk_dom) hlam_k_pos.le
  rw [show ⟪F x_k, x_k - x⟫_ℝ = -⟪F x_k, x - x_k⟫_ℝ by
    rw [show x_k - x = -(x - x_k) by abel, inner_neg_right]] at hmono
  linarith [show (lam_k : ℝ) * (⟪F x_k, x - x_next⟫_ℝ + ⟪F x_prev, x_next - x_k⟫_ℝ) =
    (lam_k : ℝ) * ⟪F x_k - F x_prev, x_k - x_next⟫_ℝ + (lam_k : ℝ) * ⟪F x_k, x - x_k⟫_ℝ by
    rw [hinner_split, mul_add]]

private lemma norm_sq_step_of_prox {F : V → V} {g : V → EReal} (hg : TauCeti.InGamma0 g)
    (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F) {phi_k : ℝ} (hphi_k : 1 < phi_k)
    {lam_prev lam_k : ℝ≥0} (hlam_prev : 0 < lam_prev) (hlam_k : 0 < lam_k)
    {x_prev xBar_prev x_k xBar_k x_next x : V}
    (hx_k : x_k = proximalOp g lam_prev (xBar_prev - (lam_prev : ℝ) • F x_prev))
    (hxBar_k : xBar_k = phi_k⁻¹ • ((phi_k - 1) • x_k + xBar_prev))
    (hx_next : x_next = proximalOp g lam_k (xBar_k - (lam_k : ℝ) • F x_k)) (hx : g x ≠ ⊤) :
    ‖x_next - x‖ ^ 2 ≤ ‖xBar_k - x‖ ^ 2 - ‖x_next - xBar_k‖ ^ 2 +
      2 * (lam_k : ℝ) * ⟪F x_k - F x_prev, x_k - x_next⟫_ℝ +
      ((lam_k : ℝ) * phi_k / (lam_prev : ℝ)) *
        (‖x_next - xBar_k‖ ^ 2 - ‖x_next - x_k‖ ^ 2 - ‖x_k - xBar_k‖ ^ 2) -
      2 * (lam_k : ℝ) * meritPsi F g x x_k := by
  have h7 := inner_prox_sub_add_inner_prev_le hg hF hphi_k hlam_prev hlam_k hx_k hxBar_k hx_next hx
  have hid1 : 2 * ⟪x_next - xBar_k, x - x_next⟫_ℝ =
      ‖xBar_k - x‖ ^ 2 - ‖x_next - xBar_k‖ ^ 2 - ‖x_next - x‖ ^ 2 := by
    have hsq := norm_add_sq_real (x_next - xBar_k) (x - x_next)
    rw [show (x_next - xBar_k) + (x - x_next) = x - xBar_k by abel,
      norm_sub_rev x xBar_k, norm_sub_rev x x_next] at hsq; linarith
  have hid2 : 2 * ⟪x_k - xBar_k, x_next - x_k⟫_ℝ =
      ‖x_next - xBar_k‖ ^ 2 - ‖x_next - x_k‖ ^ 2 - ‖x_k - xBar_k‖ ^ 2 := by
    have hsq := norm_add_sq_real (x_k - xBar_k) (x_next - x_k)
    rw [show (x_k - xBar_k) + (x_next - x_k) = x_next - xBar_k by abel] at hsq; linarith
  have hdist : ((lam_k : ℝ) * phi_k / (lam_prev : ℝ)) * (2 * ⟪x_k - xBar_k, x_next - x_k⟫_ℝ) =
      ((lam_k : ℝ) * phi_k / (lam_prev : ℝ)) *
        (‖x_next - xBar_k‖ ^ 2 - ‖x_next - x_k‖ ^ 2 - ‖x_k - xBar_k‖ ^ 2) := by rw [hid2]
  linarith [show 2 * (((lam_k : ℝ) * phi_k / (lam_prev : ℝ)) * ⟪x_k - xBar_k, x_next - x_k⟫_ℝ) =
    ((lam_k : ℝ) * phi_k / (lam_prev : ℝ)) * (2 * ⟪x_k - xBar_k, x_next - x_k⟫_ℝ) by ring]

/-- **One-step descent inequality for variable-momentum adaptive golden-ratio methods**:
relates consecutive extrapolated Lyapunov terms, kinetic step norms, and the merit function
$\Psi(x, x_k)$ up to the three-term residual `alg2Term13`. -/
theorem variableMomentum_agraal_step_ineq {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {phi_k phi_next : ℝ} (hphi_k : 1 < phi_k) (hphi_next : 1 < phi_next)
    {lam_prev lam_k : ℝ≥0} (hlam_prev : 0 < lam_prev) (hlam_k : 0 < lam_k)
    {theta_prev theta_k : ℝ} (htheta_prev : 0 ≤ theta_prev) (htheta_k : 0 < theta_k)
    {x_prev xBar_prev x_k xBar_k x_next xBar_next : V}
    (hx_k : x_k = proximalOp g lam_prev (xBar_prev - (lam_prev : ℝ) • F x_prev))
    (hxBar_k : xBar_k = phi_k⁻¹ • ((phi_k - 1) • x_k + xBar_prev))
    (hx_next : x_next = proximalOp g lam_k (xBar_k - (lam_k : ℝ) • F x_k))
    (hxBar_next : xBar_next = phi_next⁻¹ • ((phi_next - 1) • x_next + xBar_k))
    (hstep : 4 * (lam_k : ℝ) ^ 2 * ‖F x_k - F x_prev‖ ^ 2 ≤
      theta_k * theta_prev * ‖x_k - x_prev‖ ^ 2)
    {x : V} (hx : g x ≠ ⊤) :
    (phi_next / (phi_next - 1)) * ‖xBar_next - x‖ ^ 2 + (theta_k / 2) * ‖x_next - x_k‖ ^ 2 +
        2 * (lam_k : ℝ) * meritPsi F g x x_k ≤
      (phi_next / (phi_next - 1)) * ‖xBar_k - x‖ ^ 2 + (theta_prev / 2) * ‖x_k - x_prev‖ ^ 2 +
        alg2Term13 (lam_prev : ℝ) (lam_k : ℝ) theta_k phi_k phi_next x_k x_next xBar_k := by
  have h8 := norm_sq_step_of_prox hg hF hphi_k hlam_prev hlam_k hx_k hxBar_k hx_next hx
  have hid := norm_sub_sq_of_extrapolated_momentum hphi_next hxBar_next (x := x)
  have h10 := two_mul_inner_sub_le_half_theta_norm_sq (F := F) (lam := (lam_k : ℝ))
    (NNReal.coe_nonneg lam_k) htheta_k htheta_prev hstep x_next
  have hcoef : 1 + 1 / (phi_next - 1) = phi_next / (phi_next - 1) := by
    field_simp [show phi_next - 1 ≠ 0 by linarith]; ring
  rw [alg2Term13_apply]
  linarith [show (phi_next / (phi_next - 1)) * ‖xBar_k - x‖ ^ 2 =
    ‖xBar_k - x‖ ^ 2 + (1 / (phi_next - 1)) * ‖xBar_k - x‖ ^ 2 by rw [← hcoef]; ring]

/-- Expanded form of `variableMomentum_agraal_step_ineq` matching lines 305–310 of the source. -/
theorem variableMomentum_agraal_step_ineq_expanded {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {phi_k phi_next : ℝ} (hphi_k : 1 < phi_k) (hphi_next : 1 < phi_next)
    {lam_prev lam_k : ℝ≥0} (hlam_prev : 0 < lam_prev) (hlam_k : 0 < lam_k)
    {theta_prev theta_k : ℝ} (htheta_prev : 0 ≤ theta_prev) (htheta_k : 0 < theta_k)
    {x_prev xBar_prev x_k xBar_k x_next xBar_next : V}
    (hx_k : x_k = proximalOp g lam_prev (xBar_prev - (lam_prev : ℝ) • F x_prev))
    (hxBar_k : xBar_k = phi_k⁻¹ • ((phi_k - 1) • x_k + xBar_prev))
    (hx_next : x_next = proximalOp g lam_k (xBar_k - (lam_k : ℝ) • F x_k))
    (hxBar_next : xBar_next = phi_next⁻¹ • ((phi_next - 1) • x_next + xBar_k))
    (hstep : 4 * (lam_k : ℝ) ^ 2 * ‖F x_k - F x_prev‖ ^ 2 ≤
      theta_k * theta_prev * ‖x_k - x_prev‖ ^ 2)
    {x : V} (hx : g x ≠ ⊤) :
    (phi_next / (phi_next - 1)) * ‖xBar_next - x‖ ^ 2 + (theta_k / 2) * ‖x_next - x_k‖ ^ 2 +
        2 * (lam_k : ℝ) * meritPsi F g x x_k ≤
      (phi_next / (phi_next - 1)) * ‖xBar_k - x‖ ^ 2 + (theta_prev / 2) * ‖x_k - x_prev‖ ^ 2 -
        ((lam_k : ℝ) / (lam_prev : ℝ)) * phi_k * ‖x_k - xBar_k‖ ^ 2 +
        (((lam_k : ℝ) / (lam_prev : ℝ)) * phi_k - 1 - 1 / phi_next) * ‖x_next - xBar_k‖ ^ 2 -
        (((lam_k : ℝ) / (lam_prev : ℝ)) * phi_k - theta_k) * ‖x_next - x_k‖ ^ 2 := by
  have hineq := variableMomentum_agraal_step_ineq hg hF hphi_k hphi_next hlam_prev hlam_k
    htheta_prev htheta_k hx_k hxBar_k hx_next hxBar_next hstep hx
  rw [alg2Term13_apply, show (lam_k : ℝ) * phi_k / (lam_prev : ℝ) =
    ((lam_k : ℝ) / (lam_prev : ℝ)) * phi_k by ring] at hineq
  linarith [hineq]

end VariableMomentumStepIneq

/-! ### 4. Algorithm 1: residual-based switching -/

section Algorithm1

/-- State record for Algorithm 1 (residual-based switching aGRAAL). -/
@[ext] structure ResidualSwitchState (V : Type*) where
  /-- Previous primal iterate $x^{k-1}$. -/ xPrev : V
  /-- Current primal iterate $x^k$. -/ xCurr : V
  /-- Previous extrapolated point $\bar{x}^{k-1}$. -/ xBarPrev : V
  /-- Previous step size $\lambda_{k-1}$. -/ lamPrev : ℝ
  /-- Previous step-size ratio $\theta_{k-1}$. -/ thetaPrev : ℝ
  /-- Running minimum proximal residual $\min_{0 \le i < k} J_i$. -/ minRes : ℝ
  /-- Previous proximal residual $J_{k-1}$. -/ prevRes : ℝ
  /-- Switching flag (`true` if the previous step reset $\bar{x}^k = x^k$). -/ flg : Bool
  /-- Reset counter $\bar{k} \ge 1$. -/ kBar : ℕ

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Initial state for Algorithm 1. -/
noncomputable def alg1Init (F : V → V) (g : V → EReal) (x0 x1 xBar0 : V) (lam0 : ℝ) :
    ResidualSwitchState V where
  xPrev := x0; xCurr := x1; xBarPrev := xBar0; lamPrev := lam0; thetaPrev := 1
  minRes := proxResidualNorm F g 1 x0; prevRes := proxResidualNorm F g 1 x0; flg := false; kBar := 1

/-- Definitional unfolding of `alg1Init`. -/
theorem alg1Init_def (F : V → V) (g : V → EReal) (x0 x1 xBar0 : V) (lam0 : ℝ) :
    alg1Init F g x0 x1 xBar0 lam0 =
      { xPrev := x0, xCurr := x1, xBarPrev := xBar0, lamPrev := lam0, thetaPrev := 1,
        minRes := proxResidualNorm F g 1 x0, prevRes := proxResidualNorm F g 1 x0,
        flg := false, kBar := 1 } := rfl

/-- Boolean test selecting the momentum (`if`) branch vs. restart branch in Algorithm 1. -/
noncomputable def alg1UseMomentum (F : V → V) (g : V → EReal) (s : ResidualSwitchState V) :
    Bool := by
  classical
  exact decide ((s.prevRes < proxResidualNorm F g 1 s.xCurr ∧ s.flg = true) ∨
    s.minRes < proxResidualNorm F g 1 s.xCurr + 1 / (s.kBar : ℝ))

/-- Characterization of `alg1UseMomentum ... = true`. -/
@[simp] theorem alg1UseMomentum_eq_true_iff (F : V → V) (g : V → EReal)
    (s : ResidualSwitchState V) :
    alg1UseMomentum F g s = true ↔
      (s.prevRes < proxResidualNorm F g 1 s.xCurr ∧ s.flg = true) ∨
        s.minRes < proxResidualNorm F g 1 s.xCurr + 1 / (s.kBar : ℝ) := by
  classical
  simp [alg1UseMomentum]

/-- Single iteration of Algorithm 1. -/
noncomputable def alg1Step (F : V → V) (g : V → EReal) (phi lamBar : ℝ)
    (s : ResidualSwitchState V) : ResidualSwitchState V :=
  let resCurr := proxResidualNorm F g 1 s.xCurr
  let lamCurr := adaptiveStepSize F phi s.thetaPrev s.lamPrev lamBar s.xPrev s.xCurr
  let useMom := alg1UseMomentum F g s
  let xBarCurr := if useMom = true then phi⁻¹ • ((phi - 1) • s.xCurr + s.xBarPrev) else s.xCurr
  { xPrev := s.xCurr
    xCurr := proximalOp g (Real.toNNReal lamCurr) (xBarCurr - lamCurr • F s.xCurr)
    xBarPrev := xBarCurr, lamPrev := lamCurr, thetaPrev := phi * lamCurr / s.lamPrev
    minRes := min s.minRes resCurr, prevRes := resCurr, flg := !useMom
    kBar := if useMom = true then s.kBar else s.kBar + 1 }

/-- Definitional unfolding of `alg1Step`. -/
theorem alg1Step_def (F : V → V) (g : V → EReal) (phi lamBar : ℝ) (s : ResidualSwitchState V) :
    alg1Step F g phi lamBar s =
      let resCurr := proxResidualNorm F g 1 s.xCurr
      let lamCurr := adaptiveStepSize F phi s.thetaPrev s.lamPrev lamBar s.xPrev s.xCurr
      let useMom := alg1UseMomentum F g s
      let xBarCurr := if useMom = true then phi⁻¹ • ((phi - 1) • s.xCurr + s.xBarPrev) else s.xCurr
      { xPrev := s.xCurr
        xCurr := proximalOp g (Real.toNNReal lamCurr) (xBarCurr - lamCurr • F s.xCurr)
        xBarPrev := xBarCurr, lamPrev := lamCurr, thetaPrev := phi * lamCurr / s.lamPrev
        minRes := min s.minRes resCurr, prevRes := resCurr, flg := !useMom
        kBar := if useMom = true then s.kBar else s.kBar + 1 } := rfl

/-- Orbit of states generated by Algorithm 1 from initial state `s0`. -/
noncomputable def alg1Orbit (F : V → V) (g : V → EReal) (phi lamBar : ℝ)
    (s0 : ResidualSwitchState V) (k : ℕ) : ResidualSwitchState V :=
  (alg1Step F g phi lamBar)^[k] s0

/-- Definitional unfolding of `alg1Orbit`. -/
theorem alg1Orbit_def (F : V → V) (g : V → EReal) (phi lamBar : ℝ)
    (s0 : ResidualSwitchState V) (k : ℕ) :
    alg1Orbit F g phi lamBar s0 k = (alg1Step F g phi lamBar)^[k] s0 := rfl

/-- Zero-step evaluation of `alg1Orbit`. -/
@[simp] theorem alg1Orbit_zero (F : V → V) (g : V → EReal) (phi lamBar : ℝ)
    (s0 : ResidualSwitchState V) : alg1Orbit F g phi lamBar s0 0 = s0 := rfl

/-- Successor-step evaluation of `alg1Orbit`. -/
@[simp] theorem alg1Orbit_succ (F : V → V) (g : V → EReal) (phi lamBar : ℝ)
    (s0 : ResidualSwitchState V) (k : ℕ) :
    alg1Orbit F g phi lamBar s0 (k + 1) =
      alg1Step F g phi lamBar (alg1Orbit F g phi lamBar s0 k) :=
  Function.iterate_succ_apply' _ _ _

private lemma alg1Orbit_lam_theta_pos_aux (F : V → V) (g : V → EReal) {phi lamBar : ℝ}
    (hphi : 0 < phi) (hlamBar : 0 < lamBar) {s0 : ResidualSwitchState V}
    (hlam0 : 0 < s0.lamPrev) (htheta0 : 0 < s0.thetaPrev) (k : ℕ) :
    0 < (alg1Orbit F g phi lamBar s0 k).lamPrev ∧
      0 < (alg1Orbit F g phi lamBar s0 k).thetaPrev := by
  induction k with
  | zero => exact ⟨hlam0, htheta0⟩
  | succ k ih =>
    rw [alg1Orbit_succ, alg1Step_def]
    have hlam := adaptiveStepSize_pos F hphi ih.2 ih.1 hlamBar
      (alg1Orbit F g phi lamBar s0 k).xPrev (alg1Orbit F g phi lamBar s0 k).xCurr
    exact ⟨hlam, div_pos (mul_pos hphi hlam) ih.1⟩

/-- Every state along `alg1Orbit` has strictly positive `lamPrev`. -/
theorem alg1Orbit_lamPrev_pos (F : V → V) (g : V → EReal) {phi lamBar lam0 : ℝ}
    (hphi : 0 < phi) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) (k : ℕ) :
    0 < (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).lamPrev :=
  (alg1Orbit_lam_theta_pos_aux F g hphi hlamBar hlam0 zero_lt_one k).1

/-- Every state along `alg1Orbit` has strictly positive `thetaPrev`. -/
theorem alg1Orbit_thetaPrev_pos (F : V → V) (g : V → EReal) {phi lamBar lam0 : ℝ}
    (hphi : 0 < phi) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) (k : ℕ) :
    0 < (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).thetaPrev :=
  (alg1Orbit_lam_theta_pos_aux F g hphi hlamBar hlam0 zero_lt_one k).2

/-- Every state along `alg1Orbit` preserves `1 ≤ kBar`. -/
theorem alg1Orbit_kBar_pos (F : V → V) (g : V → EReal) (phi lamBar lam0 : ℝ)
    (x0 x1 xBar0 : V) (k : ℕ) :
    1 ≤ (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).kBar := by
  induction k with
  | zero => simp [alg1Init_def]
  | succ k ih => rw [alg1Orbit_succ, alg1Step_def]; dsimp only; split_ifs <;> omega

/-- For `k ≥ 1`, every iterate `xCurr` along `alg1Orbit` lies in `effectiveDom g`. -/
theorem alg1Orbit_xCurr_mem_effectiveDom [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) {phi lamBar lam0 : ℝ} (hphi : 0 < phi) (hlam0 : 0 < lam0)
    (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) {k : ℕ} (hk : 1 ≤ k) :
    (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k).xCurr ∈ effectiveDom g := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  have hlam := alg1Orbit_lamPrev_pos F g hphi hlam0 hlamBar x0 x1 xBar0 (m + 1)
  rw [alg1Orbit_succ, alg1Step_def] at hlam ⊢
  exact proximalOp_mem_effectiveDom hg (Real.toNNReal_pos.mpr hlam) _

/-- **One-step descent inequality on Algorithm 1's momentum steps**: whenever step `k ≥ 1` (or
`k = 0` under proximal initialization) and step `k + 1` both take the momentum branch, the
variable-momentum adaptive golden-ratio step inequality holds with $\phi_k = \phi_{k+1} = \phi$. -/
theorem alg1Orbit_momentum_step_ineq [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {phi lamBar lam0 : ℝ} (hphi : 1 < phi) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    {x0 x1 xBar0 : V} {k : ℕ}
    (hk : 1 ≤ k ∨ x1 = proximalOp g (Real.toNNReal lam0) (xBar0 - lam0 • F x0))
    (hm1 : alg1UseMomentum F g
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) k) = true)
    (hm2 : alg1UseMomentum F g
      (alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0) (k + 1)) = true)
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    (phi / (phi - 1)) * ‖(s (k + 2)).xBarPrev - x‖ ^ 2 +
        ((s (k + 1)).thetaPrev / 2) * ‖(s (k + 1)).xCurr - (s k).xCurr‖ ^ 2 +
        2 * (s (k + 1)).lamPrev * meritPsi F g x (s k).xCurr ≤
      (phi / (phi - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 +
        alg2Term13 (s k).lamPrev (s (k + 1)).lamPrev (s (k + 1)).thetaPrev phi phi
          (s k).xCurr (s (k + 1)).xCurr (s (k + 1)).xBarPrev := by
  intro s
  have hphi_pos : 0 < phi := zero_lt_one.trans hphi
  have hlam_k_pos : 0 < (s k).lamPrev :=
    alg1Orbit_lamPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 k
  have htheta_k_pos : 0 < (s k).thetaPrev :=
    alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 k
  have hlam_k1_pos : 0 < (s (k + 1)).lamPrev :=
    alg1Orbit_lamPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 1)
  have htheta_k1_pos : 0 < (s (k + 1)).thetaPrev :=
    alg1Orbit_thetaPrev_pos F g hphi_pos hlam0 hlamBar x0 x1 xBar0 (k + 1)
  have hcoe_k : ((Real.toNNReal (s k).lamPrev : ℝ≥0) : ℝ) = (s k).lamPrev :=
    Real.coe_toNNReal _ hlam_k_pos.le
  have hcoe_k1 : ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) = (s (k + 1)).lamPrev :=
    Real.coe_toNNReal _ hlam_k1_pos.le
  have hst_k : s (k + 1) = alg1Step F g phi lamBar (s k) := alg1Orbit_succ F g phi lamBar _ k
  have hst_k1 : s (k + 2) = alg1Step F g phi lamBar (s (k + 1)) :=
    alg1Orbit_succ F g phi lamBar _ (k + 1)
  have hx_k : (s k).xCurr = proximalOp g (Real.toNNReal (s k).lamPrev)
      ((s k).xBarPrev - ((Real.toNNReal (s k).lamPrev : ℝ≥0) : ℝ) • F (s k).xPrev) := by
    rw [hcoe_k]
    cases k with
    | zero =>
      rcases hk with hk1 | hx1
      · exact absurd hk1 (by omega)
      · simpa [s, alg1Init_def] using hx1
    | succ m =>
      have hst_m : s (m + 1) = alg1Step F g phi lamBar (s m) := alg1Orbit_succ F g phi lamBar _ m
      rw [hst_m, alg1Step_def]
  have hxBar_k : (s (k + 1)).xBarPrev = phi⁻¹ • ((phi - 1) • (s k).xCurr + (s k).xBarPrev) := by
    rw [hst_k, alg1Step_def]; simp [show alg1UseMomentum F g (s k) = true from hm1]
  have hx_next : (s (k + 1)).xCurr = proximalOp g (Real.toNNReal (s (k + 1)).lamPrev)
      ((s (k + 1)).xBarPrev - ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) • F (s k).xCurr) := by
    rw [hcoe_k1, hst_k, alg1Step_def]
  have hxBar_next : (s (k + 2)).xBarPrev =
      phi⁻¹ • ((phi - 1) • (s (k + 1)).xCurr + (s (k + 1)).xBarPrev) := by
    rw [hst_k1, alg1Step_def]; simp [show alg1UseMomentum F g (s (k + 1)) = true from hm2]
  have hlam_eq : (s (k + 1)).lamPrev =
      adaptiveStepSize F phi (s k).thetaPrev (s k).lamPrev lamBar (s k).xPrev (s k).xCurr := by
    rw [hst_k, alg1Step_def]
  have htheta_eq : (s (k + 1)).thetaPrev = phi * (s (k + 1)).lamPrev / (s k).lamPrev := by
    rw [hst_k, alg1Step_def]
  have hstep : 4 * ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) ^ 2 *
      ‖F (s k).xCurr - F (s k).xPrev‖ ^ 2 ≤
      (s (k + 1)).thetaPrev * (s k).thetaPrev * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 := by
    have hs := four_mul_sq_adaptiveStepSize_norm_sub_le F hphi_pos htheta_k_pos.le
      hlam_k_pos hlamBar (s k).xPrev (s k).xCurr
    dsimp only at hs
    rw [← hlam_eq, ← htheta_eq] at hs
    rwa [hcoe_k1]
  have hineq := variableMomentum_agraal_step_ineq hg hF hphi hphi
    (Real.toNNReal_pos.mpr hlam_k_pos) (Real.toNNReal_pos.mpr hlam_k1_pos)
    htheta_k_pos.le htheta_k1_pos hx_k hxBar_k hx_next hxBar_next hstep hx
  rwa [hcoe_k, hcoe_k1] at hineq

/-- Uniform step-size and momentum-ratio bounds for `alg1Orbit` under Lipschitz bound `L`. -/
theorem alg1Orbit_lam_bounds {F : V → V} {g : V → EReal} {phi lamBar lam0 L : ℝ}
    (hphi1 : 1 < phi) (hphi2 : phi ≤ goldenRatio) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (x0 x1 xBar0 : V) (hL : 0 < L)
    (hlip : let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
      let xSeq : ℕ → V := fun k ↦ if k = 0 then x0 else (s (k - 1)).xCurr
      ∀ k : ℕ, 1 ≤ k → ‖F (xSeq k) - F (xSeq (k - 1))‖ ≤ L * ‖xSeq k - xSeq (k - 1)‖) :
    let s := alg1Orbit F g phi lamBar (alg1Init F g x0 x1 xBar0 lam0)
    (∀ k : ℕ, lamLowerBound phi 1 lam0 lamBar L ≤ (s k).lamPrev) ∧
      (∀ k : ℕ, 1 ≤ k → (s k).lamPrev ≤ lamBar) ∧ (∀ k : ℕ, (s k).lamPrev ≤ max lam0 lamBar) ∧
      (∀ k : ℕ, 1 ≤ k →
        phi * lamLowerBound phi 1 lam0 lamBar L / max lam0 lamBar ≤ (s k).thetaPrev) ∧
      (∀ k : ℕ, 1 ≤ k → (s k).thetaPrev ≤ 1 + 1 / phi) := by
  intro s
  let xSeq : ℕ → V := fun k ↦ if k = 0 then x0 else (s (k - 1)).xCurr
  have hx_prev : ∀ m : ℕ, (s m).xPrev = xSeq m := fun m ↦ match m with
    | 0 => by simp [s, xSeq, alg1Init_def]
    | m + 1 => by
      have hst_m : s (m + 1) = alg1Step F g phi lamBar (s m) := alg1Orbit_succ F g phi lamBar _ m
      dsimp only [xSeq]; rw [hst_m, alg1Step_def]; simp
  have hlam_rec : ∀ k, 1 ≤ k → (s k).lamPrev = adaptiveStepSize F phi (s (k - 1)).thetaPrev
      (s (k - 1)).lamPrev lamBar (xSeq (k - 1)) (xSeq k) := by
    intro k hk; rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    have hst_m : s (m + 1) = alg1Step F g phi lamBar (s m) := alg1Orbit_succ F g phi lamBar _ m
    dsimp only [xSeq]
    simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ↓reduceIte]
    rw [hst_m, alg1Step_def, hx_prev m]
  have htheta_rec : ∀ k, 1 ≤ k →
      (s k).thetaPrev = phi * (s k).lamPrev / (s (k - 1)).lamPrev := by
    intro k hk; rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    have hst_m : s (m + 1) = alg1Step F g phi lamBar (s m) := alg1Orbit_succ F g phi lamBar _ m
    simp only [Nat.succ_sub_one]; rw [hst_m, alg1Step_def]
  exact adaptiveStepSize_seq_bounds F xSeq (fun k ↦ (s k).lamPrev) (fun k ↦ (s k).thetaPrev)
    (by simpa [s, alg1Init_def] using hlam0) (by simp [s, alg1Init_def])
    hlamBar hphi1 hphi2 hlam_rec htheta_rec hL hlip

end

end Algorithm1

/-! ### 5. Algorithm 2: dissipation-based switching -/

section Algorithm2

/-- State record for Algorithm 2 (dissipation-based switching aGRAAL). -/
@[ext] structure MomentumSwitchState (V : Type*) where
  /-- Previous primal iterate $x^{k-1}$. -/ xPrev : V
  /-- Current primal iterate $x^k$. -/ xCurr : V
  /-- Previous extrapolated point $\bar{x}^{k-1}$. -/ xBarPrev : V
  /-- Previous step size $\lambda_{k-1}$. -/ lamPrev : ℝ
  /-- Previous step-size ratio $\theta_{k-1}$. -/ thetaPrev : ℝ
  /-- Active momentum parameter $\phi_k$. -/ phiCurr : ℝ
  /-- Running large-momentum telescoping sum $\mathrm{sum}_k^1$. -/ sum1 : ℝ
  /-- Running small-momentum dissipation sum $\mathrm{sum}_k^2$. -/ sum2 : ℝ
  /-- Active mode flag (`true` for $\bar{\phi}$, `false` for $\alpha$). -/ flg : Bool
  /-- Total proximal / operator evaluations executed so far. -/ evalCount : ℕ

/-- Initial state for Algorithm 2. -/
noncomputable def alg2Init {V : Type*} (x0 x1 xBar0 : V) (lam0 phiBar : ℝ) :
    MomentumSwitchState V where
  xPrev := x0; xCurr := x1; xBarPrev := xBar0; lamPrev := lam0; thetaPrev := 1
  phiCurr := phiBar; sum1 := 0; sum2 := 0; flg := true; evalCount := 0

/-- Definitional unfolding of `alg2Init`. -/
theorem alg2Init_def {V : Type*} (x0 x1 xBar0 : V) (lam0 phiBar : ℝ) :
    alg2Init x0 x1 xBar0 lam0 phiBar =
      { xPrev := x0, xCurr := x1, xBarPrev := xBar0, lamPrev := lam0, thetaPrev := 1,
        phiCurr := phiBar, sum1 := 0, sum2 := 0, flg := true, evalCount := 0 } := rfl

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Boolean test detecting whether Algorithm 2 enters the restart branch (`flg = true` and
`sum1Try > 0`). -/
noncomputable def alg2ResetCondition (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) : Bool := by
  classical
  let lamCurr := adaptiveStepSize F alpha s.thetaPrev s.lamPrev lamBar s.xPrev s.xCurr
  let xBarCurr := s.phiCurr⁻¹ • ((s.phiCurr - 1) • s.xCurr + s.xBarPrev)
  let xNext := proximalOp g (Real.toNNReal lamCurr) (xBarCurr - lamCurr • F s.xCurr)
  let thetaCurr := alpha * lamCurr / s.lamPrev
  let sum1Try := s.sum1 + alg2Term12 s.lamPrev lamCurr s.thetaPrev thetaCurr s.phiCurr phiBar
    s.xPrev s.xCurr xNext xBarCurr
  exact decide (s.flg = true ∧ 0 < sum1Try)

/-- Characterization of `alg2ResetCondition ... = true`. -/
@[simp] theorem alg2ResetCondition_eq_true_iff (F : V → V) (g : V → EReal)
    (alpha phiBar lamBar : ℝ) (s : MomentumSwitchState V) :
    alg2ResetCondition F g alpha phiBar lamBar s = true ↔
      let lamCurr := adaptiveStepSize F alpha s.thetaPrev s.lamPrev lamBar s.xPrev s.xCurr
      let xBarCurr := s.phiCurr⁻¹ • ((s.phiCurr - 1) • s.xCurr + s.xBarPrev)
      let xNext := proximalOp g (Real.toNNReal lamCurr) (xBarCurr - lamCurr • F s.xCurr)
      let thetaCurr := alpha * lamCurr / s.lamPrev
      s.flg = true ∧ 0 < s.sum1 + alg2Term12 s.lamPrev lamCurr s.thetaPrev thetaCurr s.phiCurr
        phiBar s.xPrev s.xCurr xNext xBarCurr := by
  classical
  simp [alg2ResetCondition]

/-- Single outer step of Algorithm 2 (lines 227–253), executing one proximal evaluation. -/
noncomputable def alg2OuterStep (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) : MomentumSwitchState V := by
  classical
  let lamCurr := adaptiveStepSize F alpha s.thetaPrev s.lamPrev lamBar s.xPrev s.xCurr
  let xBarCurr := s.phiCurr⁻¹ • ((s.phiCurr - 1) • s.xCurr + s.xBarPrev)
  let xNext := proximalOp g (Real.toNNReal lamCurr) (xBarCurr - lamCurr • F s.xCurr)
  let thetaCurr := alpha * lamCurr / s.lamPrev
  let sum1Try := s.sum1 + alg2Term12 s.lamPrev lamCurr s.thetaPrev thetaCurr s.phiCurr phiBar
    s.xPrev s.xCurr xNext xBarCurr
  let sum2Try := s.sum2 +
    alg2Term13 s.lamPrev lamCurr thetaCurr s.phiCurr phiBar s.xCurr xNext xBarCurr
  exact if (sum1Try ≤ 0 ∧ s.flg = true) ∨ (sum2Try ≤ 0 ∧ s.flg = false) then
    { xPrev := s.xCurr, xCurr := xNext, xBarPrev := xBarCurr, lamPrev := lamCurr,
      thetaPrev := thetaCurr, phiCurr := phiBar, sum1 := sum1Try, sum2 := sum2Try,
      flg := true, evalCount := s.evalCount + 1 }
  else if s.flg = true then
    { xPrev := s.xPrev, xCurr := s.xCurr, xBarPrev := s.xBarPrev, lamPrev := s.lamPrev,
      thetaPrev := s.thetaPrev, phiCurr := alpha, sum1 := 0, sum2 := 0,
      flg := false, evalCount := s.evalCount + 1 }
  else
    { xPrev := s.xCurr, xCurr := xNext, xBarPrev := xBarCurr, lamPrev := lamCurr,
      thetaPrev := thetaCurr, phiCurr := alpha, sum1 := 0,
      sum2 := s.sum2 +
        alg2Term13 s.lamPrev lamCurr thetaCurr s.phiCurr alpha s.xCurr xNext xBarCurr,
      flg := false, evalCount := s.evalCount + 1 }

/-- Definitional unfolding of `alg2OuterStep`. -/
theorem alg2OuterStep_def (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) :
    alg2OuterStep F g alpha phiBar lamBar s = by
      classical
      let lamCurr := adaptiveStepSize F alpha s.thetaPrev s.lamPrev lamBar s.xPrev s.xCurr
      let xBarCurr := s.phiCurr⁻¹ • ((s.phiCurr - 1) • s.xCurr + s.xBarPrev)
      let xNext := proximalOp g (Real.toNNReal lamCurr) (xBarCurr - lamCurr • F s.xCurr)
      let thetaCurr := alpha * lamCurr / s.lamPrev
      let sum1Try := s.sum1 + alg2Term12 s.lamPrev lamCurr s.thetaPrev thetaCurr s.phiCurr phiBar
        s.xPrev s.xCurr xNext xBarCurr
      let sum2Try := s.sum2 +
        alg2Term13 s.lamPrev lamCurr thetaCurr s.phiCurr phiBar s.xCurr xNext xBarCurr
      exact if (sum1Try ≤ 0 ∧ s.flg = true) ∨ (sum2Try ≤ 0 ∧ s.flg = false) then
        { xPrev := s.xCurr, xCurr := xNext, xBarPrev := xBarCurr, lamPrev := lamCurr,
          thetaPrev := thetaCurr, phiCurr := phiBar, sum1 := sum1Try, sum2 := sum2Try,
          flg := true, evalCount := s.evalCount + 1 }
      else if s.flg = true then
        { xPrev := s.xPrev, xCurr := s.xCurr, xBarPrev := s.xBarPrev, lamPrev := s.lamPrev,
          thetaPrev := s.thetaPrev, phiCurr := alpha, sum1 := 0, sum2 := 0,
          flg := false, evalCount := s.evalCount + 1 }
      else
        { xPrev := s.xCurr, xCurr := xNext, xBarPrev := xBarCurr, lamPrev := lamCurr,
          thetaPrev := thetaCurr, phiCurr := alpha, sum1 := 0,
          sum2 := s.sum2 +
            alg2Term13 s.lamPrev lamCurr thetaCurr s.phiCurr alpha s.xCurr xNext xBarCurr,
          flg := false, evalCount := s.evalCount + 1 } := rfl

/-- One accepted step of Algorithm 2: executes one `alg2OuterStep` when no restart occurs, or two
`alg2OuterStep`s when a restart resets $\phi_k$ to $\alpha$. -/
noncomputable def alg2AcceptedStep (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) : MomentumSwitchState V :=
  if alg2ResetCondition F g alpha phiBar lamBar s = true then
    alg2OuterStep F g alpha phiBar lamBar (alg2OuterStep F g alpha phiBar lamBar s)
  else
    alg2OuterStep F g alpha phiBar lamBar s

/-- Definitional unfolding of `alg2AcceptedStep`. -/
theorem alg2AcceptedStep_def (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) :
    alg2AcceptedStep F g alpha phiBar lamBar s =
      if alg2ResetCondition F g alpha phiBar lamBar s = true then
        alg2OuterStep F g alpha phiBar lamBar (alg2OuterStep F g alpha phiBar lamBar s)
      else
        alg2OuterStep F g alpha phiBar lamBar s := rfl

/-- Effective momentum parameter $\phi_k$ used to produce the accepted iterate from state `s`. -/
noncomputable def alg2AcceptedPhi (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) : ℝ :=
  if alg2ResetCondition F g alpha phiBar lamBar s = true then alpha else s.phiCurr

/-- Definitional unfolding of `alg2AcceptedPhi`. -/
theorem alg2AcceptedPhi_def (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) :
    alg2AcceptedPhi F g alpha phiBar lamBar s =
      if alg2ResetCondition F g alpha phiBar lamBar s = true then alpha else s.phiCurr := rfl

/-- Orbit of accepted states generated by Algorithm 2 from initial state `s0`. -/
noncomputable def alg2AcceptedOrbit (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s0 : MomentumSwitchState V) (k : ℕ) : MomentumSwitchState V :=
  (alg2AcceptedStep F g alpha phiBar lamBar)^[k] s0

/-- Definitional unfolding of `alg2AcceptedOrbit`. -/
theorem alg2AcceptedOrbit_def (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s0 : MomentumSwitchState V) (k : ℕ) :
    alg2AcceptedOrbit F g alpha phiBar lamBar s0 k =
      (alg2AcceptedStep F g alpha phiBar lamBar)^[k] s0 := rfl

/-- Zero-step evaluation of `alg2AcceptedOrbit`. -/
@[simp] theorem alg2AcceptedOrbit_zero (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s0 : MomentumSwitchState V) : alg2AcceptedOrbit F g alpha phiBar lamBar s0 0 = s0 := rfl

/-- Successor-step evaluation of `alg2AcceptedOrbit`. -/
@[simp] theorem alg2AcceptedOrbit_succ (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s0 : MomentumSwitchState V) (k : ℕ) :
    alg2AcceptedOrbit F g alpha phiBar lamBar s0 (k + 1) =
      alg2AcceptedStep F g alpha phiBar lamBar (alg2AcceptedOrbit F g alpha phiBar lamBar s0 k) :=
  Function.iterate_succ_apply' _ _ _

/-- Every accepted step of Algorithm 2 consists of one or two `alg2OuterStep` applications. -/
theorem alg2AcceptedStep_eq_outerStep_or_twice (F : V → V) (g : V → EReal)
    (alpha phiBar lamBar : ℝ) (s : MomentumSwitchState V) :
    alg2AcceptedStep F g alpha phiBar lamBar s = alg2OuterStep F g alpha phiBar lamBar s ∨
      alg2AcceptedStep F g alpha phiBar lamBar s =
        alg2OuterStep F g alpha phiBar lamBar (alg2OuterStep F g alpha phiBar lamBar s) := by
  rw [alg2AcceptedStep_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma alg2OuterStep_evalCount (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) :
    (alg2OuterStep F g alpha phiBar lamBar s).evalCount = s.evalCount + 1 := by
  classical
  rw [alg2OuterStep_def]; dsimp only; split_ifs <;> rfl

private lemma alg2OuterStep_fields_of_flg_false (F : V → V) (g : V → EReal)
    (alpha phiBar lamBar : ℝ) {s : MomentumSwitchState V} (hflg : s.flg = false) :
    let s' := alg2OuterStep F g alpha phiBar lamBar s
    let lamCurr := adaptiveStepSize F alpha s.thetaPrev s.lamPrev lamBar s.xPrev s.xCurr
    let xBarCurr := s.phiCurr⁻¹ • ((s.phiCurr - 1) • s.xCurr + s.xBarPrev)
    let xNext := proximalOp g (Real.toNNReal lamCurr) (xBarCurr - lamCurr • F s.xCurr)
    (s'.phiCurr = phiBar ∨ s'.phiCurr = alpha) ∧
      s'.xPrev = s.xCurr ∧ s'.lamPrev = lamCurr ∧ s'.thetaPrev = alpha * lamCurr / s.lamPrev ∧
      s'.xBarPrev = xBarCurr ∧ s'.xCurr = xNext ∧ s'.evalCount = s.evalCount + 1 := by
  classical
  dsimp only
  rw [alg2OuterStep_def]
  dsimp only
  simp only [hflg, Bool.false_eq_true, and_false, false_or, and_true, ↓reduceIte]
  split_ifs
  · exact ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨Or.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Structural characterization of all fields of `alg2AcceptedStep` in terms of `alg2AcceptedPhi`
and `adaptiveStepSize`. -/
theorem alg2AcceptedStep_fields (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (s : MomentumSwitchState V) :
    let s' := alg2AcceptedStep F g alpha phiBar lamBar s
    let phiUsed := alg2AcceptedPhi F g alpha phiBar lamBar s
    let lamCurr := adaptiveStepSize F alpha s.thetaPrev s.lamPrev lamBar s.xPrev s.xCurr
    let xBarCurr := phiUsed⁻¹ • ((phiUsed - 1) • s.xCurr + s.xBarPrev)
    let xNext := proximalOp g (Real.toNNReal lamCurr) (xBarCurr - lamCurr • F s.xCurr)
    (s'.phiCurr = phiBar ∨ s'.phiCurr = alpha) ∧ (phiUsed = s.phiCurr ∨ phiUsed = alpha) ∧
      s'.xPrev = s.xCurr ∧ s'.lamPrev = lamCurr ∧ s'.thetaPrev = alpha * lamCurr / s.lamPrev ∧
      s'.xBarPrev = xBarCurr ∧ s'.xCurr = xNext ∧
      s.evalCount + 1 ≤ s'.evalCount ∧ s'.evalCount ≤ s.evalCount + 2 := by
  classical
  dsimp only
  by_cases hr : alg2ResetCondition F g alpha phiBar lamBar s = true
  · have hcond := hr
    simp only [alg2ResetCondition, decide_eq_true_eq] at hcond
    let sMid : MomentumSwitchState V :=
      { xPrev := s.xPrev, xCurr := s.xCurr, xBarPrev := s.xBarPrev, lamPrev := s.lamPrev,
        thetaPrev := s.thetaPrev, phiCurr := alpha, sum1 := 0, sum2 := 0,
        flg := false, evalCount := s.evalCount + 1 }
    have hmid : alg2OuterStep F g alpha phiBar lamBar s = sMid := by
      rw [alg2OuterStep_def]; dsimp only; split_ifs with h1 h2
      · exfalso; rcases h1 with ⟨hle, _⟩ | ⟨_, hfalse⟩
        · exact hle.not_gt hcond.2
        · exact Bool.false_ne_true (hfalse.symm.trans hcond.1)
      · rfl
      · exact absurd hcond.1 h2
    have hphiU : alg2AcceptedPhi F g alpha phiBar lamBar s = alpha := by simp [alg2AcceptedPhi, hr]
    rw [alg2AcceptedStep_def]; simp only [hr, ↓reduceIte, hmid]
    have hf := alg2OuterStep_fields_of_flg_false F g alpha phiBar lamBar (s := sMid) rfl
    dsimp only [sMid] at hf
    rcases hf with ⟨hphi', hxP, hlam, htheta, hxB, hxC, hev⟩
    refine ⟨hphi', Or.inr hphiU, hxP, hlam, htheta, ?_, ?_, by rw [hev]; exact Nat.le_succ _,
      by rw [hev]⟩
    · rw [hxB, hphiU]
    · rw [hxC, hphiU]
  · have hnot := hr
    simp only [alg2ResetCondition, decide_eq_true_eq] at hnot
    have hphiU : alg2AcceptedPhi F g alpha phiBar lamBar s = s.phiCurr := by
      simp [alg2AcceptedPhi, hr]
    rw [alg2AcceptedStep_def]; simp only [hr, Bool.false_eq_true, ↓reduceIte, alg2OuterStep_def]
    split_ifs with h1 h2
    · refine ⟨Or.inl rfl, Or.inl hphiU, rfl, rfl, rfl, ?_, ?_, le_rfl, Nat.le_succ _⟩ <;>
        rw [hphiU]
    · exfalso; apply hnot; refine ⟨h2, ?_⟩; by_contra hle; exact h1 (Or.inl ⟨not_lt.mp hle, h2⟩)
    · refine ⟨Or.inr rfl, Or.inl hphiU, rfl, rfl, rfl, ?_, ?_, le_rfl, Nat.le_succ _⟩ <;>
        rw [hphiU]

/-- **Evaluation count bound**: after $T$ accepted steps of Algorithm 2, the total number of
outer proximal and operator evaluations lies in $[T, 2T]$. -/
theorem alg2AcceptedOrbit_evalCount_bounds (F : V → V) (g : V → EReal) (alpha phiBar lamBar : ℝ)
    (x0 x1 xBar0 : V) (lam0 : ℝ) (T : ℕ) :
    let sT := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) T
    T ≤ sT.evalCount ∧ sT.evalCount ≤ 2 * T := by
  induction T with
  | zero => simp [alg2Init_def]
  | succ T ih =>
    dsimp only at ih ⊢; rw [alg2AcceptedOrbit_succ]
    rcases alg2AcceptedStep_fields F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) T) with
      ⟨_, _, _, _, _, _, _, h1, h2⟩
    omega

/-- In the no-reset regime (Scenario (i)), $T$ accepted steps use exact count `evalCount = T`. -/
theorem alg2AcceptedOrbit_evalCount_eq_of_no_reset {F : V → V} {g : V → EReal}
    {alpha phiBar lamBar : ℝ} {x0 x1 xBar0 : V} {lam0 : ℝ} {T : ℕ}
    (hno : ∀ k < T, alg2ResetCondition F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) = false) :
    (alg2AcceptedOrbit F g alpha phiBar lamBar
      (alg2Init x0 x1 xBar0 lam0 phiBar) T).evalCount = T := by
  induction T with
  | zero => simp [alg2Init_def]
  | succ T ih =>
    rw [alg2AcceptedOrbit_succ, alg2AcceptedStep_def]
    simp only [hno T (Nat.lt_succ_self T), Bool.false_eq_true, ↓reduceIte, alg2OuterStep_evalCount]
    rw [ih (fun k hk ↦ hno k (Nat.lt_trans hk (Nat.lt_succ_self T)))]

/-- Invariants of `alg2AcceptedOrbit`: active momentum lies in `{phiBar, alpha}` (`> 1`),
`lamPrev > 0`, `thetaPrev > 0`, and `xCurr ∈ effectiveDom g` for `k ≥ 1`. -/
theorem alg2AcceptedOrbit_invariants [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha)
    (hphiBar : 1 < phiBar) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) (x0 x1 xBar0 : V) (k : ℕ) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k
    (s.phiCurr = phiBar ∨ s.phiCurr = alpha) ∧ 1 < s.phiCurr ∧ 0 < s.lamPrev ∧
      0 < s.thetaPrev ∧ (1 ≤ k → s.xCurr ∈ effectiveDom g) := by
  have halpha_pos : 0 < alpha := zero_lt_one.trans halpha
  induction k with
  | zero =>
    refine ⟨Or.inl rfl, by simpa [alg2Init_def] using hphiBar,
      by simpa [alg2Init_def] using hlam0, by simp [alg2Init_def], fun hk ↦ absurd hk (by omega)⟩
  | succ k ih =>
    dsimp only at ih ⊢; rw [alg2AcceptedOrbit_succ]
    rcases alg2AcceptedStep_fields F g alpha phiBar lamBar
      (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k) with
      ⟨hphi', _, _, hlam_eq, htheta_eq, _, hxC_eq, _, _⟩
    have h1lt : 1 < (alg2AcceptedStep F g alpha phiBar lamBar
        (alg2AcceptedOrbit F g alpha phiBar lamBar
          (alg2Init x0 x1 xBar0 lam0 phiBar) k)).phiCurr := by
      rcases hphi' with hp | hp <;> rw [hp] <;> assumption
    have hlam' : 0 < (alg2AcceptedStep F g alpha phiBar lamBar
        (alg2AcceptedOrbit F g alpha phiBar lamBar
          (alg2Init x0 x1 xBar0 lam0 phiBar) k)).lamPrev := by
      rw [hlam_eq]; exact adaptiveStepSize_pos F halpha_pos ih.2.2.2.1 ih.2.2.1 hlamBar _ _
    have htheta' : 0 < (alg2AcceptedStep F g alpha phiBar lamBar
        (alg2AcceptedOrbit F g alpha phiBar lamBar
          (alg2Init x0 x1 xBar0 lam0 phiBar) k)).thetaPrev := by
      rw [htheta_eq, ← hlam_eq]; exact div_pos (mul_pos halpha_pos hlam') ih.2.2.1
    have hdom' : 1 ≤ k + 1 → (alg2AcceptedStep F g alpha phiBar lamBar
        (alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar) k)).xCurr ∈
        effectiveDom g := fun _ ↦ by
      rw [hxC_eq, ← hlam_eq]; exact proximalOp_mem_effectiveDom hg (Real.toNNReal_pos.mpr hlam') _
    exact ⟨hphi', h1lt, hlam', htheta', hdom'⟩

/-- **One-step descent inequality on Algorithm 2's accepted orbit**: for every accepted step
`k ≥ 1` (and `k = 0` under proximal initialization), the variable-momentum adaptive golden-ratio
step inequality holds with `phi_k = alg2AcceptedPhi s_k` and
`phi_{k+1} = alg2AcceptedPhi s_{k+1}`. -/
theorem alg2AcceptedOrbit_step_ineq [CompleteSpace V] {F : V → V} {g : V → EReal}
    (hg : TauCeti.InGamma0 g) (hF : GameTheory.IsMonotoneOperatorOn (effectiveDom g) F)
    {alpha phiBar lamBar lam0 : ℝ} (halpha : 1 < alpha) (hphiBar : 1 < phiBar)
    (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar) {x0 x1 xBar0 : V} {k : ℕ}
    (hk : 1 ≤ k ∨ x1 = proximalOp g (Real.toNNReal lam0) (xBar0 - lam0 • F x0))
    {x : V} (hx : g x ≠ ⊤) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    let phi_k := alg2AcceptedPhi F g alpha phiBar lamBar (s k)
    let phi_next := alg2AcceptedPhi F g alpha phiBar lamBar (s (k + 1))
    (phi_next / (phi_next - 1)) * ‖(s (k + 2)).xBarPrev - x‖ ^ 2 +
        ((s (k + 1)).thetaPrev / 2) * ‖(s (k + 1)).xCurr - (s k).xCurr‖ ^ 2 +
        2 * (s (k + 1)).lamPrev * meritPsi F g x (s k).xCurr ≤
      (phi_next / (phi_next - 1)) * ‖(s (k + 1)).xBarPrev - x‖ ^ 2 +
        ((s k).thetaPrev / 2) * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 +
        alg2Term13 (s k).lamPrev (s (k + 1)).lamPrev (s (k + 1)).thetaPrev phi_k phi_next
          (s k).xCurr (s (k + 1)).xCurr (s (k + 1)).xBarPrev := by
  intro s phi_k phi_next
  have halpha_pos : 0 < alpha := zero_lt_one.trans halpha
  have hinv_k := alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar x0 x1 xBar0 k
  have hinv_k1 :=
    alg2AcceptedOrbit_invariants (F := F) hg halpha hphiBar hlam0 hlamBar x0 x1 xBar0 (k + 1)
  rcases alg2AcceptedStep_fields F g alpha phiBar lamBar (s k) with
    ⟨_, hphiU_k, _, hlam_k_eq, htheta_k_eq, hxB_k_eq, hxC_k_eq, _, _⟩
  rcases alg2AcceptedStep_fields F g alpha phiBar lamBar (s (k + 1)) with
    ⟨_, hphiU_k1, _, _, _, hxB_k1_eq, _, _, _⟩
  have hphi_k_gt : 1 < phi_k := by
    dsimp only [phi_k]; rcases hphiU_k with hp | hp <;> rw [hp] <;> [exact hinv_k.2.1; exact halpha]
  have hphi_k1_gt : 1 < phi_next := by
    dsimp only [phi_next]
    rcases hphiU_k1 with hp | hp <;> rw [hp] <;> [exact hinv_k1.2.1; exact halpha]
  have hlam_k_pos : 0 < (s k).lamPrev := hinv_k.2.2.1
  have htheta_k_pos : 0 < (s k).thetaPrev := hinv_k.2.2.2.1
  have hlam_k1_pos : 0 < (s (k + 1)).lamPrev := hinv_k1.2.2.1
  have htheta_k1_pos : 0 < (s (k + 1)).thetaPrev := hinv_k1.2.2.2.1
  have hcoe_k : ((Real.toNNReal (s k).lamPrev : ℝ≥0) : ℝ) = (s k).lamPrev :=
    Real.coe_toNNReal _ hlam_k_pos.le
  have hcoe_k1 : ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) = (s (k + 1)).lamPrev :=
    Real.coe_toNNReal _ hlam_k1_pos.le
  have hst_k : s (k + 1) = alg2AcceptedStep F g alpha phiBar lamBar (s k) :=
    alg2AcceptedOrbit_succ F g alpha phiBar lamBar _ k
  have hst_k1 : s (k + 2) = alg2AcceptedStep F g alpha phiBar lamBar (s (k + 1)) :=
    alg2AcceptedOrbit_succ F g alpha phiBar lamBar _ (k + 1)
  have hx_k : (s k).xCurr = proximalOp g (Real.toNNReal (s k).lamPrev)
      ((s k).xBarPrev - ((Real.toNNReal (s k).lamPrev : ℝ≥0) : ℝ) • F (s k).xPrev) := by
    rw [hcoe_k]
    cases k with
    | zero =>
      rcases hk with hk1 | hx1
      · exact absurd hk1 (by omega)
      · simpa [s, alg2Init_def] using hx1
    | succ m =>
      rcases alg2AcceptedStep_fields F g alpha phiBar lamBar (s m) with
        ⟨_, _, hxP_m, hlam_m, _, hxB_m, hxC_m, _, _⟩
      have hst_m : s (m + 1) = alg2AcceptedStep F g alpha phiBar lamBar (s m) :=
        alg2AcceptedOrbit_succ F g alpha phiBar lamBar _ m
      rw [hst_m, hxC_m, ← hlam_m, ← hxB_m, ← hxP_m]
  have hxBar_k : (s (k + 1)).xBarPrev =
      phi_k⁻¹ • ((phi_k - 1) • (s k).xCurr + (s k).xBarPrev) := by rw [hst_k, hxB_k_eq]
  have hx_next : (s (k + 1)).xCurr = proximalOp g (Real.toNNReal (s (k + 1)).lamPrev)
      ((s (k + 1)).xBarPrev - ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) • F (s k).xCurr) := by
    rw [hcoe_k1, hst_k, hxC_k_eq, ← hlam_k_eq, ← hxB_k_eq]
  have hxBar_next : (s (k + 2)).xBarPrev =
      phi_next⁻¹ • ((phi_next - 1) • (s (k + 1)).xCurr + (s (k + 1)).xBarPrev) := by
    rw [hst_k1, hxB_k1_eq]
  have hlam_eq : (s (k + 1)).lamPrev =
      adaptiveStepSize F alpha (s k).thetaPrev (s k).lamPrev lamBar (s k).xPrev (s k).xCurr := by
    rw [hst_k, hlam_k_eq]
  have htheta_eq : (s (k + 1)).thetaPrev = alpha * (s (k + 1)).lamPrev / (s k).lamPrev := by
    rw [hst_k, htheta_k_eq, ← hlam_k_eq]
  have hstep : 4 * ((Real.toNNReal (s (k + 1)).lamPrev : ℝ≥0) : ℝ) ^ 2 *
      ‖F (s k).xCurr - F (s k).xPrev‖ ^ 2 ≤
      (s (k + 1)).thetaPrev * (s k).thetaPrev * ‖(s k).xCurr - (s k).xPrev‖ ^ 2 := by
    have hs := four_mul_sq_adaptiveStepSize_norm_sub_le F halpha_pos htheta_k_pos.le
      hlam_k_pos hlamBar (s k).xPrev (s k).xCurr
    dsimp only at hs
    rw [← hlam_eq, ← htheta_eq] at hs
    rwa [hcoe_k1]
  have hineq := variableMomentum_agraal_step_ineq hg hF hphi_k_gt hphi_k1_gt
    (Real.toNNReal_pos.mpr hlam_k_pos) (Real.toNNReal_pos.mpr hlam_k1_pos)
    htheta_k_pos.le htheta_k1_pos hx_k hxBar_k hx_next hxBar_next hstep hx
  rwa [hcoe_k, hcoe_k1] at hineq

/-- Uniform step-size and momentum-ratio bounds for `alg2AcceptedOrbit` under Lipschitz
bound `L`. -/
theorem alg2AcceptedOrbit_lam_bounds {F : V → V} {g : V → EReal} {alpha phiBar lamBar lam0 L : ℝ}
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ goldenRatio) (hlam0 : 0 < lam0) (hlamBar : 0 < lamBar)
    (x0 x1 xBar0 : V) (hL : 0 < L)
    (hlip : let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
      let xSeq : ℕ → V := fun k ↦ if k = 0 then x0 else (s (k - 1)).xCurr
      ∀ k : ℕ, 1 ≤ k → ‖F (xSeq k) - F (xSeq (k - 1))‖ ≤ L * ‖xSeq k - xSeq (k - 1)‖) :
    let s := alg2AcceptedOrbit F g alpha phiBar lamBar (alg2Init x0 x1 xBar0 lam0 phiBar)
    (∀ k : ℕ, lamLowerBound alpha 1 lam0 lamBar L ≤ (s k).lamPrev) ∧
      (∀ k : ℕ, 1 ≤ k → (s k).lamPrev ≤ lamBar) ∧ (∀ k : ℕ, (s k).lamPrev ≤ max lam0 lamBar) ∧
      (∀ k : ℕ, 1 ≤ k →
        alpha * lamLowerBound alpha 1 lam0 lamBar L / max lam0 lamBar ≤ (s k).thetaPrev) ∧
      (∀ k : ℕ, 1 ≤ k → (s k).thetaPrev ≤ 1 + 1 / alpha) := by
  intro s
  let xSeq : ℕ → V := fun k ↦ if k = 0 then x0 else (s (k - 1)).xCurr
  have hx_prev : ∀ m : ℕ, (s m).xPrev = xSeq m := fun m ↦ match m with
    | 0 => by simp [s, xSeq, alg2Init_def]
    | m + 1 => by
      rcases alg2AcceptedStep_fields F g alpha phiBar lamBar (s m) with
        ⟨_, _, hxP, _, _, _, _, _, _⟩
      have hst_m : s (m + 1) = alg2AcceptedStep F g alpha phiBar lamBar (s m) :=
        alg2AcceptedOrbit_succ F g alpha phiBar lamBar _ m
      dsimp only [xSeq]; rw [hst_m, hxP]; simp
  have hlam_rec : ∀ k, 1 ≤ k → (s k).lamPrev = adaptiveStepSize F alpha (s (k - 1)).thetaPrev
      (s (k - 1)).lamPrev lamBar (xSeq (k - 1)) (xSeq k) := by
    intro k hk; rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rcases alg2AcceptedStep_fields F g alpha phiBar lamBar (s m) with
      ⟨_, _, _, hlam, _, _, _, _, _⟩
    have hst_m : s (m + 1) = alg2AcceptedStep F g alpha phiBar lamBar (s m) :=
      alg2AcceptedOrbit_succ F g alpha phiBar lamBar _ m
    dsimp only [xSeq]
    simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ↓reduceIte]
    rw [hst_m, hlam, hx_prev m]
  have htheta_rec : ∀ k, 1 ≤ k →
      (s k).thetaPrev = alpha * (s k).lamPrev / (s (k - 1)).lamPrev := by
    intro k hk; rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rcases alg2AcceptedStep_fields F g alpha phiBar lamBar (s m) with
      ⟨_, _, _, hlam, htheta, _, _, _, _⟩
    have hst_m : s (m + 1) = alg2AcceptedStep F g alpha phiBar lamBar (s m) :=
      alg2AcceptedOrbit_succ F g alpha phiBar lamBar _ m
    simp only [Nat.succ_sub_one]; rw [hst_m, htheta, hlam]
  exact adaptiveStepSize_seq_bounds F xSeq (fun k ↦ (s k).lamPrev) (fun k ↦ (s k).thetaPrev)
    (by simpa [s, alg2Init_def] using hlam0) (by simp [s, alg2Init_def])
    hlamBar halpha1 halpha2 hlam_rec htheta_rec hL hlip

end

end Algorithm2

end Papers.arxiv_2604_03658
