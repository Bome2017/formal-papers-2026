module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezra Greenberg, Nicolas Loizou,
   "Extragradient and Past Extragradient Methods for $(L_0,L_1)$-Lipschitz Variational
   Inequalities", arXiv:2610.16886, https://arxiv.org/abs/2610.16886v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16886.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Stepsize Selection, Lipschitz Analogues, Lower Bounds, Descent, and Asymptotics

Global exponential and polynomial growth bounds for $\alpha$-symmetric $(L_0, L_1)$-Lipschitz
operators, step-Lipschitz analogues for Extragradient (EG) and Past Extragradient (PEG) adaptive
stepsizes, uniform stepsize lower bounds on bounded iterate and Lyapunov trajectories, strongly
monotone and monotone single-step descent inequalities specialized to the EG and PEG sequences,
and limiting behavior of the growth constants and stepsizes as $L_1 \to 0^+$ or $\alpha \to 0^+$
under standard Lean axioms.

## Main declarations

- **Global $(L_0, L_1)$-Lipschitz growth bounds**: `l0l1_smooth_one`, `l0l1_smooth_lt_one`.
- **Half-step bounds & step-Lipschitz analogues**: `egGamma_nonneg`, `pegGamma_nonneg`,
  `eg_half_step_le`, `eg_lipschitz_analogue`, `peg_half_step_diff_le`, `peg_lipschitz_analogue`,
  `lipschitz_analogue`.
- **Uniform stepsize lower bounds**: `egLowerGamma_pos`, `pegLowerGamma_pos`,
  `pos_or_ne_zero_of_stronglyMonotone`, `egLowerGamma_pos_of_stronglyMonotone`,
  `eg_stepsize_lower_bound`, `egGamma_pos_of_bdd`, `eg_stepsize_lower_bound_of_stronglyMonotone`,
  `pegLowerGamma_pos_of_stronglyMonotone`, `pegPrevExtrap_norm_sub_sq_le`,
  `peg_prev_step_norm_le_one`, `peg_prev_step_norm_le`, `peg_stepsize_lower_bound`,
  `peg_stepsize_lower_bound_of_stronglyMonotone`.
- **Specialized EG & PEG descent inequalities**: `eg_descent`, `eg_monotone_descent`,
  `peg_descent`, `peg_monotone_descent`.
- **Asymptotic / limiting behavior ($L_1 \to 0^+$ and $\alpha \to 0^+$)**:
  `tendsto_l0l1K1_L1_zero`, `tendsto_l0l1K2_L1_zero`, `tendsto_l0l1K0_alpha_zero`,
  `tendsto_l0l1K1_alpha_zero`, `tendsto_l0l1K2_alpha_zero`, `tendsto_egStepsize_L1_zero_one`,
  `tendsto_egStepsize_L1_zero_lt_one`, `tendsto_egStepsize_alpha_zero`,
  `tendsto_pegStepsize_L1_zero_one`, `tendsto_pegStepsize_L1_zero_lt_one`,
  `tendsto_pegStepsize_alpha_zero`.

## Source correspondence

Formalizes `arXiv:2610.16886v1` (`main.tex`):
- `\label{lem: l0l1 smooth}` (`\label{a1 l0l1}`, `main.tex:330-347`):
  `l0l1_smooth_one`, `l0l1_smooth_lt_one`.
- `\label{lem:lipschitz analogue}` (`\label{EG half step f}`, `main.tex:390-397, 972-1037`):
  `eg_half_step_le`, `eg_lipschitz_analogue`, `peg_half_step_diff_le`, `peg_lipschitz_analogue`,
  `lipschitz_analogue`.
- `\label{lem:EG step lower bound}` (`\label{EG step lower bound main}`, `main.tex:402-430,
  1039-1075`): `egLowerGamma_pos`,
  `egLowerGamma_pos_of_stronglyMonotone`, `eg_stepsize_lower_bound`, `egGamma_pos_of_bdd`,
  `eg_stepsize_lower_bound_of_stronglyMonotone`.
- `\label{lem:popov step lower bound}` (`\label{popov step lower bound main}`,
  `main.tex:434-481, 1077-1167`): `pegLowerGamma_pos`, `pegLowerGamma_pos_of_stronglyMonotone`,
  `pegPrevExtrap_norm_sub_sq_le`, `peg_prev_step_norm_le_one`, `peg_prev_step_norm_le`,
  `peg_stepsize_lower_bound`, `peg_stepsize_lower_bound_of_stronglyMonotone`.
- `\label{lem: eg descent}` (`\label{EG predescent}`,
  `main.tex:1177-1251, 1267, 1335`): `eg_descent`, `eg_monotone_descent`, `peg_descent`,
  `peg_monotone_descent`.
- `\label{app:limiting behavior}` (`main.tex:919-970`): `tendsto_l0l1K1_L1_zero`,
  `tendsto_l0l1K2_L1_zero`, `tendsto_l0l1K0_alpha_zero`, `tendsto_l0l1K1_alpha_zero`,
  `tendsto_l0l1K2_alpha_zero`, `tendsto_egStepsize_L1_zero_one`,
  `tendsto_egStepsize_L1_zero_lt_one`, `tendsto_egStepsize_alpha_zero`,
  `tendsto_pegStepsize_L1_zero_one`, `tendsto_pegStepsize_L1_zero_lt_one`,
  `tendsto_pegStepsize_alpha_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16886

open Filter GameTheory MonotoneOperator Set
open scoped RealInnerProductSpace Topology

/-! ### Global Growth Bounds for $\alpha$-Symmetric $(L_0, L_1)$-Lipschitz Operators -/

section SmoothBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Segment-free exponential upper bound $\|F(x) - F(y)\| \le (L_0 + L_1 \|F(y)\|)
\exp(L_1 \|x - y\|) \|x - y\|$ for $1$-symmetric $(L_0, L_1)$-Lipschitz operators on a convex set
$U$. -/
theorem l0l1_smooth_one {U : Set E} {L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F x - F y‖ ≤ (L₀ + L₁ * ‖F y‖) * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ :=
  hF.norm_sub_le_exp hU hx hy

/-- Segment-free polynomial upper bound $\|F(x) - F(y)\| \le
(K_0 + K_1 \|F(y)\|^\alpha + K_2 \|x - y\|^{p_\alpha}) \|x - y\|$ for $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz operators with $\alpha \in (0, 1)$ on a convex set $U$. -/
theorem l0l1_smooth_lt_one {U : Set E} {α L₀ L₁ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hα : α < 1)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F x - F y‖ ≤
      (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F y‖ ^ α + l0l1K2 α L₁ * ‖x - y‖ ^ l0l1Exp α) * ‖x - y‖ :=
  hF.norm_sub_le_rpow hU hα hx hy

private lemma norm_F_le_of_dist_le_one {U : Set E} {L₀ L₁ R : ℝ} {F : E → E} {x xStar : E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hx : x ∈ U) (hxStar : xStar ∈ U)
    (hd : ‖x - xStar‖ ≤ R) :
    ‖F x‖ ≤ ‖F xStar‖ + R * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * R) := by
  have h1 := hF.norm_le_exp hU hx hxStar
  have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg
  have hexp : Real.exp (L₁ * ‖x - xStar‖) ≤ Real.exp (L₁ * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hL₁)
  have hprod : (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖x - xStar‖) * ‖x - xStar‖ ≤
      R * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * R) := by
    rw [show R * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * R) =
      (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * R) * R by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hd (norm_nonneg _)
      (by positivity)
  linarith

private lemma norm_F_le_of_dist_le_lt_one {U : Set E} {α L₀ L₁ R : ℝ} {F : E → E} {x xStar : E}
    (hU : Convex ℝ U) (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hα : α < 1)
    (hx : x ∈ U) (hxStar : xStar ∈ U) (hd : ‖x - xStar‖ ≤ R) :
    ‖F x‖ ≤ ‖F xStar‖ +
      R * (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α + l0l1K2 α L₁ * R ^ l0l1Exp α) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hd
  have h1 := hF.norm_le_rpow hU hα hx hxStar
  have hp := l0l1Exp_pos hF.alpha_pos hα
  have hK₀ := l0l1K0_nonneg α hF.L0_nonneg
  have hK₁ := l0l1K1_nonneg α hF.L1_nonneg
  have hK₂ := l0l1K2_nonneg hα.le hF.L1_nonneg
  have hpow : ‖x - xStar‖ ^ l0l1Exp α ≤ R ^ l0l1Exp α :=
    Real.rpow_le_rpow (norm_nonneg _) hd hp.le
  have hprod : (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α +
      l0l1K2 α L₁ * ‖x - xStar‖ ^ l0l1Exp α) * ‖x - xStar‖ ≤
      R * (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α + l0l1K2 α L₁ * R ^ l0l1Exp α) := by
    rw [mul_comm R]
    exact mul_le_mul (by nlinarith) hd (norm_nonneg _) (by positivity)
  linarith

end SmoothBounds

private lemma div_mul_rpow_alpha_cancel {ν c f α : ℝ} (hc : c ≠ 0) (hf : 0 < f) :
    ν / (c * f ^ α) * f = ν * f ^ (1 - α) / c := by
  have hfα : f ^ α ≠ 0 := (Real.rpow_pos_of_pos hf α).ne'
  have hsplit : f = f ^ α * f ^ (1 - α) := by
    rw [← Real.rpow_add hf, add_sub_cancel, Real.rpow_one]
  calc
    ν / (c * f ^ α) * f = ν / (c * f ^ α) * (f ^ α * f ^ (1 - α)) :=
      congrArg (ν / (c * f ^ α) * ·) hsplit
    _ = ν * f ^ (1 - α) / c := by field_simp [hc, hfα]

/-! ### Half-Step Bounds and Step-Lipschitz Analogues -/

section LipschitzAnalogues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonnegativity of the Extragradient stepsize $\gamma_{k, \mathrm{EG}}$ when $\alpha \le 1$ and
$L_0, L_1, \nu \ge 0$. -/
theorem egGamma_nonneg {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    {α L₀ L₁ ν : ℝ} (hα1 : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hν : 0 ≤ ν)
    (F : E → E) (x0 : E) (k : ℕ) :
    0 ≤ egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k := by
  rw [egGamma_def]; exact egStepsize_nonneg hα1 hL₀ hL₁ hν F _

/-- Nonnegativity of the Past Extragradient stepsize $\gamma_{k, \mathrm{PEG}}$ when
$\alpha \le 1$ and $L_0, L_1, \nu \ge 0$. -/
theorem pegGamma_nonneg {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    {α L₀ L₁ ν : ℝ} (hα1 : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hν : 0 ≤ ν)
    (F : E → E) (x0 : E) (k : ℕ) :
    0 ≤ pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k := by
  rw [pegGamma_def]; exact pegStepsize_nonneg hα1 hL₀ hL₁ hν F _ _

/-- Half-step displacement bound $\|x_k - \hat{x}_k\| \le \gamma_k \|F(x_k)\|$ for Extragradient
iterates starting at $x_0 \in U$. -/
theorem eg_half_step_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 : E} (hx0 : x0 ∈ U) {k : ℕ}
    (hγ : 0 ≤ egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ≤
      egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ‖F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)‖ := by
  let xk := egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  let γk := egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hxk : xk ∈ U := egSeq_mem hne hcomp hconv α L₀ L₁ ν F hx0 k
  have hproj := norm_hilbertProjection_sub_le hne hcomp hconv xk (xk - γk • F xk)
  rw [hilbertProjection_eq_self hne hcomp hconv hxk, ← egExtrap_def, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg hγ] at hproj
  exact hproj

/-- Adaptive Extragradient step-Lipschitz analogue $\gamma_k \|F(x_k) - F(\hat{x}_k)\| \le
C_\nu \|x_k - \hat{x}_k\|$ for $\nu \in (0, 1)$. -/
theorem eg_lipschitz_analogue {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) {x0 : E} (hx0 : x0 ∈ U)
    (hν0 : 0 < ν) (hν1 : ν < 1) (k : ℕ) :
    egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ‖F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k) -
          F (egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)‖ ≤
      cNu α ν *
        ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ := by
  let xk := egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  let xHat := egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k
  let γk := egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hxk : xk ∈ U := egSeq_mem hne hcomp hconv α L₀ L₁ ν F hx0 k
  have hxHat : xHat ∈ U := egExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 k
  rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
  · have h1 := eg_one_step_lip_bound hne hcomp hconv hF hxk le_rfl le_rfl hν0.le
    dsimp only at h1
    have hγ_eq : γk = ν / (L₀ + L₁ * ‖F xk‖) := by
      dsimp only [γk, xk]; rw [egGamma_def, egStepsize_of_eq_one rfl]
    have hxHat_eq : xHat = hilbertProjection U hne hcomp hconv (xk - γk • F xk) := by
      dsimp only [xHat, xk, γk]; rw [egExtrap_def]
    rw [cNu_of_eq_one rfl]
    change γk * ‖F xk - F xHat‖ ≤ ν * Real.exp ν * ‖xk - xHat‖
    rw [← hγ_eq, ← hxHat_eq, norm_sub_rev (F xHat) (F xk), norm_sub_rev xHat xk] at h1
    exact h1
  · have hα0 := hF.alpha_pos; have hL₀ := hF.L0_nonneg; have hL₁ := hF.L1_nonneg
    have h1α : 0 < 1 - α := sub_pos.mpr hα
    have hp : 0 < l0l1Exp α := l0l1Exp_pos hα0 hα
    rw [cNu_of_ne_one hα.ne]
    let K₀ := l0l1K0 α L₀; let K₁ := l0l1K1 α L₁; let K₂ := l0l1K2 α L₁
    let D := 2 * K₀ + egAuxA α L₁ * ‖F xk‖ ^ α
    have hK₀ : 0 ≤ K₀ := l0l1K0_nonneg α hL₀; have hK₁ : 0 ≤ K₁ := l0l1K1_nonneg α hL₁
    have hK₂ : 0 ≤ K₂ := l0l1K2_nonneg hα.le hL₁; have hA := egAuxA_nonneg hα.le hL₁
    have hγ_eq : γk = ν / D := by
      dsimp only [γk, xk, D, K₀]; rw [egGamma_def, egStepsize_of_ne_one hα.ne]
    change γk * ‖F xk - F xHat‖ ≤ ν * ‖xk - xHat‖
    rcases eq_or_lt_of_le (show 0 ≤ D by positivity) with hD0 | hD_pos
    · rw [hγ_eq, ← hD0, div_zero, zero_mul]; positivity
    · have hγ_pos : 0 < γk := by rw [hγ_eq]; positivity
      have hhalf : ‖xHat - xk‖ ≤ γk * ‖F xk‖ := by
        rw [norm_sub_rev xHat xk]; exact eg_half_step_le hne hcomp hconv hx0 hγ_pos.le
      have hlip := hF.norm_sub_le_rpow hconv hα hxHat hxk
      rw [norm_sub_rev (F xHat) (F xk)] at hlip
      have hpow_step : ‖xHat - xk‖ ^ l0l1Exp α ≤ (γk * ‖F xk‖) ^ l0l1Exp α :=
        Real.rpow_le_rpow (norm_nonneg _) hhalf hp.le
      have hterm1 : γk * (K₀ + K₁ * ‖F xk‖ ^ α) ≤ ν / 2 := by
        rw [hγ_eq, div_mul_eq_mul_div, div_le_div_iff₀ hD_pos two_pos]
        have h2le : 2 * (K₀ + K₁ * ‖F xk‖ ^ α) ≤ D := by
          dsimp only [D]; rw [egAuxA_def]
          have : 0 ≤ (2 : ℝ) ^ (1 - α) * K₂ ^ (1 - α) * ‖F xk‖ ^ α := by positivity
          linarith
        nlinarith
      have hterm2 : γk * (K₂ * (γk * ‖F xk‖) ^ l0l1Exp α) ≤ ν / 2 := by
        rcases eq_or_lt_of_le hK₂ with hK2_0 | hK2_pos
        · rw [← hK2_0, zero_mul, mul_zero]; positivity
        · rcases eq_or_lt_of_le (norm_nonneg (F xk)) with hF0 | hF_pos
          · rw [← hF0, mul_zero, Real.zero_rpow hp.ne', mul_zero, mul_zero]; positivity
          · let q := 1 / (1 - α)
            have hq_pos : 0 < q := one_div_pos.mpr h1α
            have hq1 : 1 ≤ q := one_le_one_div h1α (by linarith)
            have h1p : 1 + l0l1Exp α = q := by
              rw [l0l1Exp_def]; dsimp only [q]; field_simp [h1α.ne']; ring
            have hγ_pow : γk * γk ^ l0l1Exp α = (ν / D) ^ q := by
              rw [← hγ_eq, ← h1p, Real.rpow_add hγ_pos, Real.rpow_one]
            let B := (2 : ℝ) ^ (1 - α) * K₂ ^ (1 - α) * ‖F xk‖ ^ α
            have hB_pos : 0 < B := by positivity
            have hB_le_D : B ≤ D := by
              dsimp only [B, D]; rw [egAuxA_def]
              have : 0 ≤ 2 * K₀ + 2 * K₁ * ‖F xk‖ ^ α := by positivity
              linarith
            have hBq : B ^ q = 2 * K₂ * ‖F xk‖ ^ l0l1Exp α := by
              dsimp only [B]
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hK₂, ← Real.rpow_mul hF_pos.le,
                show (1 - α) * q = 1 by dsimp [q]; field_simp [h1α.ne'],
                show α * q = l0l1Exp α by dsimp [q]; rw [l0l1Exp_def]; ring,
                Real.rpow_one, Real.rpow_one]
            have hDq : 2 * K₂ * ‖F xk‖ ^ l0l1Exp α ≤ D ^ q :=
              hBq ▸ Real.rpow_le_rpow hB_pos.le hB_le_D hq_pos.le
            have hνq : ν ^ q ≤ ν := by
              simpa using Real.rpow_le_rpow_of_exponent_ge hν0 hν1.le hq1
            calc
              γk * (K₂ * (γk * ‖F xk‖) ^ l0l1Exp α)
                = (γk * γk ^ l0l1Exp α) * (K₂ * ‖F xk‖ ^ l0l1Exp α) := by
                  rw [Real.mul_rpow hγ_pos.le hF_pos.le]; ring
              _ = ν ^ q * (K₂ * ‖F xk‖ ^ l0l1Exp α) / D ^ q := by
                  rw [hγ_pow, Real.div_rpow hν0.le hD_pos.le, div_mul_eq_mul_div]
              _ ≤ ν ^ q * (K₂ * ‖F xk‖ ^ l0l1Exp α) / (2 * K₂ * ‖F xk‖ ^ l0l1Exp α) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hDq
              _ = ν ^ q / 2 := by
                  have hpos_f : K₂ * ‖F xk‖ ^ l0l1Exp α ≠ 0 :=
                    (mul_pos hK2_pos (Real.rpow_pos_of_pos hF_pos _)).ne'
                  rw [mul_assoc 2 K₂, mul_div_mul_right _ _ hpos_f]
              _ ≤ ν / 2 := by linarith
      calc
        γk * ‖F xk - F xHat‖
          ≤ γk * ((K₀ + K₁ * ‖F xk‖ ^ α + K₂ * (γk * ‖F xk‖) ^ l0l1Exp α) * ‖xHat - xk‖) :=
            mul_le_mul_of_nonneg_left (hlip.trans (by gcongr)) hγ_pos.le
        _ = (γk * (K₀ + K₁ * ‖F xk‖ ^ α) + γk * (K₂ * (γk * ‖F xk‖) ^ l0l1Exp α)) *
              ‖xk - xHat‖ := by rw [norm_sub_rev xHat xk]; ring
        _ ≤ ν * ‖xk - xHat‖ :=
            (mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (norm_nonneg _)).trans_eq
              (by ring)

/-- Half-step difference bound $\|\hat{x}_k - \hat{x}_{k-1}\| \le \|x_k - \hat{x}_{k-1}\| +
\gamma_k \|F(\hat{x}_{k-1})\|$ for Past Extragradient iterates starting at $x_0 \in U$. -/
theorem peg_half_step_diff_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 : E} (hx0 : x0 ∈ U) {k : ℕ}
    (hγ : 0 ≤ pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k) :
    ‖pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k -
        pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ≤
      ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ +
        pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
          ‖F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)‖ := by
  let xk := pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  let xHatPrev := pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k
  let γk := pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hxPrev : xHatPrev ∈ U := pegPrevExtrap_mem hne hcomp hconv α L₀ L₁ ν F hx0 k
  have hp := norm_hilbertProjection_sub_le hne hcomp hconv (xk - γk • F xHatPrev) xHatPrev
  rw [hilbertProjection_eq_self hne hcomp hconv hxPrev, ← pegExtrap_def,
    show xk - γk • F xHatPrev - xHatPrev = (xk - xHatPrev) - γk • F xHatPrev by abel] at hp
  exact hp.trans ((norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hγ]))

/-- Adaptive Past Extragradient step-Lipschitz analogue
$\gamma_k \|F(\hat{x}_k) - F(\hat{x}_{k-1})\| \le C_\nu \|\hat{x}_k - \hat{x}_{k-1}\|$ when
$L_1 > 0$ and $\nu > 0$. -/
theorem peg_lipschitz_analogue {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) {x0 : E} (hx0 : x0 ∈ U)
    (hν : 0 < ν) (k : ℕ) :
    pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ‖F (pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k) -
          F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)‖ ≤
      cNu α ν *
        ‖pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ := by
  let xk := pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  let xHatPrev := pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k
  let xHat := pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k
  let γk := pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hxPrev : xHatPrev ∈ U := pegPrevExtrap_mem hne hcomp hconv α L₀ L₁ ν F hx0 k
  have hxHat : xHat ∈ U := pegExtrap_mem U hne hcomp hconv α L₀ L₁ ν F x0 k
  rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
  · have h1 := peg_one_step_lip_bound hne hcomp hconv hF hxPrev xk le_rfl le_rfl hν.le
    dsimp only at h1
    have hγ_eq : γk = ν / ((L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (L₁ * ‖xk - xHatPrev‖)) := by
      dsimp only [γk, xk, xHatPrev]; rw [pegGamma_def, pegStepsize_of_eq_one rfl]
    have hxHat_eq : xHat = hilbertProjection U hne hcomp hconv (xk - γk • F xHatPrev) := by
      dsimp only [xHat, xk, xHatPrev, γk]; rw [pegExtrap_def]
    rw [cNu_of_eq_one rfl]
    change γk * ‖F xHat - F xHatPrev‖ ≤ ν * Real.exp ν * ‖xHat - xHatPrev‖
    rwa [← hγ_eq, ← hxHat_eq] at h1
  · have hα0 := hF.alpha_pos; have hL₀ := hF.L0_nonneg
    have hp : 0 < l0l1Exp α := l0l1Exp_pos hα0 hα
    rw [cNu_of_ne_one hα.ne]
    let K₀ := l0l1K0 α L₀; let K₁ := l0l1K1 α L₁; let K₂ := l0l1K2 α L₁
    let s := pegAuxS α L₁ ν F xk xHatPrev
    let D := K₀ + K₁ * ‖F xHatPrev‖ ^ α + K₂ * s ^ l0l1Exp α
    have hK₀ := l0l1K0_nonneg α hL₀; have hK₁_pos := l0l1K1_pos α hL₁
    have hK₂ := l0l1K2_nonneg hα.le hL₁.le
    have hs_nn : 0 ≤ s := by dsimp only [s]; rw [pegAuxS_def]; positivity
    have hγ_eq : γk = ν / D := by
      dsimp only [γk, xk, xHatPrev, D, K₀, K₁, K₂, s]
      rw [pegGamma_def, pegStepsize_of_ne_one hα.ne]
    change γk * ‖F xHat - F xHatPrev‖ ≤ ν * ‖xHat - xHatPrev‖
    rcases eq_or_lt_of_le (show 0 ≤ D by positivity) with hD0 | hD_pos
    · rw [hγ_eq, ← hD0, div_zero, zero_mul]; positivity
    · have hγ_pos : 0 < γk := by rw [hγ_eq]; positivity
      have hhalf := peg_half_step_diff_le hne hcomp hconv hx0 hγ_pos.le
      have hstep_s : ‖xHat - xHatPrev‖ ≤ s := by
        dsimp only [s]; rw [pegAuxS_def]
        have hγF : γk * ‖F xHatPrev‖ ≤ (ν / K₁) * ‖F xHatPrev‖ ^ (1 - α) := by
          rcases eq_or_lt_of_le (norm_nonneg (F xHatPrev)) with hF0 | hF_pos
          · rw [← hF0, mul_zero, Real.zero_rpow (sub_pos.mpr hα).ne', mul_zero]
          · have hK1F_le : K₁ * ‖F xHatPrev‖ ^ α ≤ D := by
              dsimp only [D]
              have : 0 ≤ K₀ + K₂ * s ^ l0l1Exp α := by positivity
              linarith
            have hγ_le : γk ≤ ν / (K₁ * ‖F xHatPrev‖ ^ α) := by
              rw [hγ_eq]; exact div_le_div_of_nonneg_left hν.le (by positivity) hK1F_le
            calc
              γk * ‖F xHatPrev‖ ≤ (ν / (K₁ * ‖F xHatPrev‖ ^ α)) * ‖F xHatPrev‖ :=
                mul_le_mul_of_nonneg_right hγ_le hF_pos.le
              _ = (ν / K₁) * ‖F xHatPrev‖ ^ (1 - α) := by
                rw [div_mul_rpow_alpha_cancel hK₁_pos.ne' hF_pos]; ring
        linarith
      have hlip := hF.norm_sub_le_rpow hconv hα hxHat hxPrev
      have hcoef_le : K₀ + K₁ * ‖F xHatPrev‖ ^ α + K₂ * ‖xHat - xHatPrev‖ ^ l0l1Exp α ≤ D := by
        dsimp only [D]
        have := Real.rpow_le_rpow (norm_nonneg _) hstep_s hp.le
        nlinarith
      calc
        γk * ‖F xHat - F xHatPrev‖ ≤ γk * (D * ‖xHat - xHatPrev‖) :=
          mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _))) hγ_pos.le
        _ = ν * ‖xHat - xHatPrev‖ := by rw [hγ_eq, ← mul_assoc, div_mul_cancel₀ _ hD_pos.ne']

/-- Combined step-Lipschitz analogue for both Extragradient and Past Extragradient adaptive
stepsizes when $L_1 > 0$ and $\nu \in (0, 1)$. -/
theorem lipschitz_analogue {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) {x0 : E} (hx0 : x0 ∈ U)
    (hν0 : 0 < ν) (hν1 : ν < 1) (k : ℕ) :
    egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ‖F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k) -
          F (egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)‖ ≤
      cNu α ν *
        ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ∧
    pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ‖F (pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k) -
          F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)‖ ≤
      cNu α ν *
        ‖pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ :=
  ⟨eg_lipschitz_analogue hne hcomp hconv hF hx0 hν0 hν1 k,
    peg_lipschitz_analogue hne hcomp hconv hF hL₁ hx0 hν0 k⟩

end LipschitzAnalogues

/-! ### Uniform Stepsize Lower Bounds for Extragradient and Past Extragradient -/

section NormLowerBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Strict positivity of the uniform Extragradient stepsize lower bound $\underline{\gamma}$ when
$\alpha \le 1$, $L_0 \ge 0$, $L_1 > 0$, $\nu > 0$, and either $L_0 > 0$ or $F(x^*) \neq 0$. -/
theorem egLowerGamma_pos {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hα1 : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hν : 0 < ν)
    (hpos : 0 < L₀ ∨ F xStar ≠ 0) :
    0 < egLowerGamma α L₀ L₁ ν F x0 xStar := by
  rw [egLowerGamma_def]
  split_ifs with hα
  · have hM1_ge : ‖F xStar‖ ≤ egM1 L₀ L₁ F x0 xStar := by
      rw [egM1_def]
      have : 0 ≤ ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) * Real.exp (L₁ * ‖x0 - xStar‖) := by
        positivity
      linarith
    have hden : 0 < L₀ + L₁ * egM1 L₀ L₁ F x0 xStar := by
      rcases hpos with h0 | hne0
      · have := (norm_nonneg _).trans hM1_ge; positivity
      · have := (norm_pos_iff.mpr hne0).trans_le hM1_ge; positivity
    exact div_pos hν hden
  · have hK₀ := l0l1K0_nonneg α hL₀; have hK₁_pos := l0l1K1_pos α hL₁
    have hK₂ := l0l1K2_nonneg hα1 hL₁.le
    have hA_pos : 0 < egAuxA α L₁ := by rw [egAuxA_def]; positivity
    have hM_ge : ‖F xStar‖ ≤ egMAlpha α L₀ L₁ F x0 xStar := by
      rw [egMAlpha_def]
      have : 0 ≤ ‖x0 - xStar‖ * (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α +
          l0l1K2 α L₁ * ‖x0 - xStar‖ ^ l0l1Exp α) := by positivity
      linarith
    have hM_nn := (norm_nonneg _).trans hM_ge
    have hden : 0 < 2 * l0l1K0 α L₀ + egAuxA α L₁ * (egMAlpha α L₀ L₁ F x0 xStar) ^ α := by
      rcases hpos with h0 | hne0
      · have := l0l1K0_pos α h0; positivity
      · have := Real.rpow_pos_of_pos ((norm_pos_iff.mpr hne0).trans_le hM_ge) α; positivity
    exact div_pos hν hden

/-- Strict positivity of the uniform Past Extragradient stepsize lower bound
$\underline{\gamma} = \nu / \Delta$ when $\alpha \le 1$, $L_0 \ge 0$, $L_1 > 0$, $\nu > 0$,
$C_\nu < 1$, and either $L_0 > 0$ or $F(x^*) \neq 0$. -/
theorem pegLowerGamma_pos {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hα1 : α ≤ 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hν : 0 < ν) (hcNu : cNu α ν < 1)
    (hpos : 0 < L₀ ∨ F xStar ≠ 0) :
    0 < pegLowerGamma α L₀ L₁ ν F x0 xStar := by
  rw [pegLowerGamma_def, pegDelta_def]
  split_ifs with hα
  · have hM1_ge : ‖F xStar‖ ≤ pegM1 L₀ L₁ F x0 xStar := by
      rw [pegM1_def]
      have : 0 ≤ Real.sqrt 2 * ‖x0 - xStar‖ * (L₀ + L₁ * ‖F xStar‖) *
          Real.exp (Real.sqrt 2 * L₁ * ‖x0 - xStar‖) := by positivity
      linarith
    have hd0 : 0 < L₀ + L₁ * pegM1 L₀ L₁ F x0 xStar := by
      rcases hpos with h0 | hne0
      · have := (norm_nonneg _).trans hM1_ge; positivity
      · have := (norm_pos_iff.mpr hne0).trans_le hM1_ge; positivity
    exact div_pos hν (mul_pos hd0 (Real.exp_pos _))
  · have h1ν : 0 < 1 - ν := sub_pos.mpr (nu_lt_one_of_cNu_lt_one hν hcNu)
    have hK₀ := l0l1K0_nonneg α hL₀; have hK₁_pos := l0l1K1_pos α hL₁
    have hK₂ := l0l1K2_nonneg hα1 hL₁.le
    have hQ_pos : 0 < pegQAlpha α L₁ ν := by
      rw [pegQAlpha_def]
      have := Real.rpow_pos_of_pos (div_pos hν hK₁_pos) (l0l1Exp α); positivity
    have hQp := Real.rpow_pos_of_pos hQ_pos (l0l1Exp α)
    have hM_ge : ‖F xStar‖ ≤ pegMAlpha α L₀ L₁ F x0 xStar := by
      rw [pegMAlpha_def]
      have : 0 ≤ Real.sqrt 2 * ‖x0 - xStar‖ * (l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xStar‖ ^ α +
          l0l1K2 α L₁ * (Real.sqrt 2 * ‖x0 - xStar‖) ^ l0l1Exp α) := by positivity
      linarith
    have hM_nn := (norm_nonneg _).trans hM_ge
    have hden : 0 < l0l1K0 α L₀ +
        (l0l1K1 α L₁ + l0l1K2 α L₁ * (pegQAlpha α L₁ ν) ^ l0l1Exp α) *
          (pegMAlpha α L₀ L₁ F x0 xStar) ^ α := by
      rcases hpos with h0 | hne0
      · have := l0l1K0_pos α h0; positivity
      · have := Real.rpow_pos_of_pos ((norm_pos_iff.mpr hne0).trans_le hM_ge) α; positivity
    exact div_pos hν hden

end NormLowerBounds

section StepsizeLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a nontrivial convex set $U$, any $\mu$-strongly monotone $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz operator with $\mu > 0$ satisfies either $L_0 > 0$ or $F(x) \neq 0$ at
every $x \in U$. -/
theorem pos_or_ne_zero_of_stronglyMonotone {U : Set E} {α L₀ L₁ μ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hnt : U.Nontrivial) (hF : IsL0L1LipschitzOn U α L₀ L₁ F)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 < μ) :
    0 < L₀ ∨ ∀ x ∈ U, F x ≠ 0 := by
  rcases eq_or_lt_of_le hF.L0_nonneg with rfl | hL₀
  · refine Or.inr fun x hx hFx ↦ ?_
    rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
    · have h := mu_le_of_stronglyMonotone_one hU hnt hF hsm hx
      rw [hFx, norm_zero, mul_zero, add_zero] at h; linarith
    · have h := mu_le_of_stronglyMonotone_lt_one hU hnt hF hα hsm hx
      rw [show l0l1K0 α 0 = 0 by simp [l0l1K0_def], hFx, norm_zero,
        Real.zero_rpow hF.alpha_pos.ne', mul_zero, add_zero] at h
      linarith
  · exact Or.inl hL₀

/-- Strict positivity of `egLowerGamma` for any $\mu$-strongly monotone $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz operator with $\mu > 0$ on a nontrivial convex set $U$. -/
theorem egLowerGamma_pos_of_stronglyMonotone {U : Set E} {α L₀ L₁ ν μ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hnt : U.Nontrivial) (hF : IsL0L1LipschitzOn U α L₀ L₁ F)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 < μ) (hL₁ : 0 < L₁) (hν : 0 < ν)
    (x0 : E) {xStar : E} (hxStar : xStar ∈ U) :
    0 < egLowerGamma α L₀ L₁ ν F x0 xStar :=
  egLowerGamma_pos hF.alpha_le_one hF.L0_nonneg hL₁ hν
    ((pos_or_ne_zero_of_stronglyMonotone hU hnt hF hsm hμ).imp_right fun h ↦ h xStar hxStar)

/-- Uniform Extragradient stepsize lower bound $\underline{\gamma} \le \gamma_{k, \mathrm{EG}}$
whenever $\|x_k - x^*\| \le \|x_0 - x^*\|$ for all $k$. -/
theorem eg_stepsize_lower_bound {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hL₁ : 0 < L₁) (hdenom : 0 < L₀ ∨ ∀ x ∈ U, F x ≠ 0) (hν : 0 < ν)
    (hbdd : ∀ k, ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ≤ ‖x0 - xStar‖) (k : ℕ) :
    egLowerGamma α L₀ L₁ ν F x0 xStar ≤ egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k := by
  let xk := egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hxk : xk ∈ U := egSeq_mem hne hcomp hconv α L₀ L₁ ν F hx0 k
  have hpos_xk : 0 < L₀ ∨ F xk ≠ 0 := hdenom.imp_right fun h ↦ h xk hxk
  rw [egGamma_def]
  rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
  · rw [egLowerGamma_of_eq_one rfl, egStepsize_of_eq_one rfl]
    have hFk : ‖F xk‖ ≤ egM1 L₀ L₁ F x0 xStar := by
      rw [egM1_def]
      exact norm_F_le_of_dist_le_one hconv hF hxk hxStar (hbdd k)
    have hsmall_pos : 0 < L₀ + L₁ * ‖F xk‖ := by
      have := hF.L0_nonneg
      rcases hpos_xk with h0 | hne0
      · positivity
      · have := norm_pos_iff.mpr hne0; positivity
    exact div_le_div_of_nonneg_left hν.le hsmall_pos (by nlinarith)
  · rw [egLowerGamma_of_ne_one hα.ne, egStepsize_of_ne_one hα.ne]
    have hα0 := hF.alpha_pos; have hK₀ := l0l1K0_nonneg α hF.L0_nonneg
    have hK₁_pos := l0l1K1_pos α hL₁; have hK₂ := l0l1K2_nonneg hα.le hL₁.le
    have hA_pos : 0 < egAuxA α L₁ := by rw [egAuxA_def]; positivity
    have hFk : ‖F xk‖ ≤ egMAlpha α L₀ L₁ F x0 xStar := by
      rw [egMAlpha_def]
      exact norm_F_le_of_dist_le_lt_one hconv hF hα hxk hxStar (hbdd k)
    have hFk_pow := Real.rpow_le_rpow (norm_nonneg _) hFk hα0.le
    have hsmall_pos : 0 < 2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F xk‖ ^ α := by
      rcases hpos_xk with h0 | hne0
      · have := l0l1K0_pos α h0; positivity
      · have := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne0) α; positivity
    exact div_le_div_of_nonneg_left hν.le hsmall_pos (by nlinarith)

/-- Strict positivity of every Extragradient stepsize $\gamma_{k, \mathrm{EG}}$ on bounded
trajectories. -/
theorem egGamma_pos_of_bdd {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hL₁ : 0 < L₁) (hdenom : 0 < L₀ ∨ ∀ x ∈ U, F x ≠ 0) (hν : 0 < ν)
    (hbdd : ∀ k, ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ≤ ‖x0 - xStar‖) (k : ℕ) :
    0 < egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k :=
  (egLowerGamma_pos hF.alpha_le_one hF.L0_nonneg hL₁ hν
    (hdenom.imp_right fun h ↦ h xStar hxStar)).trans_le
    (eg_stepsize_lower_bound hne hcomp hconv hF hx0 hxStar hL₁ hdenom hν hbdd k)

/-- Uniform Extragradient stepsize lower bound for $\mu$-strongly monotone operators with
$\mu > 0$ on a nontrivial convex set $U$. -/
theorem eg_stepsize_lower_bound_of_stronglyMonotone {U : Set E} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) (hnt : U.Nontrivial)
    {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U) (hL₁ : 0 < L₁) (hν : 0 < ν)
    (hbdd : ∀ k, ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ≤ ‖x0 - xStar‖) (k : ℕ) :
    egLowerGamma α L₀ L₁ ν F x0 xStar ≤ egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k :=
  eg_stepsize_lower_bound hne hcomp hconv hF hx0 hxStar hL₁
    (pos_or_ne_zero_of_stronglyMonotone hconv hnt hF hsm hμ) hν hbdd k

/-- Strict positivity of `pegLowerGamma` for any $\mu$-strongly monotone $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz operator with $\mu > 0$ on a nontrivial convex set $U$. -/
theorem pegLowerGamma_pos_of_stronglyMonotone {U : Set E} {α L₀ L₁ ν μ : ℝ} {F : E → E}
    (hU : Convex ℝ U) (hnt : U.Nontrivial) (hF : IsL0L1LipschitzOn U α L₀ L₁ F)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 < μ) (hL₁ : 0 < L₁)
    (hν : 0 < ν) (hcNu : cNu α ν < 1) (x0 : E) {xStar : E} (hxStar : xStar ∈ U) :
    0 < pegLowerGamma α L₀ L₁ ν F x0 xStar :=
  pegLowerGamma_pos hF.alpha_le_one hF.L0_nonneg hL₁ hν hcNu
    ((pos_or_ne_zero_of_stronglyMonotone hU hnt hF hsm hμ).imp_right fun h ↦ h xStar hxStar)

/-- Squared-distance bound $\|\hat{x}_{k-1} - x^*\|^2 \le 2 \|x_0 - x^*\|^2$ on Past Extragradient
stored extrapolates whenever $R_k(x^*) \le R_0(x^*)$ for all $k$. -/
theorem pegPrevExtrap_norm_sub_sq_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hR : ∀ k, pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0) (k : ℕ) :
    ‖pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ^ 2 ≤ 2 * ‖x0 - xStar‖ ^ 2 := by
  have hRk := hR k
  rw [pegLyapunov_def, pegLyapunov_zero] at hRk
  have h2 := norm_add_sq_le_two_mul
    (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)
    (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar)
  rw [sub_add_sub_cancel, norm_sub_rev (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)
    (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)] at h2
  linarith

private lemma pegPrevExtrap_norm_sub_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hR : ∀ k, pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0) (k : ℕ) :
    ‖pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - xStar‖ ≤ Real.sqrt 2 * ‖x0 - xStar‖ := by
  have hsq := pegPrevExtrap_norm_sub_sq_le hne hcomp hconv hR k
  rw [show 2 * ‖x0 - xStar‖ ^ 2 = (Real.sqrt 2 * ‖x0 - xStar‖) ^ 2 by
    rw [mul_pow, Real.sq_sqrt zero_le_two]] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

private lemma peg_norm_F_prevExtrap_le_one {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hR : ∀ k, pegLyapunov U hne hcomp hconv 1 L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv 1 L₀ L₁ ν F x0 xStar 0) (k : ℕ) :
    ‖F (pegPrevExtrap U hne hcomp hconv 1 L₀ L₁ ν F x0 k)‖ ≤ pegM1 L₀ L₁ F x0 xStar := by
  have h := norm_F_le_of_dist_le_one hconv hF
    (pegPrevExtrap_mem hne hcomp hconv 1 L₀ L₁ ν F hx0 k) hxStar
    (pegPrevExtrap_norm_sub_le hne hcomp hconv hR k)
  rw [pegM1_def, show Real.sqrt 2 * L₁ * ‖x0 - xStar‖ = L₁ * (Real.sqrt 2 * ‖x0 - xStar‖) by ring]
  linarith

private lemma peg_norm_F_prevExtrap_le_lt_one {U : Set E} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hα : α < 1) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hR : ∀ k, pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0) (k : ℕ) :
    ‖F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)‖ ≤ pegMAlpha α L₀ L₁ F x0 xStar := by
  have h := norm_F_le_of_dist_le_lt_one hconv hF hα
    (pegPrevExtrap_mem hne hcomp hconv α L₀ L₁ ν F hx0 k) hxStar
    (pegPrevExtrap_norm_sub_le hne hcomp hconv hR k)
  rw [pegMAlpha_def]; linarith

private lemma peg_prev_step_recurrence_bound {d : ℕ → ℝ} {C M : ℝ}
    (hd0 : d 0 = 0) (hC0 : 0 ≤ C) (hC1 : C < 1) (hM : 0 ≤ M)
    (hstep : ∀ k, d (k + 1) ≤ C * (d k + M)) (k : ℕ) :
    d k ≤ C * M / (1 - C) := by
  have h1C : 0 < 1 - C := sub_pos.mpr hC1
  induction k with
  | zero => rw [hd0]; positivity
  | succ m ihm =>
    calc
      d (m + 1) ≤ C * (C * M / (1 - C) + M) :=
        (hstep m).trans (mul_le_mul_of_nonneg_left (by linarith) hC0)
      _ = C * M / (1 - C) := by field_simp [h1C.ne']; ring

private lemma peg_next_prev_step_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) {x0 : E} (hx0 : x0 ∈ U)
    (hν : 0 < ν) (k : ℕ) :
    ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) -
        pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1)‖ ≤
      cNu α ν *
        (‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
            pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ +
          pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
            ‖F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)‖) := by
  have hγ_nn := pegGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hL₁.le hν.le F x0 k
  rw [pegSeq_succ, pegPrevExtrap_succ, pegExtrap_def]
  have hp := norm_hilbertProjection_sub_le hne hcomp hconv
    (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
      pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
        F (hilbertProjection U hne hcomp hconv
          (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
            pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
              F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k))))
    (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
      pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
        F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k))
  rw [← pegExtrap_def] at hp ⊢
  have hsub : (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
      pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
        F (pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)) -
      (pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
        pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
          F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k)) =
      -(pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k •
        (F (pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k) -
          F (pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k))) := by
    rw [smul_sub]; abel
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ_nn] at hp
  exact hp.trans ((peg_lipschitz_analogue hne hcomp hconv hF hL₁ hx0 hν k).trans
    (mul_le_mul_of_nonneg_left (peg_half_step_diff_le hne hcomp hconv hx0 hγ_nn)
      (cNu_nonneg hν.le)))

/-- Uniform upper bound $\|x_k - \hat{x}_{k-1}\| \le \frac{\nu^2 e^\nu}{L_1 (1 - \nu e^\nu)}$ for
$1$-symmetric $(L_0, L_1)$-Lipschitz Past Extragradient iterates when $\nu e^\nu < 1$. -/
theorem peg_prev_step_norm_le_one {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsL0L1LipschitzOn U 1 L₀ L₁ F) (hL₁ : 0 < L₁) {x0 : E} (hx0 : x0 ∈ U)
    (hν : 0 < ν) (hcNu : ν * Real.exp ν < 1) (k : ℕ) :
    ‖pegSeq U hne hcomp hconv 1 L₀ L₁ ν F x0 k -
        pegPrevExtrap U hne hcomp hconv 1 L₀ L₁ ν F x0 k‖ ≤
      ν ^ 2 * Real.exp ν / (L₁ * (1 - ν * Real.exp ν)) := by
  let d : ℕ → ℝ := fun j ↦
    ‖pegSeq U hne hcomp hconv 1 L₀ L₁ ν F x0 j - pegPrevExtrap U hne hcomp hconv 1 L₀ L₁ ν F x0 j‖
  have hd0 : d 0 = 0 := by simp [d]
  have hstep : ∀ j, d (j + 1) ≤ (ν * Real.exp ν) * (d j + ν / L₁) := fun j ↦ by
    have h1 := peg_next_prev_step_le hne hcomp hconv hF hL₁ hx0 hν j
    rw [cNu_of_eq_one rfl] at h1
    let xPrev := pegPrevExtrap U hne hcomp hconv 1 L₀ L₁ ν F x0 j
    have hγF : pegGamma U hne hcomp hconv 1 L₀ L₁ ν F x0 j * ‖F xPrev‖ ≤ ν / L₁ := by
      rw [pegGamma_def, pegStepsize_of_eq_one rfl]
      rcases eq_or_lt_of_le (norm_nonneg (F xPrev)) with hF0 | hF_pos
      · rw [← hF0, mul_zero]; positivity
      · have hL₀ := hF.L0_nonneg
        have hd_nn : 0 ≤ d j := norm_nonneg _
        have hden : L₁ * ‖F xPrev‖ ≤ (L₀ + L₁ * ‖F xPrev‖) * Real.exp (L₁ * d j) :=
          (by linarith : L₁ * ‖F xPrev‖ ≤ (L₀ + L₁ * ‖F xPrev‖) * 1).trans
            (mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity))
        exact (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hν.le (by positivity) hden) hF_pos.le).trans_eq
          (by field_simp [hL₁.ne', hF_pos.ne'])
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hrec := peg_prev_step_recurrence_bound hd0 (by positivity) hcNu (by positivity) hstep k
  have h1c : 1 - ν * Real.exp ν ≠ 0 := (sub_pos.mpr hcNu).ne'
  exact hrec.trans_eq (by field_simp [hL₁.ne', h1c])

/-- Uniform upper bound on $\|x_k - \hat{x}_{k-1}\|$ for Past Extragradient iterates on bounded
Lyapunov trajectories $R_k(x^*) \le R_0(x^*)$ when $C_\nu < 1$. -/
theorem peg_prev_step_norm_le {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hν : 0 < ν) (hcNu : cNu α ν < 1)
    (hR : ∀ k, pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0) (k : ℕ) :
    ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
        pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ≤
      if α = 1 then ν ^ 2 * Real.exp ν / (L₁ * (1 - ν * Real.exp ν))
      else ν ^ 2 * (pegMAlpha α L₀ L₁ F x0 xStar) ^ (1 - α) /
        ((l0l1K1 α L₁ + l0l1K2 α L₁ * (ν / l0l1K1 α L₁) ^ l0l1Exp α) * (1 - ν)) := by
  rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
  · simp only [↓reduceIte]
    rw [cNu_of_eq_one rfl] at hcNu
    exact peg_prev_step_norm_le_one hne hcomp hconv hF hL₁ hx0 hν hcNu k
  · simp only [hα.ne, ↓reduceIte]
    have hα0 := hF.alpha_pos; have h1α : 0 < 1 - α := sub_pos.mpr hα
    have hp := l0l1Exp_pos hα0 hα
    have hν1 : ν < 1 := by rwa [cNu_of_ne_one hα.ne] at hcNu
    let K₀ := l0l1K0 α L₀; let K₁ := l0l1K1 α L₁; let K₂ := l0l1K2 α L₁
    let Mbar := pegMAlpha α L₀ L₁ F x0 xStar
    let denomK := K₁ + K₂ * (ν / K₁) ^ l0l1Exp α
    let Mstep := ν * Mbar ^ (1 - α) / denomK
    have hK₀ := l0l1K0_nonneg α hF.L0_nonneg; have hK₁_pos := l0l1K1_pos α hL₁
    have hK₂_pos := l0l1K2_pos hα hL₁
    have hdenomK_pos : 0 < denomK := by
      dsimp only [denomK]
      have := Real.rpow_pos_of_pos (div_pos hν hK₁_pos) (l0l1Exp α); positivity
    have hMbar_nn : 0 ≤ Mbar := (norm_nonneg _).trans
      (peg_norm_F_prevExtrap_le_lt_one hne hcomp hconv hF hα hx0 hxStar hR 0)
    have hMstep_nn : 0 ≤ Mstep := by dsimp only [Mstep]; positivity
    let d : ℕ → ℝ := fun j ↦
      ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 j -
        pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 j‖
    have hd0 : d 0 = 0 := by simp [d]
    have hstep : ∀ j, d (j + 1) ≤ ν * (d j + Mstep) := fun j ↦ by
      have h1 := peg_next_prev_step_le hne hcomp hconv hF hL₁ hx0 hν j
      rw [cNu_of_ne_one hα.ne] at h1
      let xPrev := pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 j
      let xj := pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 j
      have hF_le : ‖F xPrev‖ ≤ Mbar :=
        peg_norm_F_prevExtrap_le_lt_one hne hcomp hconv hF hα hx0 hxStar hR j
      have hγF : pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 j * ‖F xPrev‖ ≤ Mstep := by
        rw [pegGamma_def, pegStepsize_of_ne_one hα.ne]
        rcases eq_or_lt_of_le (norm_nonneg (F xPrev)) with hF0 | hF_pos
        · rw [← hF0, mul_zero]; exact hMstep_nn
        · have hs_ge : (ν / K₁) * ‖F xPrev‖ ^ (1 - α) ≤ pegAuxS α L₁ ν F xj xPrev := by
            rw [pegAuxS_def]; linarith [norm_nonneg (xj - xPrev)]
          have h1α_p : (1 - α) * l0l1Exp α = α := by rw [l0l1Exp_def]; field_simp [h1α.ne']
          have hs_pow : (ν / K₁) ^ l0l1Exp α * ‖F xPrev‖ ^ α ≤
              (pegAuxS α L₁ ν F xj xPrev) ^ l0l1Exp α := by
            calc
              (ν / K₁) ^ l0l1Exp α * ‖F xPrev‖ ^ α
                = ((ν / K₁) * ‖F xPrev‖ ^ (1 - α)) ^ l0l1Exp α := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    ← Real.rpow_mul hF_pos.le, h1α_p]
              _ ≤ (pegAuxS α L₁ ν F xj xPrev) ^ l0l1Exp α :=
                  Real.rpow_le_rpow (by positivity) hs_ge hp.le
          have hden_ge : denomK * ‖F xPrev‖ ^ α ≤
              K₀ + K₁ * ‖F xPrev‖ ^ α + K₂ * (pegAuxS α L₁ ν F xj xPrev) ^ l0l1Exp α := by
            dsimp only [denomK]; nlinarith
          have hfα_pos : 0 < ‖F xPrev‖ ^ α := Real.rpow_pos_of_pos hF_pos α
          calc
            ν / (K₀ + K₁ * ‖F xPrev‖ ^ α + K₂ * (pegAuxS α L₁ ν F xj xPrev) ^ l0l1Exp α) *
                ‖F xPrev‖
              ≤ ν / (denomK * ‖F xPrev‖ ^ α) * ‖F xPrev‖ :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_left hν.le (by positivity) hden_ge) hF_pos.le
            _ = ν * ‖F xPrev‖ ^ (1 - α) / denomK :=
                div_mul_rpow_alpha_cancel hdenomK_pos.ne' hF_pos
            _ ≤ Mstep := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hF_pos.le hF_le h1α.le) hν.le)
                hdenomK_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hν.le)
    have hrec := peg_prev_step_recurrence_bound hd0 hν.le hν1 hMstep_nn hstep k
    have h1ν : 1 - ν ≠ 0 := (sub_pos.mpr hν1).ne'
    exact hrec.trans_eq (by
      have hdK : l0l1K1 α L₁ + l0l1K2 α L₁ * (ν / l0l1K1 α L₁) ^ l0l1Exp α ≠ 0 := hdenomK_pos.ne'
      dsimp only [Mstep, denomK, Mbar, K₁, K₂]
      field_simp [hdK, h1ν])

/-- Uniform Past Extragradient stepsize lower bound $\underline{\gamma} \le
\gamma_{k, \mathrm{PEG}}$ on bounded Lyapunov trajectories $R_k(x^*) \le R_0(x^*)$ when
$C_\nu < 1$. -/
theorem peg_stepsize_lower_bound {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hdenom : 0 < L₀ ∨ ∀ x ∈ U, F x ≠ 0) (hν : 0 < ν) (hcNu : cNu α ν < 1)
    (hR : ∀ k, pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0) (k : ℕ) :
    pegLowerGamma α L₀ L₁ ν F x0 xStar ≤ pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k := by
  let xk := pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k
  let xHatPrev := pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k
  have hxPrev : xHatPrev ∈ U := pegPrevExtrap_mem hne hcomp hconv α L₀ L₁ ν F hx0 k
  have hpos_x : 0 < L₀ ∨ F xHatPrev ≠ 0 := hdenom.imp_right fun h ↦ h xHatPrev hxPrev
  have hd_step := peg_prev_step_norm_le hne hcomp hconv hF hL₁ hx0 hxStar hν hcNu hR k
  rw [pegGamma_def]
  rcases eq_or_lt_of_le hF.alpha_le_one with rfl | hα
  · simp only [↓reduceIte] at hd_step
    rw [pegLowerGamma_of_eq_one rfl, pegStepsize_of_eq_one rfl]
    have hF_le := peg_norm_F_prevExtrap_le_one hne hcomp hconv hF hx0 hxStar hR k
    have hcNu1 : ν * Real.exp ν < 1 := by rwa [cNu_of_eq_one rfl] at hcNu
    have h1c : 0 < 1 - ν * Real.exp ν := sub_pos.mpr hcNu1
    have hexp_le : Real.exp (L₁ * ‖xk - xHatPrev‖) ≤
        Real.exp (ν ^ 2 * Real.exp ν / (1 - ν * Real.exp ν)) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hd_step hL₁.le).trans_eq
        (by field_simp [hL₁.ne', h1c.ne']))
    have hd0_pos : 0 < L₀ + L₁ * ‖F xHatPrev‖ := by
      have := hF.L0_nonneg
      rcases hpos_x with h0 | hne0
      · positivity
      · have := norm_pos_iff.mpr hne0; positivity
    exact div_le_div_of_nonneg_left hν.le (mul_pos hd0_pos (Real.exp_pos _))
      (mul_le_mul (by nlinarith) hexp_le (Real.exp_nonneg _) (by nlinarith))
  · simp only [hα.ne, ↓reduceIte] at hd_step
    rw [pegLowerGamma_of_ne_one hα.ne, pegStepsize_of_ne_one hα.ne]
    have hα0 := hF.alpha_pos; have h1α : 0 < 1 - α := sub_pos.mpr hα
    have hp := l0l1Exp_pos hα0 hα
    have h1ν : 0 < 1 - ν := sub_pos.mpr (nu_lt_one_of_cNu_lt_one hν hcNu)
    have hK₀ := l0l1K0_nonneg α hF.L0_nonneg; have hK₁_pos := l0l1K1_pos α hL₁
    have hK₂ := l0l1K2_nonneg hα.le hL₁.le
    let Mbar := pegMAlpha α L₀ L₁ F x0 xStar
    have hF_le : ‖F xHatPrev‖ ≤ Mbar :=
      peg_norm_F_prevExtrap_le_lt_one hne hcomp hconv hF hα hx0 hxStar hR k
    have hMbar_nn : 0 ≤ Mbar := (norm_nonneg _).trans hF_le
    have hQ_nn : 0 ≤ pegQAlpha α L₁ ν := by
      rw [pegQAlpha_def]
      have : 0 ≤ (ν / l0l1K1 α L₁) ^ l0l1Exp α := by positivity
      positivity
    have hs_nn : 0 ≤ pegAuxS α L₁ ν F xk xHatPrev := by rw [pegAuxS_def]; positivity
    have hs_le : pegAuxS α L₁ ν F xk xHatPrev ≤ pegQAlpha α L₁ ν * Mbar ^ (1 - α) := by
      rw [pegAuxS_def, pegQAlpha_def]
      have hterm2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hF_le h1α.le) (show 0 ≤ ν / l0l1K1 α L₁ by positivity)
      have heq_q :
          ν ^ 2 * Mbar ^ (1 - α) /
              ((l0l1K1 α L₁ + l0l1K2 α L₁ * (ν / l0l1K1 α L₁) ^ l0l1Exp α) * (1 - ν)) +
            (ν / l0l1K1 α L₁) * Mbar ^ (1 - α) =
          (ν ^ 2 / ((1 - ν) * (l0l1K1 α L₁ + l0l1K2 α L₁ * (ν / l0l1K1 α L₁) ^ l0l1Exp α)) +
            ν / l0l1K1 α L₁) * Mbar ^ (1 - α) := by ring
      linarith
    have h1α_p : (1 - α) * l0l1Exp α = α := by rw [l0l1Exp_def]; field_simp [h1α.ne']
    have hs_pow_le : (pegAuxS α L₁ ν F xk xHatPrev) ^ l0l1Exp α ≤
        (pegQAlpha α L₁ ν) ^ l0l1Exp α * Mbar ^ α :=
      (Real.rpow_le_rpow hs_nn hs_le hp.le).trans_eq
        (by rw [Real.mul_rpow hQ_nn (by positivity), ← Real.rpow_mul hMbar_nn, h1α_p])
    have hF_pow := Real.rpow_le_rpow (norm_nonneg _) hF_le hα0.le
    have hsmall_pos : 0 < l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xHatPrev‖ ^ α +
        l0l1K2 α L₁ * (pegAuxS α L₁ ν F xk xHatPrev) ^ l0l1Exp α := by
      rcases hpos_x with h0 | hne0
      · have := l0l1K0_pos α h0; positivity
      · have := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne0) α; positivity
    exact div_le_div_of_nonneg_left hν.le hsmall_pos (by nlinarith)

/-- Uniform Past Extragradient stepsize lower bound for $\mu$-strongly monotone operators with
$\mu > 0$ on a nontrivial convex set $U$. -/
theorem peg_stepsize_lower_bound_of_stronglyMonotone {U : Set E} (hne : U.Nonempty)
    (hcomp : IsComplete U) (hconv : Convex ℝ U) (hnt : U.Nontrivial)
    {α L₀ L₁ ν μ : ℝ} {F : E → E} {x0 xStar : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 < μ) (hL₁ : 0 < L₁) (hx0 : x0 ∈ U) (hxStar : xStar ∈ U)
    (hν : 0 < ν) (hcNu : cNu α ν < 1)
    (hR : ∀ k, pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar k ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 xStar 0) (k : ℕ) :
    pegLowerGamma α L₀ L₁ ν F x0 xStar ≤ pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k :=
  peg_stepsize_lower_bound hne hcomp hconv hF hL₁ hx0 hxStar
    (pos_or_ne_zero_of_stronglyMonotone hconv hnt hF hsm hμ) hν hcNu hR k

end StepsizeLowerBounds

/-! ### Specialized Descent Inequalities for Extragradient and Past Extragradient -/

section DescentLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step Extragradient descent inequality for $\mu$-strongly monotone $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz operators with adaptive stepsizes and $\nu \in (0, 1)$. -/
theorem eg_descent {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    {α L₀ L₁ ν μ β : ℝ} {F : E → E} {x0 y : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hsm : IsStronglyMonotoneOperatorOn U μ F)
    (hμ : 0 ≤ μ) (hx0 : x0 ∈ U) (hy : y ∈ U) (hν0 : 0 < ν) (hν1 : ν < 1) (hβ : 0 < β) (k : ℕ) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) - y‖ ^ 2 ≤
      (1 - 2 * egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ / (1 + β)) *
        ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - y‖ ^ 2 -
      (1 - cNu α ν ^ 2 - 2 * egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ / β) *
        ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
      2 * egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ⟪F y, egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - y⟫ := by
  have hγ :=
    egGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hF.L1_nonneg hν0.le F x0 k
  have hlip := eg_lipschitz_analogue hne hcomp hconv hF hx0 hν0 hν1 k
  rw [norm_sub_rev (F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)), egExtrap_def] at hlip
  have h := eg_step_predescent_strong hne hcomp hconv hsm hμ hy hγ hβ hlip
  dsimp only at h
  rwa [← egExtrap_def, ← egSeq_succ] at h

/-- Single-step Extragradient descent inequality for monotone $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz operators with adaptive stepsizes and $\nu \in (0, 1)$. -/
theorem eg_monotone_descent {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 y : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hy : y ∈ U) (hν0 : 0 < ν) (hν1 : ν < 1) (k : ℕ) :
    ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 (k + 1) - y‖ ^ 2 ≤
      ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k - y‖ ^ 2 -
      (1 - cNu α ν ^ 2) *
        ‖egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
      2 * egGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ⟪F y, egExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - y⟫ := by
  have hγ :=
    egGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hF.L1_nonneg hν0.le F x0 k
  have hlip := eg_lipschitz_analogue hne hcomp hconv hF hx0 hν0 hν1 k
  rw [norm_sub_rev (F (egSeq U hne hcomp hconv α L₀ L₁ ν F x0 k)), egExtrap_def] at hlip
  have h := eg_step_predescent_monotone hne hcomp hconv hmono hy hγ hlip
  dsimp only at h
  rwa [← egExtrap_def, ← egSeq_succ] at h

/-- Single-step Past Extragradient Lyapunov descent inequality for $\mu$-strongly monotone
$\alpha$-symmetric $(L_0, L_1)$-Lipschitz operators with adaptive stepsizes when $L_1 > 0$ and
$\nu > 0$. -/
theorem peg_descent {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U) (hconv : Convex ℝ U)
    {α L₀ L₁ ν μ β : ℝ} {F : E → E} {x0 y : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁)
    (hsm : IsStronglyMonotoneOperatorOn U μ F) (hμ : 0 ≤ μ)
    (hx0 : x0 ∈ U) (hy : y ∈ U) (hν : 0 < ν) (hβ : 0 < β) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y (k + 1) ≤
      (1 - 2 * pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ / (1 + β)) *
        pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y k -
      (1 - 4 * cNu α ν ^ 2 - 2 * pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ / β) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 +
      (4 * cNu α ν ^ 2 - 1 + 2 * pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k * μ / (1 + β)) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
      2 * pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ⟪F y, pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - y⟫ := by
  have hγ := pegGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hL₁.le hν.le F x0 k
  have hlip := peg_lipschitz_analogue hne hcomp hconv hF hL₁ hx0 hν k
  rw [pegExtrap_def] at hlip
  have h := peg_step_predescent_strong hne hcomp hconv hsm hμ hy hγ hβ hlip
  dsimp only at h
  rwa [← pegExtrap_def, ← pegSeq_succ, ← pegLyapunov_succ, ← pegLyapunov_def] at h

/-- Single-step Past Extragradient Lyapunov descent inequality for monotone $\alpha$-symmetric
$(L_0, L_1)$-Lipschitz operators with adaptive stepsizes when $L_1 > 0$ and $\nu > 0$. -/
theorem peg_monotone_descent {U : Set E} (hne : U.Nonempty) (hcomp : IsComplete U)
    (hconv : Convex ℝ U) {α L₀ L₁ ν : ℝ} {F : E → E} {x0 y : E}
    (hF : IsL0L1LipschitzOn U α L₀ L₁ F) (hL₁ : 0 < L₁) (hmono : IsMonotoneOperatorOn U F)
    (hx0 : x0 ∈ U) (hy : y ∈ U) (hν : 0 < ν) (k : ℕ) :
    pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y (k + 1) ≤
      pegLyapunov U hne hcomp hconv α L₀ L₁ ν F x0 y k -
      (1 - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
      (1 - 4 * cNu α ν ^ 2) *
        ‖pegSeq U hne hcomp hconv α L₀ L₁ ν F x0 k -
          pegPrevExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k‖ ^ 2 -
      2 * pegGamma U hne hcomp hconv α L₀ L₁ ν F x0 k *
        ⟪F y, pegExtrap U hne hcomp hconv α L₀ L₁ ν F x0 k - y⟫ := by
  have hγ := pegGamma_nonneg hne hcomp hconv hF.alpha_le_one hF.L0_nonneg hL₁.le hν.le F x0 k
  have hlip := peg_lipschitz_analogue hne hcomp hconv hF hL₁ hx0 hν k
  rw [pegExtrap_def] at hlip
  have h := peg_step_predescent_monotone hne hcomp hconv hmono hy hγ hlip
  dsimp only at h
  rwa [← pegExtrap_def, ← pegSeq_succ, ← pegLyapunov_succ, ← pegLyapunov_def] at h

end DescentLemmas

/-! ### Asymptotic and Limiting Behavior of Growth Constants and Stepsizes -/

section Asymptotics

private lemma eventually_Ioo_zero_one : ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧ α < 1 :=
  eventually_mem_nhdsWithin.and
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually (gt_mem_nhds zero_lt_one))

private lemma tendsto_id_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.continuousAt (x := 0)).tendsto

private lemma tendsto_one_sub_nhdsGT_zero : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous fun α : ℝ ↦ 1 - α := by fun_prop
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt (x := 0)).tendsto

private lemma tendsto_l0l1Exp_alpha_zero : Tendsto l0l1Exp (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun α : ℝ ↦ α / (1 - α)) (𝓝[>] 0) (𝓝 (0 / 1)) :=
    tendsto_id_nhdsGT_zero.div tendsto_one_sub_nhdsGT_zero one_ne_zero
  rw [zero_div] at h
  rwa [show (fun α : ℝ ↦ α / (1 - α)) = l0l1Exp from funext fun α ↦ (l0l1Exp_def α).symm] at h

private lemma tendsto_rpow_const_nhdsGT_zero {b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun α : ℝ ↦ b ^ α) (𝓝[>] 0) (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := b)).rpow tendsto_id_nhdsGT_zero (Or.inl hb)

private lemma tendsto_two_mul_exp_alpha_zero :
    Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (α * l0l1Exp α)) (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto (fun α : ℝ ↦ α * l0l1Exp α) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_id_nhdsGT_zero.mul tendsto_l0l1Exp_alpha_zero
  simpa using (tendsto_const_nhds (x := (2 : ℝ))).rpow hexp (Or.inl two_ne_zero)

/-- As $L_1 \to 0^+$, the sublinear growth constant $K_1(\alpha, L_1)$ converges to $0$. -/
theorem tendsto_l0l1K1_L1_zero (α : ℝ) :
    Tendsto (fun L₁ : ℝ ↦ l0l1K1 α L₁) (𝓝[>] 0) (𝓝 0) := by
  rw [show (fun L₁ : ℝ ↦ l0l1K1 α L₁) =
    fun L₁ : ℝ ↦ L₁ * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α from funext (l0l1K1_def α)]
  simpa using
    (tendsto_id_nhdsGT_zero.mul_const ((2 : ℝ) ^ (α * l0l1Exp α))).mul_const ((3 : ℝ) ^ α)

/-- As $L_1 \to 0^+$ with $\alpha \in (0, 1)$, the polynomial growth constant $K_2(\alpha, L_1)$
converges to $0$. -/
theorem tendsto_l0l1K2_L1_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun L₁ : ℝ ↦ l0l1K2 α L₁) (𝓝[>] 0) (𝓝 0) := by
  have hp := tendsto_id_nhdsGT_zero.rpow_const_nhds_zero (one_div_pos.mpr (sub_pos.mpr hα1))
  rw [show (fun L₁ : ℝ ↦ l0l1K2 α L₁) = fun L₁ : ℝ ↦
    L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α * (1 - α) ^ l0l1Exp α from
    funext (l0l1K2_eq_one_div_sub hα0)]
  simpa using ((hp.mul_const _).mul_const _).mul_const _

/-- As $\alpha \to 0^+$, the constant $K_0(\alpha, L_0)$ converges to $2 L_0$. -/
theorem tendsto_l0l1K0_alpha_zero (L₀ : ℝ) :
    Tendsto (fun α : ℝ ↦ l0l1K0 α L₀) (𝓝[>] 0) (𝓝 (2 * L₀)) := by
  rw [show (fun α : ℝ ↦ l0l1K0 α L₀) = fun α : ℝ ↦ L₀ * ((2 : ℝ) ^ (α * l0l1Exp α) + 1) from
    funext fun α ↦ l0l1K0_def α L₀, show 2 * L₀ = L₀ * (1 + 1) by ring]
  exact tendsto_const_nhds.mul (tendsto_two_mul_exp_alpha_zero.add tendsto_const_nhds)

/-- As $\alpha \to 0^+$, the constant $K_1(\alpha, L_1)$ converges to $L_1$. -/
theorem tendsto_l0l1K1_alpha_zero (L₁ : ℝ) :
    Tendsto (fun α : ℝ ↦ l0l1K1 α L₁) (𝓝[>] 0) (𝓝 L₁) := by
  rw [show (fun α : ℝ ↦ l0l1K1 α L₁) =
    fun α : ℝ ↦ L₁ * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α from
    funext fun α ↦ l0l1K1_def α L₁]
  simpa using (tendsto_const_nhds (x := L₁).mul tendsto_two_mul_exp_alpha_zero).mul
    (tendsto_rpow_const_nhdsGT_zero (by norm_num : (3 : ℝ) ≠ 0))

/-- As $\alpha \to 0^+$ with $L_1 \ge 0$, the constant $K_2(\alpha, L_1)$ converges to $L_1$. -/
theorem tendsto_l0l1K2_alpha_zero {L₁ : ℝ} (hL₁ : 0 ≤ L₁) :
    Tendsto (fun α : ℝ ↦ l0l1K2 α L₁) (𝓝[>] 0) (𝓝 L₁) := by
  rcases eq_or_lt_of_le hL₁ with rfl | hL₁_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_Ioo_zero_one] with α ⟨hα0, hα1⟩
    rw [l0l1K2_eq_one_div_sub hα0 0, Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr hα1)).ne']
    ring
  · have hq : Tendsto (fun α : ℝ ↦ 1 / (1 - α)) (𝓝[>] 0) (𝓝 1) := by
      simpa [one_div] using tendsto_one_sub_nhdsGT_zero.inv₀ one_ne_zero
    have hL : Tendsto (fun α : ℝ ↦ L₁ ^ (1 / (1 - α))) (𝓝[>] 0) (𝓝 L₁) := by
      simpa using (tendsto_const_nhds (x := L₁)).rpow hq (Or.inl hL₁_pos.ne')
    have h1a : Tendsto (fun α : ℝ ↦ (1 - α) ^ l0l1Exp α) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_one_sub_nhdsGT_zero.rpow tendsto_l0l1Exp_alpha_zero (Or.inl one_ne_zero)
    have hprod : Tendsto (fun α : ℝ ↦
        L₁ ^ (1 / (1 - α)) * (2 : ℝ) ^ (α * l0l1Exp α) * (3 : ℝ) ^ α * (1 - α) ^ l0l1Exp α)
        (𝓝[>] 0) (𝓝 L₁) := by
      simpa using ((hL.mul tendsto_two_mul_exp_alpha_zero).mul
        (tendsto_rpow_const_nhdsGT_zero (by norm_num : (3 : ℝ) ≠ 0))).mul h1a
    refine hprod.congr' ?_
    filter_upwards [eventually_Ioo_zero_one] with α ⟨hα0, _⟩
    exact (l0l1K2_eq_one_div_sub hα0 L₁).symm

section StepsizeLimits

variable {E : Type*} [NormedAddCommGroup E]

/-- As $L_1 \to 0^+$ with $L_0 > 0$, the $1$-symmetric Extragradient stepsize converges to
$\nu / L_0$. -/
theorem tendsto_egStepsize_L1_zero_one {L₀ : ℝ} (hL₀ : 0 < L₀) (ν : ℝ) (F : E → E) (x : E) :
    Tendsto (fun L₁ : ℝ ↦ egStepsize 1 L₀ L₁ ν F x) (𝓝[>] 0) (𝓝 (ν / L₀)) := by
  rw [show (fun L₁ : ℝ ↦ egStepsize 1 L₀ L₁ ν F x) = fun L₁ : ℝ ↦ ν / (L₀ + L₁ * ‖F x‖) from
    funext fun L₁ ↦ egStepsize_of_eq_one rfl L₀ L₁ ν F x]
  have hc : Continuous fun L₁ : ℝ ↦ L₀ + L₁ * ‖F x‖ := by fun_prop
  have hden : Tendsto (fun L₁ : ℝ ↦ L₀ + L₁ * ‖F x‖) (𝓝 0) (𝓝 L₀) := by
    simpa using (hc.continuousAt (x := 0)).tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.div hden hL₀.ne')

/-- As $L_1 \to 0^+$ with $\alpha \in (0, 1)$ and $L_0 > 0$, the Extragradient stepsize converges
to $\nu / (2 K_0(\alpha, L_0))$. -/
theorem tendsto_egStepsize_L1_zero_lt_one {α L₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (ν : ℝ) (F : E → E) (x : E) :
    Tendsto (fun L₁ : ℝ ↦ egStepsize α L₀ L₁ ν F x) (𝓝[>] 0) (𝓝 (ν / (2 * l0l1K0 α L₀))) := by
  have hK2_pow := (tendsto_l0l1K2_L1_zero hα0 hα1).rpow_const_nhds_zero (sub_pos.mpr hα1)
  have hA : Tendsto (fun L₁ : ℝ ↦ egAuxA α L₁) (𝓝[>] 0) (𝓝 0) := by
    rw [show (fun L₁ : ℝ ↦ egAuxA α L₁) =
      fun L₁ : ℝ ↦ 2 * l0l1K1 α L₁ + (2 : ℝ) ^ (1 - α) * (l0l1K2 α L₁) ^ (1 - α) from
      funext (egAuxA_def α)]
    simpa using ((tendsto_l0l1K1_L1_zero α).const_mul 2).add
      (hK2_pow.const_mul ((2 : ℝ) ^ (1 - α)))
  have hden : Tendsto (fun L₁ : ℝ ↦ 2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F x‖ ^ α)
      (𝓝[>] 0) (𝓝 (2 * l0l1K0 α L₀)) := by
    simpa using tendsto_const_nhds.add (hA.mul_const (‖F x‖ ^ α))
  rw [show (fun L₁ : ℝ ↦ egStepsize α L₀ L₁ ν F x) =
    fun L₁ : ℝ ↦ ν / (2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F x‖ ^ α) from
    funext fun L₁ ↦ egStepsize_of_ne_one hα1.ne L₀ L₁ ν F x]
  exact tendsto_const_nhds.div hden (mul_pos two_pos (l0l1K0_pos α hL₀)).ne'

/-- As $\alpha \to 0^+$ with $L_1 \ge 0$, $L_0 + L_1 > 0$, and $F(x) \neq 0$, the Extragradient
stepsize converges to $\nu / (4 (L_0 + L_1))$. -/
theorem tendsto_egStepsize_alpha_zero {L₀ L₁ : ℝ} (hL₁ : 0 ≤ L₁) (hsum : 0 < L₀ + L₁) (ν : ℝ)
    {F : E → E} {x : E} (hFx : F x ≠ 0) :
    Tendsto (fun α : ℝ ↦ egStepsize α L₀ L₁ ν F x) (𝓝[>] 0) (𝓝 (ν / (4 * (L₀ + L₁)))) := by
  have hK2_pow : Tendsto (fun α : ℝ ↦ (l0l1K2 α L₁) ^ (1 - α)) (𝓝[>] 0) (𝓝 L₁) := by
    simpa using (tendsto_l0l1K2_alpha_zero hL₁).rpow tendsto_one_sub_nhdsGT_zero
      (Or.inr zero_lt_one)
  have h2_pow : Tendsto (fun α : ℝ ↦ (2 : ℝ) ^ (1 - α)) (𝓝[>] 0) (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).rpow tendsto_one_sub_nhdsGT_zero
      (Or.inl two_ne_zero)
  have hA : Tendsto (fun α : ℝ ↦ egAuxA α L₁) (𝓝[>] 0) (𝓝 (4 * L₁)) := by
    rw [show (fun α : ℝ ↦ egAuxA α L₁) =
      fun α : ℝ ↦ 2 * l0l1K1 α L₁ + (2 : ℝ) ^ (1 - α) * (l0l1K2 α L₁) ^ (1 - α) from
      funext fun α ↦ egAuxA_def α L₁, show 4 * L₁ = 2 * L₁ + 2 * L₁ by ring]
    exact ((tendsto_l0l1K1_alpha_zero L₁).const_mul 2).add (h2_pow.mul hK2_pow)
  have hden : Tendsto (fun α : ℝ ↦ 2 * l0l1K0 α L₀ + egAuxA α L₁ * ‖F x‖ ^ α)
      (𝓝[>] 0) (𝓝 (4 * (L₀ + L₁))) := by
    rw [show 4 * (L₀ + L₁) = 2 * (2 * L₀) + 4 * L₁ * 1 by ring]
    exact ((tendsto_l0l1K0_alpha_zero L₀).const_mul 2).add
      (hA.mul (tendsto_rpow_const_nhdsGT_zero (norm_ne_zero_iff.mpr hFx)))
  refine (tendsto_const_nhds (x := ν).div hden (by linarith)).congr' ?_
  filter_upwards [eventually_Ioo_zero_one] with α ⟨_, hα1⟩
  exact (egStepsize_of_ne_one hα1.ne L₀ L₁ ν F x).symm

/-- As $L_1 \to 0^+$ with $L_0 > 0$, the $1$-symmetric Past Extragradient stepsize converges to
$\nu / L_0$. -/
theorem tendsto_pegStepsize_L1_zero_one {L₀ : ℝ} (hL₀ : 0 < L₀) (ν : ℝ) (F : E → E)
    (x xHatPrev : E) :
    Tendsto (fun L₁ : ℝ ↦ pegStepsize 1 L₀ L₁ ν F x xHatPrev) (𝓝[>] 0) (𝓝 (ν / L₀)) := by
  rw [show (fun L₁ : ℝ ↦ pegStepsize 1 L₀ L₁ ν F x xHatPrev) =
    fun L₁ : ℝ ↦ ν / ((L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (L₁ * ‖x - xHatPrev‖)) from
    funext fun L₁ ↦ pegStepsize_of_eq_one rfl L₀ L₁ ν F x xHatPrev]
  have hc : Continuous fun L₁ : ℝ ↦
      (L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (L₁ * ‖x - xHatPrev‖) := by fun_prop
  have hden : Tendsto (fun L₁ : ℝ ↦ (L₀ + L₁ * ‖F xHatPrev‖) * Real.exp (L₁ * ‖x - xHatPrev‖))
      (𝓝 0) (𝓝 L₀) := by simpa using (hc.continuousAt (x := 0)).tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.div hden hL₀.ne')

/-- As $L_1 \to 0^+$ with $\alpha \in (0, 1)$ and $L_0 > 0$, the Past Extragradient stepsize
converges to $\nu / K_0(\alpha, L_0)$. -/
theorem tendsto_pegStepsize_L1_zero_lt_one {α L₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL₀ : 0 < L₀)
    (ν : ℝ) (F : E → E) (x xHatPrev : E) :
    Tendsto (fun L₁ : ℝ ↦ pegStepsize α L₀ L₁ ν F x xHatPrev)
      (𝓝[>] 0) (𝓝 (ν / l0l1K0 α L₀)) := by
  let p := l0l1Exp α
  have hp : 0 < p := l0l1Exp_pos hα0 hα1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let C₁ := (2 : ℝ) ^ (α * p) * (3 : ℝ) ^ α
  let C₂ := C₁ * (1 - α) ^ p
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  let d := ‖x - xHatPrev‖; let f := ‖F xHatPrev‖ ^ (1 - α)
  have hd_nn : 0 ≤ d := norm_nonneg _; have hf_nn : 0 ≤ f := by dsimp [f]; positivity
  have hterm3 : Tendsto (fun L₁ : ℝ ↦ l0l1K2 α L₁ * (pegAuxS α L₁ ν F x xHatPrev) ^ p)
      (𝓝[>] 0) (𝓝 0) := by
    have hin : Tendsto (fun L₁ : ℝ ↦ L₁ * d + |ν| * f / C₁)
        (𝓝[>] 0) (𝓝 (|ν| * f / C₁)) := by
      simpa using (tendsto_id_nhdsGT_zero.mul_const d).add tendsto_const_nhds
    have hub_tend : Tendsto (fun L₁ : ℝ ↦ L₁ * C₂ * (L₁ * d + |ν| * f / C₁) ^ p)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id_nhdsGT_zero.mul_const C₂).mul (hin.rpow_const (Or.inr hp.le))
    refine squeeze_zero_norm' ?_ hub_tend
    filter_upwards [eventually_mem_nhdsWithin] with L₁ (hL₁ : 0 < L₁)
    have h1p : 1 + p = 1 / (1 - α) := by
      dsimp only [p]; rw [l0l1Exp_def]; field_simp [h1α.ne']; ring
    have hK2 : l0l1K2 α L₁ = L₁ * L₁ ^ p * C₂ := by
      rw [l0l1K2_eq_one_div_sub hα0 L₁, ← h1p, Real.rpow_add hL₁, Real.rpow_one]
      dsimp only [C₂, C₁, p]; ring
    have hK1 : l0l1K1 α L₁ = L₁ * C₁ := by rw [l0l1K1_def]; dsimp only [C₁, p]; ring
    have habs_s : L₁ * |pegAuxS α L₁ ν F x xHatPrev| ≤ L₁ * d + |ν| * f / C₁ := by
      have htri : |pegAuxS α L₁ ν F x xHatPrev| ≤ d + |ν| * f / (L₁ * C₁) := by
        rw [pegAuxS_def, hK1]
        refine (abs_add_le d ((ν / (L₁ * C₁)) * f)).trans ?_
        rw [abs_of_nonneg hd_nn, abs_mul, abs_div, abs_of_pos (mul_pos hL₁ hC₁_pos),
          abs_of_nonneg hf_nn, div_mul_eq_mul_div]
      exact (mul_le_mul_of_nonneg_left htri hL₁.le).trans_eq
        (by field_simp [hL₁.ne', hC₁_pos.ne'])
    rw [Real.norm_eq_abs, hK2, abs_mul, abs_of_pos (by positivity : 0 < L₁ * L₁ ^ p * C₂)]
    calc
      L₁ * L₁ ^ p * C₂ * |(pegAuxS α L₁ ν F x xHatPrev) ^ p|
        ≤ L₁ * L₁ ^ p * C₂ * |pegAuxS α L₁ ν F x xHatPrev| ^ p :=
          mul_le_mul_of_nonneg_left (Real.abs_rpow_le_abs_rpow _ _) (by positivity)
      _ = L₁ * C₂ * (L₁ * |pegAuxS α L₁ ν F x xHatPrev|) ^ p := by
          rw [Real.mul_rpow hL₁.le (abs_nonneg _)]; ring
      _ ≤ L₁ * C₂ * (L₁ * d + |ν| * f / C₁) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) habs_s hp.le)
            (by positivity)
  have hden : Tendsto (fun L₁ : ℝ ↦ l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xHatPrev‖ ^ α +
      l0l1K2 α L₁ * (pegAuxS α L₁ ν F x xHatPrev) ^ p) (𝓝[>] 0) (𝓝 (l0l1K0 α L₀)) := by
    have h12 : Tendsto (fun L₁ : ℝ ↦ l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xHatPrev‖ ^ α)
        (𝓝[>] 0) (𝓝 (l0l1K0 α L₀)) := by
      simpa using tendsto_const_nhds.add ((tendsto_l0l1K1_L1_zero α).mul_const _)
    simpa using h12.add hterm3
  rw [show (fun L₁ : ℝ ↦ pegStepsize α L₀ L₁ ν F x xHatPrev) = fun L₁ : ℝ ↦
    l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xHatPrev‖ ^ α +
      l0l1K2 α L₁ * (pegAuxS α L₁ ν F x xHatPrev) ^ p |> (ν / ·) from
    funext fun L₁ ↦ pegStepsize_of_ne_one hα1.ne L₀ L₁ ν F x xHatPrev]
  exact tendsto_const_nhds.div hden (l0l1K0_pos α hL₀).ne'

/-- As $\alpha \to 0^+$ with $L_0 \ge 0$, $L_1 > 0$, $\nu \ge 0$, and
$F(\hat{x}_{\mathrm{prev}}) \neq 0$, the Past Extragradient stepsize converges to
$\nu / (2 (L_0 + L_1))$. -/
theorem tendsto_pegStepsize_alpha_zero {L₀ L₁ ν : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hν : 0 ≤ ν)
    {F : E → E} (x : E) {xHatPrev : E} (hF : F xHatPrev ≠ 0) :
    Tendsto (fun α : ℝ ↦ pegStepsize α L₀ L₁ ν F x xHatPrev)
      (𝓝[>] 0) (𝓝 (ν / (2 * (L₀ + L₁)))) := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · rw [zero_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_Ioo_zero_one] with α ⟨_, hα1⟩
    rw [pegStepsize_of_ne_one hα1.ne, zero_div]
  · have hF_pos : 0 < ‖F xHatPrev‖ := norm_pos_iff.mpr hF
    have hF_pow1 : Tendsto (fun α : ℝ ↦ ‖F xHatPrev‖ ^ (1 - α)) (𝓝[>] 0) (𝓝 ‖F xHatPrev‖) := by
      simpa using (tendsto_const_nhds (x := ‖F xHatPrev‖)).rpow tendsto_one_sub_nhdsGT_zero
        (Or.inl hF_pos.ne')
    have hs_lim : Tendsto (fun α : ℝ ↦ pegAuxS α L₁ ν F x xHatPrev)
        (𝓝[>] 0) (𝓝 (‖x - xHatPrev‖ + (ν / L₁) * ‖F xHatPrev‖)) := by
      rw [show (fun α : ℝ ↦ pegAuxS α L₁ ν F x xHatPrev) =
        fun α : ℝ ↦ ‖x - xHatPrev‖ + (ν / l0l1K1 α L₁) * ‖F xHatPrev‖ ^ (1 - α) from
        funext fun α ↦ pegAuxS_def α L₁ ν F x xHatPrev]
      exact tendsto_const_nhds.add
        ((tendsto_const_nhds.div (tendsto_l0l1K1_alpha_zero L₁) hL₁.ne').mul hF_pow1)
    have hs0_pos : 0 < ‖x - xHatPrev‖ + (ν / L₁) * ‖F xHatPrev‖ := by positivity
    have hs_pow : Tendsto (fun α : ℝ ↦ (pegAuxS α L₁ ν F x xHatPrev) ^ l0l1Exp α)
        (𝓝[>] 0) (𝓝 1) := by
      simpa using hs_lim.rpow tendsto_l0l1Exp_alpha_zero (Or.inl hs0_pos.ne')
    have hden : Tendsto (fun α : ℝ ↦ l0l1K0 α L₀ + l0l1K1 α L₁ * ‖F xHatPrev‖ ^ α +
        l0l1K2 α L₁ * (pegAuxS α L₁ ν F x xHatPrev) ^ l0l1Exp α)
        (𝓝[>] 0) (𝓝 (2 * (L₀ + L₁))) := by
      rw [show 2 * (L₀ + L₁) = 2 * L₀ + L₁ * 1 + L₁ * 1 by ring]
      exact ((tendsto_l0l1K0_alpha_zero L₀).add
        ((tendsto_l0l1K1_alpha_zero L₁).mul (tendsto_rpow_const_nhdsGT_zero hF_pos.ne'))).add
        ((tendsto_l0l1K2_alpha_zero hL₁.le).mul hs_pow)
    refine (tendsto_const_nhds (x := ν).div hden (by linarith)).congr' ?_
    filter_upwards [eventually_Ioo_zero_one] with α ⟨_, hα1⟩
    exact (pegStepsize_of_ne_one hα1.ne L₀ L₁ ν F x xHatPrev).symm

end StepsizeLimits

end Asymptotics

end Papers.arxiv_2610_16886
