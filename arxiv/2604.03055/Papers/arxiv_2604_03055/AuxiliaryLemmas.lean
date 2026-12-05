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

public import Papers.arxiv_2604_03055.AppendixBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Auxiliary Regularization Multiplier and Bias Weight Bounds

This module proves the Section 3.2.1 auxiliary estimates of `arXiv:2604.03055v1` governing the
regularized frequency multipliers $R_\mu^i(\xi)$ and the Sobolev bias weights
$(1 + \xi^2)^{-p / 2} \bigl(1 - R_\mu^i(\xi) / \Lambda(\xi)\bigr)$ for $i \in \{0, 1, 2\}$
(corresponding to $R_\mu^1, R_\mu^2, R_\mu^3$) under standard Lean axioms.

Alongside the strict $\mu \in (0, 1)$ inequalities of Lemmas 1--3, we establish sharp
critical-point bounds and attainment for all $\mu > 0$, uniform boundedness and high-frequency
decay of $R_\mu^i(\xi)$ for all $\mu > 0$, the strict supremum bound
$\sup_\xi |R_\mu^i(\xi)| < M_i / \mu^2$ for $\mu \in (0, 1)$, the consistency limit
$\lim_{\mu \to 0^+} R_\mu^i(\xi) / \Lambda(\xi) = 1$, and sharpened cutoff bounds
$\sup_\xi |(1 + \xi^2)^{-p / 2} (1 - R_\mu^i(\xi) / \Lambda(\xi))| \le \max(\mu^{p / 2}, \mu^2)$
valid for all $p > 0$.

## Source correspondence

* `Paper_GU_DR_17DIC2025.tex` (`arXiv:2604.03055v1`):
  * Lemma 1, `\label{lemma3}`, `\label{n's}` (lines 668--729): sharp and strict $\theta_i$ bounds.
  * Lemma 2, `\label{lemma4}`, `\label{M's}`, `\label{N}` (lines 731--853): $R_\mu^i$ bounds.
  * Lemma 3, `\label{lemma5}`, `\label{cota_gral}` and Note 3 (lines 856--969): bias weight bounds.
-/

public section
noncomputable section

namespace Papers.arxiv_2604_03055

open MeasureTheory Real Set Filter Complex
open scoped Topology

/-! ### Fractional Filter Ratio Bounds (Lemma 1) -/

private theorem rpow_div_one_add_pow_mul_sq_le {ρ α μ : ℝ} {m : ℕ} (hm : α < m) (hρ : 0 ≤ ρ)
    (hα₀ : 0 < α) (hμ : 0 < μ) :
    ρ ^ α / (1 + ρ ^ m * μ ^ 2) ≤
      ((m - α) / m * (α / (m - α)) ^ (α / m)) / μ ^ (2 * α / m) := by
  have hmα : 0 < (m : ℝ) - α := sub_pos.mpr hm
  have hm₀ : (0 : ℝ) < m := hα₀.trans hm
  set u : ℝ := ((m : ℝ) - α) / α * (ρ ^ m * μ ^ 2)
  have hu : 0 ≤ u := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ ((m : ℝ) - α) / m)
    (by positivity : 0 ≤ α / m) zero_le_one hu (by field_simp [hm₀.ne']; ring)
  rw [Real.one_rpow, one_mul, show ((m : ℝ) - α) / m * 1 + α / m * u =
      ((m : ℝ) - α) / m * (1 + ρ ^ m * μ ^ 2) by
    simp only [u]; field_simp [hα₀.ne', hm₀.ne']] at hamgm
  have hmul := mul_le_mul_of_nonneg_right hamgm
    (by positivity : 0 ≤ (α / ((m : ℝ) - α)) ^ (α / m))
  have hlhs : u ^ (α / m) * (α / ((m : ℝ) - α)) ^ (α / m) = ρ ^ α * μ ^ (2 * α / m) := by
    have hprod : u * (α / ((m : ℝ) - α)) = ρ ^ m * μ ^ 2 := by
      simp only [u]; field_simp [hα₀.ne', hmα.ne']
    rw [← Real.mul_rpow hu (by positivity), hprod, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ρ m, ← Real.rpow_mul hρ, mul_div_cancel₀ _ hm₀.ne',
      ← Real.rpow_natCast μ 2, ← Real.rpow_mul hμ.le,
      show ((2 : ℕ) : ℝ) * (α / m) = 2 * α / m by push_cast; ring]
  rw [hlhs] at hmul; rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hμ _)]; linarith

/-- Sharp global upper bound $\rho^\alpha / (1 + \rho^2 \mu^2) \le n_1(\alpha) / \mu^\alpha$
for $\rho \ge 0$, $0 < \alpha \le 1$, and $\mu > 0$. -/
theorem rpow_div_one_add_sq_mul_sq_le_sharp {ρ α μ : ℝ} (hρ : 0 ≤ ρ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ : 0 < μ) : ρ ^ α / (1 + ρ ^ 2 * μ ^ 2) ≤ auxConstN 0 α / μ ^ α := by
  simpa only [Nat.cast_ofNat, show 2 * α / 2 = α by ring, ← auxConstN_zero] using
    rpow_div_one_add_pow_mul_sq_le (m := 2) (by push_cast; linarith) hρ hα₀ hμ

/-- Sharp global upper bound $\rho^\alpha / (1 + \rho^4 \mu^2) \le n_2(\alpha) / \mu^{\alpha / 2}$
for $\rho \ge 0$, $0 < \alpha \le 1$, and $\mu > 0$. -/
theorem rpow_div_one_add_pow_four_mul_sq_le_sharp {ρ α μ : ℝ} (hρ : 0 ≤ ρ) (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hμ : 0 < μ) : ρ ^ α / (1 + ρ ^ 4 * μ ^ 2) ≤ auxConstN 1 α / μ ^ (α / 2) := by
  simpa only [Nat.cast_ofNat, show 2 * α / 4 = α / 2 by ring, ← auxConstN_one] using
    rpow_div_one_add_pow_mul_sq_le (m := 4) (by push_cast; linarith) hρ hα₀ hμ

/-- Sharp global upper bound $\rho^\alpha / e^{\rho^2 \mu^2 / 4} \le n_3(\alpha) / \mu^\alpha$
for $\rho \ge 0$, $\alpha > 0$, and $\mu > 0$. -/
theorem rpow_div_exp_sq_mul_sq_div_four_le_sharp {ρ α μ : ℝ} (hρ : 0 ≤ ρ) (hα₀ : 0 < α)
    (hμ : 0 < μ) : ρ ^ α / Real.exp (ρ ^ 2 * μ ^ 2 / 4) ≤ auxConstN 2 α / μ ^ α := by
  rw [auxConstN_two]
  set q : ℝ := ρ ^ 2 * μ ^ 2 / (2 * α)
  have hrpow := Real.rpow_le_rpow (by positivity : 0 ≤ q)
    (by linarith [Real.add_one_le_exp (q - 1)] : q ≤ Real.exp (q - 1)) (by positivity : 0 ≤ α / 2)
  have hrhs : Real.exp (q - 1) ^ (α / 2) = Real.exp (ρ ^ 2 * μ ^ 2 / 4) / Real.exp (α / 2) := by
    rw [← Real.exp_mul, ← Real.exp_sub]; congr 1; simp only [q]; field_simp [hα₀.ne']; ring
  have hlhs : q ^ (α / 2) = ρ ^ α * μ ^ α / (2 * α) ^ (α / 2) := by
    simp only [q]; rw [Real.div_rpow (by positivity) (by positivity),
      show ρ ^ 2 * μ ^ 2 = (ρ * μ) ^ 2 by ring, ← Real.rpow_natCast (ρ * μ) 2,
      ← Real.rpow_mul (mul_nonneg hρ hμ.le), show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring,
      Real.mul_rpow hρ hμ.le]
  rw [hlhs, hrhs] at hrpow
  have h2α_pos : 0 < (2 * α) ^ (α / 2) := by positivity
  have h := mul_le_mul_of_nonneg_right hrpow h2α_pos.le
  rw [div_mul_cancel₀ _ h2α_pos.ne'] at h
  rw [div_le_div_iff₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hμ α)]
  linarith [show Real.exp (ρ ^ 2 * μ ^ 2 / 4) / Real.exp (α / 2) * (2 * α) ^ (α / 2) =
    (2 * α) ^ (α / 2) / Real.exp (α / 2) * Real.exp (ρ ^ 2 * μ ^ 2 / 4) by ring]

private theorem rpow_div_one_add_pow_mul_sq_eq_at_crit {α μ : ℝ} {m : ℕ} (hm : α < m)
    (hα₀ : 0 < α) (hμ : 0 < μ) :
    let ρ := μ ^ (-(2 : ℝ) / m) * (α / ((m : ℝ) - α)) ^ (1 / (m : ℝ))
    ρ ^ α / (1 + ρ ^ m * μ ^ 2) =
      ((m - α) / m * (α / (m - α)) ^ (α / m)) / μ ^ (2 * α / m) := by
  intro ρ
  have hmα : 0 < (m : ℝ) - α := sub_pos.mpr hm
  have hm₀ : (0 : ℝ) < m := hα₀.trans hm
  have hfrac : 0 < α / ((m : ℝ) - α) := div_pos hα₀ hmα
  have hpowm : ρ ^ m * μ ^ 2 = α / ((m : ℝ) - α) := by
    simp only [ρ, mul_pow]
    rw [← Real.rpow_natCast (μ ^ (-(2 : ℝ) / m)) m, ← Real.rpow_mul hμ.le,
      div_mul_cancel₀ _ hm₀.ne', ← Real.rpow_natCast (_ ^ (1 / (m : ℝ))) m,
      ← Real.rpow_mul hfrac.le, one_div_mul_cancel hm₀.ne', Real.rpow_one, mul_right_comm,
      ← Real.rpow_natCast μ 2, ← Real.rpow_add hμ, show -(2 : ℝ) + (2 : ℕ) = 0 by norm_num,
      Real.rpow_zero, one_mul]
  have hnum : ρ ^ α = (α / ((m : ℝ) - α)) ^ (α / m) / μ ^ (2 * α / m) := by
    simp only [ρ]; rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hμ.le,
      show -(2 : ℝ) / m * α = -(2 * α / m) by ring, Real.rpow_neg hμ.le, ← Real.rpow_mul hfrac.le,
      one_div_mul_eq_div, inv_mul_eq_div]
  rw [hpowm, hnum]; field_simp [hm₀.ne', hmα.ne', (Real.rpow_pos_of_pos hμ _).ne']; ring

/-- Attainment of the sharp bound in `abs_rpow_div_regFilterDenom_le_sharp` at the positive
critical point $\rho_i^*$ for every family $i \in \{0, 1, 2\}$. -/
theorem exists_pos_rpow_div_regFilterDenom_eq_sharp (i : Fin 3) {α μ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hμ : 0 < μ) :
    ∃ ξ > 0, |ξ| ^ α / regFilterDenom i μ ξ =
      auxConstN i α / μ ^ (if i = 1 then α / 2 else α) := by
  fin_cases i
  · set ρ : ℝ := μ ^ (-(2 : ℝ) / 2) * (α / ((2 : ℝ) - α)) ^ (1 / (2 : ℝ))
    have hρ : 0 < ρ := by have : 0 < (2 : ℝ) - α := sub_pos.mpr (by linarith); positivity
    refine ⟨ρ, hρ, ?_⟩
    have h := rpow_div_one_add_pow_mul_sq_eq_at_crit (m := 2) (by push_cast; linarith) hα₀ hμ
    simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      regFilterDenom_zero, abs_of_pos hρ, mul_comm (μ ^ 2)]
    simpa only [Nat.cast_ofNat, show 2 * α / 2 = α by ring, ← auxConstN_zero] using h
  · set ρ : ℝ := μ ^ (-(2 : ℝ) / 4) * (α / ((4 : ℝ) - α)) ^ (1 / (4 : ℝ))
    have hρ : 0 < ρ := by have : 0 < (4 : ℝ) - α := sub_pos.mpr (by linarith); positivity
    refine ⟨ρ, hρ, ?_⟩
    have h := rpow_div_one_add_pow_mul_sq_eq_at_crit (m := 4) (by push_cast; linarith) hα₀ hμ
    simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, regFilterDenom_one, abs_of_pos hρ,
      mul_comm (μ ^ 2)]
    simpa only [Nat.cast_ofNat, show 2 * α / 4 = α / 2 by ring, ← auxConstN_one] using h
  · refine ⟨μ⁻¹ * √(2 * α), by positivity, ?_⟩
    simp only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      regFilterDenom_two, abs_of_pos (by positivity : 0 < μ⁻¹ * √(2 * α)), auxConstN_two]
    have hsq : μ ^ 2 * (μ⁻¹ * √(2 * α)) ^ 2 / 4 = α / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * α)]; field_simp [hμ.ne']; ring
    rw [hsq, Real.sqrt_eq_rpow, Real.mul_rpow (inv_nonneg.mpr hμ.le) (by positivity),
      Real.inv_rpow hμ.le, ← Real.rpow_mul (by positivity : 0 ≤ 2 * α),
      show (1 / 2 : ℝ) * α = α / 2 by ring, inv_mul_eq_div, div_right_comm]

private theorem abs_pow_four (ξ : ℝ) : |ξ| ^ 4 = ξ ^ 4 := by
  rw [show |ξ| ^ 4 = (|ξ| ^ 2) ^ 2 by ring, sq_abs]; ring

/-- Unified sharp bound $|\xi|^\alpha / D_\mu^i(\xi) \le n_i(\alpha) / \mu^{e_i}$ across all
$i \in \{0, 1, 2\}$, valid for every $\mu > 0$ and $\xi \in \mathbb{R}$. -/
theorem abs_rpow_div_regFilterDenom_le_sharp (i : Fin 3) {α μ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ : 0 < μ) (ξ : ℝ) :
    |ξ| ^ α / regFilterDenom i μ ξ ≤ auxConstN i α / μ ^ (if i = 1 then α / 2 else α) := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      regFilterDenom_zero, ← sq_abs ξ, mul_comm (μ ^ 2)]
    exact rpow_div_one_add_sq_mul_sq_le_sharp (abs_nonneg ξ) hα₀ hα₁ hμ
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, regFilterDenom_one, ← abs_pow_four ξ,
      mul_comm (μ ^ 2)]
    exact rpow_div_one_add_pow_four_mul_sq_le_sharp (abs_nonneg ξ) hα₀ hα₁ hμ
  · simp only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      regFilterDenom_two, ← sq_abs ξ, mul_comm (μ ^ 2)]
    exact rpow_div_exp_sq_mul_sq_div_four_le_sharp (abs_nonneg ξ) hα₀ hμ

private theorem rpow_lt_rpow_two_of_lt_one {e μ : ℝ} (he : e < 2) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    μ ^ 2 < μ ^ e :=
  (Real.rpow_natCast μ 2).symm ▸ Real.rpow_lt_rpow_of_exponent_gt hμ₀ hμ₁ (by norm_num; linarith)

/-- Strict inequality $\rho^\alpha / (1 + \rho^2 \mu^2) < n_1(\alpha) / \mu^2$ for $\rho > 0$,
$0 < \alpha \le 1$, and $0 < \mu < 1$. -/
theorem rpow_div_one_add_sq_mul_sq_lt {ρ α μ : ℝ} (hρ : 0 < ρ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) : ρ ^ α / (1 + ρ ^ 2 * μ ^ 2) < auxConstN 0 α / μ ^ 2 :=
  (rpow_div_one_add_sq_mul_sq_le_sharp hρ.le hα₀ hα₁ hμ₀).trans_lt
    (div_lt_div_of_pos_left (auxConstN_pos 0 hα₀ hα₁) (sq_pos_of_pos hμ₀)
      (rpow_lt_rpow_two_of_lt_one (by linarith) hμ₀ hμ₁))

/-- Strict inequality $\rho^\alpha / (1 + \rho^4 \mu^2) < n_2(\alpha) / \mu^2$ for $\rho > 0$,
$0 < \alpha \le 1$, and $0 < \mu < 1$. -/
theorem rpow_div_one_add_pow_four_mul_sq_lt {ρ α μ : ℝ} (hρ : 0 < ρ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) : ρ ^ α / (1 + ρ ^ 4 * μ ^ 2) < auxConstN 1 α / μ ^ 2 :=
  (rpow_div_one_add_pow_four_mul_sq_le_sharp hρ.le hα₀ hα₁ hμ₀).trans_lt
    (div_lt_div_of_pos_left (auxConstN_pos 1 hα₀ hα₁) (sq_pos_of_pos hμ₀)
      (rpow_lt_rpow_two_of_lt_one (by linarith) hμ₀ hμ₁))

/-- Strict inequality $\rho^\alpha / e^{\rho^2 \mu^2 / 4} < n_3(\alpha) / \mu^2$ for $\rho > 0$,
$0 < \alpha \le 1$, and $0 < \mu < 1$. -/
theorem rpow_div_exp_sq_mul_sq_div_four_lt {ρ α μ : ℝ} (hρ : 0 < ρ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    ρ ^ α / Real.exp (ρ ^ 2 * μ ^ 2 / 4) < auxConstN 2 α / μ ^ 2 :=
  (rpow_div_exp_sq_mul_sq_div_four_le_sharp hρ.le hα₀ hμ₀).trans_lt
    (div_lt_div_of_pos_left (auxConstN_pos 2 hα₀ hα₁) (sq_pos_of_pos hμ₀)
      (rpow_lt_rpow_two_of_lt_one (by linarith) hμ₀ hμ₁))

/-- Unified strict inequality $|\xi|^\alpha / D_\mu^i(\xi) < n_i(\alpha) / \mu^2$ across all
$\xi \in \mathbb{R}$ (including $\xi = 0$) for $0 < \alpha \le 1$ and $0 < \mu < 1$. -/
theorem abs_rpow_div_regFilterDenom_lt (i : Fin 3) {α μ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (ξ : ℝ) :
    |ξ| ^ α / regFilterDenom i μ ξ < auxConstN i α / μ ^ 2 :=
  (abs_rpow_div_regFilterDenom_le_sharp i hα₀ hα₁ hμ₀ ξ).trans_lt
    (div_lt_div_of_pos_left (auxConstN_pos i hα₀ hα₁) (sq_pos_of_pos hμ₀)
      (rpow_lt_rpow_two_of_lt_one (by split_ifs <;> linarith) hμ₀ hμ₁))

/-! ### Continuity, Uniform Boundedness, Decay, and Supremum Bound for $R_\mu^i(\xi)$ (Lemma 2) -/

private theorem continuous_regFilterDenom_uncurry (i : Fin 3) :
    Continuous (fun q : ℝ × ℝ ↦ regFilterDenom i q.1 q.2) := by
  fin_cases i <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, regFilterDenom_zero, regFilterDenom_one,
      regFilterDenom_two] <;> fun_prop

/-- Continuity of the regularization multiplier $\xi \mapsto R_\mu^i(\xi)$ on $\mathbb{R}$. -/
theorem continuous_regSymbol {ω β ν x₀ α μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    Continuous (regSymbol i ω β ν x₀ α μ) := by
  rw [show regSymbol i ω β ν x₀ α μ = fun ξ ↦ invSourceSymbol ω β ν x₀ α ξ /
      (regFilterDenom i μ ξ : ℂ) from funext (regSymbol_def i ω β ν x₀ α μ)]
  refine (continuous_invSourceSymbol hω hβ hν hx₀ hα₀ hα₁).div
    (Complex.continuous_ofReal.comp ((continuous_regFilterDenom_uncurry i).comp
      (continuous_const.prodMk continuous_id))) fun ξ ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (regFilterDenom_pos i μ ξ).ne'

/-- Explicit uniform upper bound on $|R_\mu^i(\xi)|$ valid for all $\mu > 0$ and
$\xi \in \mathbb{R}$. -/
theorem norm_regSymbol_le_of_pos {ω β ν x₀ α μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ) (ξ : ℝ) :
    ‖regSymbol i ω β ν x₀ α μ ξ‖ ≤ (ν + auxConstN i α / μ ^ (if i = 1 then α / 2 else α)) /
      (1 - Real.exp (-spatialDecayN ω β ν x₀)) := by
  rw [regSymbol_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (regFilterDenom_pos i μ ξ)]
  have hN_den : 0 < 1 - Real.exp (-spatialDecayN ω β ν x₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (spatialDecayN_pos hω hβ hν hx₀)))
  calc ‖invSourceSymbol ω β ν x₀ α ξ‖ / regFilterDenom i μ ξ
      ≤ ((ν + |ξ| ^ α) / (1 - Real.exp (-spatialDecayN ω β ν x₀))) / regFilterDenom i μ ξ :=
        div_le_div_of_nonneg_right (norm_invSourceSymbol_le hω hβ hν hx₀ hα₀ hα₁)
          (regFilterDenom_pos i μ ξ).le
    _ = (ν / regFilterDenom i μ ξ + |ξ| ^ α / regFilterDenom i μ ξ) /
          (1 - Real.exp (-spatialDecayN ω β ν x₀)) := by ring
    _ ≤ (ν + auxConstN i α / μ ^ (if i = 1 then α / 2 else α)) /
          (1 - Real.exp (-spatialDecayN ω β ν x₀)) :=
        div_le_div_of_nonneg_right (add_le_add (div_le_self hν.le (one_le_regFilterDenom i μ ξ))
          (abs_rpow_div_regFilterDenom_le_sharp i hα₀ hα₁ hμ ξ)) hN_den.le

/-- Uniform boundedness of the regularization multiplier $R_\mu^i$ on $\mathbb{R}$ for
$\mu > 0$. -/
theorem exists_uniform_bound_regSymbol {ω β ν x₀ α μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : ℝ, ‖regSymbol i ω β ν x₀ α μ ξ‖ ≤ B := by
  have hN_den : 0 < 1 - Real.exp (-spatialDecayN ω β ν x₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (spatialDecayN_pos hω hβ hν hx₀)))
  have hn := auxConstN_pos i hα₀ hα₁
  exact ⟨_, by positivity, norm_regSymbol_le_of_pos i hω hβ hν hx₀ hα₀ hα₁ hμ⟩

/-- The range of $\xi \mapsto |R_\mu^i(\xi)|$ is bounded above for every $\mu > 0$. -/
theorem bddAbove_range_norm_regSymbol {ω β ν x₀ α μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ) :
    BddAbove (Set.range fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖) := by
  obtain ⟨B, _, hB⟩ := exists_uniform_bound_regSymbol (μ := μ) i hω hβ hν hx₀ hα₀ hα₁ hμ
  exact ⟨B, by rintro _ ⟨ξ, rfl⟩; exact hB ξ⟩

/-- High-frequency decay $|R_\mu^i(\xi)| \to 0$ as $|\xi| \to \infty$ for every $\mu > 0$. -/
theorem tendsto_norm_regSymbol_cocompact {ω β ν x₀ α μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ : 0 < μ) :
    Tendsto (fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖) (cocompact ℝ) (𝓝 0) := by
  have habs : Tendsto (fun ξ : ℝ ↦ |ξ|) (cocompact ℝ) atTop := by
    simpa [dist_zero_right, Real.norm_eq_abs] using tendsto_dist_right_cocompact_atTop (0 : ℝ)
  set c : ℝ := min (μ ^ 2) (μ ^ 4 / 64)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hN_den : 0 < 1 - Real.exp (-spatialDecayN ω β ν x₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (spatialDecayN_pos hω hβ hν hx₀)))
  set K : ℝ := (ν + 1) / (c * (1 - Real.exp (-spatialDecayN ω β ν x₀)))
  have hlim : Tendsto (fun ξ : ℝ ↦ K * |ξ|⁻¹) (cocompact ℝ) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp habs).const_mul K
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [habs.eventually (eventually_ge_atTop (1 : ℝ))] with ξ hξ
  have hξ_pos : 0 < |ξ| := lt_of_lt_of_le zero_lt_one hξ
  have hnum : ν + |ξ| ^ α ≤ (ν + 1) * |ξ| := by
    nlinarith [show |ξ| ^ α ≤ |ξ| by simpa using Real.rpow_le_rpow_of_exponent_le hξ hα₁]
  have h24 : |ξ| ^ 2 ≤ ξ ^ 4 := by
    rw [sq_abs]; nlinarith [show 1 ≤ ξ ^ 2 by rw [← sq_abs]; nlinarith]
  have hden : c * |ξ| ^ 2 ≤ regFilterDenom i μ ξ := by
    fin_cases i
    · simp only [Fin.zero_eta, regFilterDenom_zero, sq_abs]
      nlinarith [min_le_left (μ ^ 2) (μ ^ 4 / 64), sq_nonneg ξ]
    · simp only [Fin.mk_one, regFilterDenom_one]
      exact (mul_le_mul (min_le_left _ _) h24 (sq_nonneg _) (by positivity)).trans (by linarith)
    · simp only [Fin.reduceFinMk, regFilterDenom_two]
      have hy : μ ^ 2 * ξ ^ 2 / 8 ≤ Real.exp (μ ^ 2 * ξ ^ 2 / 8) := by
        linarith [Real.add_one_le_exp (μ ^ 2 * ξ ^ 2 / 8)]
      have hexp : μ ^ 4 / 64 * ξ ^ 4 ≤ Real.exp (μ ^ 2 * ξ ^ 2 / 4) := by
        calc μ ^ 4 / 64 * ξ ^ 4 = (μ ^ 2 * ξ ^ 2 / 8) ^ 2 := by ring
          _ ≤ Real.exp (μ ^ 2 * ξ ^ 2 / 8) ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
          _ = Real.exp (μ ^ 2 * ξ ^ 2 / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
      exact (mul_le_mul (min_le_right _ _) h24 (by positivity) (by positivity)).trans hexp
  rw [regSymbol_def, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (regFilterDenom_pos i μ ξ)]
  calc ‖invSourceSymbol ω β ν x₀ α ξ‖ / regFilterDenom i μ ξ
      ≤ ((ν + |ξ| ^ α) / (1 - Real.exp (-spatialDecayN ω β ν x₀))) / regFilterDenom i μ ξ :=
        div_le_div_of_nonneg_right (norm_invSourceSymbol_le hω hβ hν hx₀ hα₀ hα₁)
          (regFilterDenom_pos i μ ξ).le
    _ = (ν + |ξ| ^ α) / (regFilterDenom i μ ξ * (1 - Real.exp (-spatialDecayN ω β ν x₀))) := by
        rw [div_div, mul_comm]
    _ ≤ ((ν + 1) * |ξ|) / (c * |ξ| ^ 2 * (1 - Real.exp (-spatialDecayN ω β ν x₀))) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_right hden hN_den.le)
    _ = K * |ξ|⁻¹ := by simp only [K]; field_simp [hc_pos.ne', hN_den.ne', hξ_pos.ne']

/-- Uniform upper bound on $|R_\mu^i(\xi)|$ strictly below $M_i / \mu^2$ for $0 < \mu < 1$. -/
theorem exists_strict_upper_bound_regSymbol {ω β ν x₀ α μ : ℝ} (i : Fin 3) (hω : 0 < ω)
    (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) : ∃ B < regBoundM i ω β ν x₀ α / μ ^ 2,
      0 ≤ B ∧ ∀ ξ : ℝ, ‖regSymbol i ω β ν x₀ α μ ξ‖ ≤ B := by
  set e : ℝ := if i = 1 then α / 2 else α
  set N : ℝ := spatialDecayN ω β ν x₀
  have hN_pos : 0 < N := spatialDecayN_pos hω hβ hν hx₀
  have hN_den : 0 < 1 - Real.exp (-N) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hN_pos))
  have hn_pos := auxConstN_pos i hα₀ hα₁
  refine ⟨(ν + auxConstN i α / μ ^ e) / (1 - Real.exp (-N)), ?_, by positivity,
    norm_regSymbol_le_of_pos i hω hβ hν hx₀ hα₀ hα₁ hμ₀⟩
  have hν_lt : ν < ν / μ ^ 2 :=
    (lt_div_iff₀ (sq_pos_of_pos hμ₀)).mpr (by nlinarith [mul_lt_mul_of_pos_left hμ₁ hμ₀])
  have hn_lt : auxConstN i α / μ ^ e < auxConstN i α / μ ^ 2 :=
    div_lt_div_of_pos_left hn_pos (sq_pos_of_pos hμ₀)
      (rpow_lt_rpow_two_of_lt_one (by simp only [e]; split_ifs <;> linarith) hμ₀ hμ₁)
  have hsum_lt : ν + auxConstN i α / μ ^ e < (ν + auxConstN i α) / μ ^ 2 := by
    linarith [add_div ν (auxConstN i α) (μ ^ 2)]
  have hinv_lt : 1 / (1 - Real.exp (-N)) < 2 * max 1 (1 / N) :=
    (inv_one_sub_rexp_neg_le_const_mul_max hN_pos).trans_lt (mul_lt_mul_of_pos_right
      one_div_one_sub_exp_neg_one_lt_two (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  calc (ν + auxConstN i α / μ ^ e) / (1 - Real.exp (-N))
      = (ν + auxConstN i α / μ ^ e) * (1 / (1 - Real.exp (-N))) := div_eq_mul_one_div _ _
    _ < ((ν + auxConstN i α) / μ ^ 2) * (2 * max 1 (1 / N)) :=
        mul_lt_mul'' hsum_lt hinv_lt (by positivity) (by positivity)
    _ = regBoundM i ω β ν x₀ α / μ ^ 2 := by rw [regBoundM_def]; ring

/-- Strict supremum bound $\sup_{\xi \in \mathbb{R}} |R_\mu^i(\xi)| < M_i / \mu^2$ for
$0 < \mu < 1$. -/
theorem sSup_norm_regSymbol_lt {ω β ν x₀ α μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) :
    sSup (Set.range fun ξ : ℝ ↦ ‖regSymbol i ω β ν x₀ α μ ξ‖) <
      regBoundM i ω β ν x₀ α / μ ^ 2 := by
  obtain ⟨B, hBlt, _, hBle⟩ :=
    exists_strict_upper_bound_regSymbol i hω hβ hν hx₀ hα₀ hα₁ hμ₀ hμ₁
  exact lt_of_le_of_lt (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ξ, rfl⟩; exact hBle ξ)) hBlt

/-- Pointwise strict bound $|R_\mu^i(\xi)| < M_i / \mu^2$ for $0 < \mu < 1$. -/
theorem norm_regSymbol_lt {ω β ν x₀ α μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hμ₀ : 0 < μ) (hμ₁ : μ < 1) (ξ : ℝ) :
    ‖regSymbol i ω β ν x₀ α μ ξ‖ < regBoundM i ω β ν x₀ α / μ ^ 2 :=
  lt_of_le_of_lt (le_csSup (bddAbove_range_norm_regSymbol i hω hβ hν hx₀ hα₀ hα₁ hμ₀) ⟨ξ, rfl⟩)
    (sSup_norm_regSymbol_lt i hω hβ hν hx₀ hα₀ hα₁ hμ₀ hμ₁)

/-! ### Symbol Ratio Limit and Sobolev Bias Weight Estimates (Lemma 3 & Note) -/

/-- Exact filter ratio identity $R_\mu^i(\xi) / \Lambda(\xi) = 1 / D_\mu^i(\xi)$. -/
theorem regSymbol_div_invSourceSymbol {ω β ν x₀ α : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (μ ξ : ℝ) :
    regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ =
      1 / (regFilterDenom i μ ξ : ℂ) := by
  rw [regSymbol_def]
  field_simp [invSourceSymbol_ne_zero (ξ := ξ) hω hβ hν hx₀ hα₀ hα₁,
    Complex.ofReal_ne_zero.mpr (regFilterDenom_pos i μ ξ).ne']

/-- Complemented filter identity $1 - R_\mu^i(\xi) / \Lambda(\xi) = 1 - 1 / D_\mu^i(\xi)$. -/
theorem one_sub_regSymbol_div_invSourceSymbol {ω β ν x₀ α : ℝ} (i : Fin 3) (hω : 0 < ω)
    (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (μ ξ : ℝ) :
    1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ =
      1 - 1 / (regFilterDenom i μ ξ : ℂ) := by
  rw [regSymbol_div_invSourceSymbol i hω hβ hν hx₀ hα₀ hα₁]

/-- Small-parameter consistency limit $\lim_{\mu \to 0^+} R_\mu^i(\xi) / \Lambda(\xi) = 1$
for every $\xi \in \mathbb{R}$. -/
theorem tendsto_regSymbol_div_invSourceSymbol {ω β ν x₀ α : ℝ} (i : Fin 3) (hω : 0 < ω)
    (hβ : 0 < β) (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (ξ : ℝ) :
    Tendsto (fun μ : ℝ ↦ regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)
      (𝓝[>] 0) (𝓝 1) := by
  simp_rw [regSymbol_div_invSourceSymbol i hω hβ hν hx₀ hα₀ hα₁ _ ξ]
  have hc := (continuous_regFilterDenom_uncurry i).comp
    (continuous_id.prodMk (continuous_const (y := ξ)))
  have hcont : Continuous (fun μ : ℝ ↦ (1 : ℂ) / (regFilterDenom i μ ξ : ℂ)) :=
    continuous_const.div (Complex.continuous_ofReal.comp hc) fun μ ↦
      Complex.ofReal_ne_zero.mpr (regFilterDenom_pos i μ ξ).ne'
  have hval : (1 : ℂ) / (regFilterDenom i 0 ξ : ℂ) = 1 := by fin_cases i <;> simp
  simpa only [hval] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private theorem filter_defect_bounds (i : Fin 3) (μ ξ : ℝ) :
    0 ≤ 1 - 1 / regFilterDenom i μ ξ ∧ 1 - 1 / regFilterDenom i μ ξ ≤ 1 :=
  ⟨sub_nonneg.mpr (div_le_one_of_le₀ (one_le_regFilterDenom i μ ξ) (regFilterDenom_pos i μ ξ).le),
    by linarith [one_div_pos.mpr (regFilterDenom_pos i μ ξ)]⟩

/-- Reduction of the complex Sobolev bias weight modulus to
$(1 + \xi^2)^{-p / 2} (1 - 1 / D_\mu^i(\xi))$. -/
theorem norm_bias_weight_eq {ω β ν x₀ α : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (p μ ξ : ℝ) :
    ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) * (1 - regSymbol i ω β ν x₀ α μ ξ /
        invSourceSymbol ω β ν x₀ α ξ)‖ =
      (1 + ξ ^ 2) ^ (-p / 2) * (1 - 1 / regFilterDenom i μ ξ) := by
  rw [one_sub_regSymbol_div_invSourceSymbol i hω hβ hν hx₀ hα₀ hα₁, show (1 : ℂ) - 1 /
      (regFilterDenom i μ ξ : ℂ) = ((1 - 1 / regFilterDenom i μ ξ : ℝ) : ℂ) by push_cast; ring,
    norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (filter_defect_bounds i μ ξ).1]

private theorem one_add_sq_rpow_neg_half_le_one {p : ℝ} (hp : 0 < p) (ξ : ℝ) :
    (1 + ξ ^ 2) ^ (-p / 2) ≤ 1 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ξ] : 1 ≤ 1 + ξ ^ 2)
    (by linarith : -p / 2 ≤ 0)

/-- The range of the Sobolev bias weight modulus is bounded above on $\mathbb{R}$ for $p > 0$. -/
theorem bddAbove_range_bias_weight {ω β ν x₀ α p μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) :
    BddAbove (Set.range fun ξ : ℝ ↦ ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) := by
  refine ⟨1, fun _ ⟨ξ, hξ⟩ ↦ ?_⟩
  rw [← hξ]; dsimp only; rw [norm_bias_weight_eq i hω hβ hν hx₀ hα₀ hα₁]
  obtain ⟨hf₀, hf₁⟩ := filter_defect_bounds i μ ξ
  linarith [mul_le_mul (one_add_sq_rpow_neg_half_le_one hp ξ) hf₁ hf₀ zero_le_one]

private theorem one_add_sq_rpow_neg_half_le {p ξ : ℝ} (hp : 0 < p) (hξ : 0 < |ξ|) :
    (1 + ξ ^ 2) ^ (-p / 2) ≤ |ξ| ^ (-p) := by
  have h1 : 0 < 1 + ξ ^ 2 := by positivity
  rw [show -p / 2 = -(p / 2) by ring, Real.rpow_neg h1.le, Real.rpow_neg (abs_nonneg ξ)]
  refine (inv_le_inv₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos hξ p)).mpr ?_
  have hle := Real.rpow_le_rpow (by positivity) (by rw [sq_abs]; linarith : |ξ| ^ 2 ≤ 1 + ξ ^ 2)
    (by positivity : 0 ≤ p / 2)
  rwa [← Real.rpow_natCast |ξ| 2, ← Real.rpow_mul (abs_nonneg ξ),
    show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring] at hle

private theorem bias_cutoff_le {f p μ ξ : ℝ} {k : ℕ} (hk : 0 < k) (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hfk : f ≤ μ ^ 2 * |ξ| ^ k) (hp : 0 < p) (hμ : 0 < μ) :
    (1 + ξ ^ 2) ^ (-p / 2) * f ≤ max (μ ^ (2 * p / k)) (μ ^ 2) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  set ξ₀ : ℝ := μ ^ (-(2 : ℝ) / k)
  have hξ₀_pos : 0 < ξ₀ := Real.rpow_pos_of_pos hμ _
  rcases le_or_gt ξ₀ |ξ| with hcase1 | hlt_cut
  · have hξ_pos : 0 < |ξ| := lt_of_lt_of_le hξ₀_pos hcase1
    have hpow_eq : (ξ₀ ^ p)⁻¹ = μ ^ (2 * p / k) := by
      simp only [ξ₀]; rw [← Real.rpow_mul hμ.le, ← Real.rpow_neg hμ.le]; congr 1; ring
    have hξ_pow : |ξ| ^ (-p) ≤ μ ^ (2 * p / k) := by
      rw [Real.rpow_neg (abs_nonneg ξ), ← hpow_eq]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hξ_pos p) (Real.rpow_pos_of_pos hξ₀_pos p)).mpr
        (Real.rpow_le_rpow hξ₀_pos.le hcase1 hp.le)
    exact ((mul_le_mul_of_nonneg_left hf₁ (by positivity)).trans (by
      rw [mul_one]; exact (one_add_sq_rpow_neg_half_le hp hξ_pos).trans hξ_pow)).trans
        (le_max_left _ _)
  · rcases lt_or_ge |ξ| 1 with hcase2 | hcase3
    · have hpowk : |ξ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg ξ) hcase2.le
      exact (le_trans (mul_le_mul (one_add_sq_rpow_neg_half_le_one hp ξ) hfk hf₀ zero_le_one)
        (by nlinarith)).trans (le_max_right _ _)
    · have hξ_pos : 0 < |ξ| := lt_of_lt_of_le zero_lt_one hcase3
      have hprod : (1 + ξ ^ 2) ^ (-p / 2) * f ≤ |ξ| ^ ((k : ℝ) - p) * μ ^ 2 := by
        calc (1 + ξ ^ 2) ^ (-p / 2) * f ≤ |ξ| ^ (-p) * (μ ^ 2 * |ξ| ^ k) :=
              mul_le_mul (one_add_sq_rpow_neg_half_le hp hξ_pos) hfk hf₀ (by positivity)
          _ = |ξ| ^ ((k : ℝ) - p) * μ ^ 2 := by
              rw [← Real.rpow_natCast |ξ| k, show |ξ| ^ (-p) * (μ ^ 2 * |ξ| ^ (k : ℝ)) =
                (|ξ| ^ (-p) * |ξ| ^ (k : ℝ)) * μ ^ 2 by ring, ← Real.rpow_add hξ_pos,
                show -p + (k : ℝ) = (k : ℝ) - p by ring]
      rcases le_or_gt p k with hpk | hpk
      · have hle : |ξ| ^ ((k : ℝ) - p) * μ ^ 2 ≤ μ ^ (2 * p / k) := by
          calc |ξ| ^ ((k : ℝ) - p) * μ ^ 2 ≤ ξ₀ ^ ((k : ℝ) - p) * μ ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (abs_nonneg ξ) hlt_cut.le (by linarith)) (by positivity)
            _ = μ ^ (2 * p / k) := by
                simp only [ξ₀]; rw [← Real.rpow_mul hμ.le, ← Real.rpow_natCast μ 2,
                  ← Real.rpow_add hμ]; congr 1; push_cast; field_simp [hkR]; ring
        exact (hprod.trans hle).trans (le_max_left _ _)
      · have hrpow : |ξ| ^ ((k : ℝ) - p) ≤ 1 := by
          rw [show (k : ℝ) - p = -(p - k) by ring, Real.rpow_neg (abs_nonneg ξ)]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow hcase3 (by linarith))
        exact (hprod.trans (by nlinarith [sq_nonneg μ])).trans (le_max_right _ _)

private theorem one_sub_one_div_one_add_le {u : ℝ} (hu : 0 ≤ u) : 1 - 1 / (1 + u) ≤ u := by
  rw [show 1 - 1 / (1 + u) = u / (1 + u) by field_simp [show 1 + u ≠ 0 by positivity]; ring]
  exact div_le_self hu (by linarith)

/-- Sharpened pointwise bias weight bound $\le \max(\mu^p, \mu^2)$ for $i = 0$ ($R_\mu^1$). -/
theorem norm_bias_weight_zero_le {ω β ν x₀ α p μ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ : 0 < μ) (ξ : ℝ) :
    ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) * (1 - regSymbol 0 ω β ν x₀ α μ ξ /
        invSourceSymbol ω β ν x₀ α ξ)‖ ≤ max (μ ^ p) (μ ^ 2) := by
  rw [norm_bias_weight_eq 0 hω hβ hν hx₀ hα₀ hα₁]
  obtain ⟨hf₀, hf₁⟩ := filter_defect_bounds 0 μ ξ
  have hfk : 1 - 1 / regFilterDenom 0 μ ξ ≤ μ ^ 2 * |ξ| ^ 2 := by
    rw [regFilterDenom_zero, sq_abs]; exact one_sub_one_div_one_add_le (by positivity)
  simpa only [Nat.cast_ofNat, show 2 * p / 2 = p by ring] using
    bias_cutoff_le (by decide : 0 < 2) hf₀ hf₁ hfk hp hμ

/-- Sharpened supremum bias weight bound $\le \max(\mu^p, \mu^2)$ for $i = 0$ ($R_\mu^1$). -/
theorem sSup_bias_weight_zero_le {ω β ν x₀ α p μ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ : 0 < μ) :
    sSup (Set.range fun ξ : ℝ ↦ ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol 0 ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) ≤ max (μ ^ p) (μ ^ 2) :=
  csSup_le (Set.range_nonempty _) fun _ ⟨ξ, hξ⟩ ↦
    hξ ▸ norm_bias_weight_zero_le hω hβ hν hx₀ hα₀ hα₁ hp hμ ξ

/-- Pointwise bias weight bound $\le \max(\mu^{p / 2}, \mu^2)$ for $i = 1$ ($R_\mu^2$). -/
theorem norm_bias_weight_one_le {ω β ν x₀ α p μ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ : 0 < μ) (ξ : ℝ) :
    ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) * (1 - regSymbol 1 ω β ν x₀ α μ ξ /
        invSourceSymbol ω β ν x₀ α ξ)‖ ≤ max (μ ^ (p / 2)) (μ ^ 2) := by
  rw [norm_bias_weight_eq 1 hω hβ hν hx₀ hα₀ hα₁]
  obtain ⟨hf₀, hf₁⟩ := filter_defect_bounds 1 μ ξ
  have hfk : 1 - 1 / regFilterDenom 1 μ ξ ≤ μ ^ 2 * |ξ| ^ 4 := by
    rw [regFilterDenom_one, abs_pow_four]; exact one_sub_one_div_one_add_le (by positivity)
  simpa only [Nat.cast_ofNat, show 2 * p / 4 = p / 2 by ring] using
    bias_cutoff_le (by decide : 0 < 4) hf₀ hf₁ hfk hp hμ

/-- Sharpened pointwise bias weight bound $\le \max(\mu^p, \mu^2)$ for $i = 2$ ($R_\mu^3$). -/
theorem norm_bias_weight_two_le {ω β ν x₀ α p μ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ : 0 < μ) (ξ : ℝ) :
    ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) * (1 - regSymbol 2 ω β ν x₀ α μ ξ /
        invSourceSymbol ω β ν x₀ α ξ)‖ ≤ max (μ ^ p) (μ ^ 2) := by
  rw [norm_bias_weight_eq 2 hω hβ hν hx₀ hα₀ hα₁]
  obtain ⟨hf₀, hf₁⟩ := filter_defect_bounds 2 μ ξ
  have hfk : 1 - 1 / regFilterDenom 2 μ ξ ≤ μ ^ 2 * |ξ| ^ 2 := by
    rw [regFilterDenom_two, one_div, ← Real.exp_neg, sq_abs]
    linarith [Real.add_one_le_exp (-(μ ^ 2 * ξ ^ 2 / 4)), sq_nonneg (μ * ξ)]
  simpa only [Nat.cast_ofNat, show 2 * p / 2 = p by ring] using
    bias_cutoff_le (by decide : 0 < 2) hf₀ hf₁ hfk hp hμ

/-- Sharpened supremum bias weight bound $\le \max(\mu^p, \mu^2)$ for $i = 2$ ($R_\mu^3$). -/
theorem sSup_bias_weight_two_le {ω β ν x₀ α p μ : ℝ} (hω : 0 < ω) (hβ : 0 < β) (hν : 0 < ν)
    (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ : 0 < μ) :
    sSup (Set.range fun ξ : ℝ ↦ ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol 2 ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) ≤ max (μ ^ p) (μ ^ 2) :=
  csSup_le (Set.range_nonempty _) fun _ ⟨ξ, hξ⟩ ↦
    hξ ▸ norm_bias_weight_two_le hω hβ hν hx₀ hα₀ hα₁ hp hμ ξ

/-- Unified sharpened pointwise bias weight bound $\le \max(\mu^{p / 2}, \mu^2)$ across all
$i \in \{0, 1, 2\}$ for $p > 0$ and $0 < \mu < 1$. -/
theorem norm_bias_weight_sharp_le {ω β ν x₀ α p μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) (ξ : ℝ) :
    ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) * (1 - regSymbol i ω β ν x₀ α μ ξ /
        invSourceSymbol ω β ν x₀ α ξ)‖ ≤ max (μ ^ (p / 2)) (μ ^ 2) := by
  have hm := max_le_max_right (μ ^ 2)
    (Real.rpow_le_rpow_of_exponent_ge hμ₀ hμ₁.le (by linarith : p / 2 ≤ p))
  fin_cases i
  · exact (norm_bias_weight_zero_le hω hβ hν hx₀ hα₀ hα₁ hp hμ₀ ξ).trans hm
  · exact norm_bias_weight_one_le hω hβ hν hx₀ hα₀ hα₁ hp hμ₀ ξ
  · exact (norm_bias_weight_two_le hω hβ hν hx₀ hα₀ hα₁ hp hμ₀ ξ).trans hm

/-- Unified sharpened supremum bias weight bound $\le \max(\mu^{p / 2}, \mu^2)$ across all
$i \in \{0, 1, 2\}$ for $p > 0$ and $0 < \mu < 1$. -/
theorem sSup_bias_weight_sharp_le {ω β ν x₀ α p μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) :
    sSup (Set.range fun ξ : ℝ ↦ ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) ≤
      max (μ ^ (p / 2)) (μ ^ 2) :=
  csSup_le (Set.range_nonempty _) fun _ ⟨ξ, hξ⟩ ↦
    hξ ▸ norm_bias_weight_sharp_le i hω hβ hν hx₀ hα₀ hα₁ hp hμ₀ hμ₁ ξ

/-- Pointwise Sobolev bias weight bound $\le \max(\mu^p, \mu^2, \mu^{p - 2})$ for $p > 0$ and
$0 < \mu < 1$. -/
theorem norm_bias_weight_le {ω β ν x₀ α p μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) (ξ : ℝ) :
    ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) * (1 - regSymbol i ω β ν x₀ α μ ξ /
        invSourceSymbol ω β ν x₀ α ξ)‖ ≤ max (μ ^ p) (max (μ ^ 2) (μ ^ (p - 2))) := by
  refine (norm_bias_weight_sharp_le i hω hβ hν hx₀ hα₀ hα₁ hp hμ₀ hμ₁ ξ).trans
    (max_le ?_ ((le_max_left _ _).trans (le_max_right _ _)))
  rcases le_or_gt p 4 with hp4 | hp4
  · exact (Real.rpow_le_rpow_of_exponent_ge hμ₀ hμ₁.le (by linarith)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact ((Real.rpow_natCast μ 2).symm ▸ Real.rpow_le_rpow_of_exponent_ge hμ₀ hμ₁.le
      (by push_cast; linarith : ((2 : ℕ) : ℝ) ≤ p / 2)).trans
        ((le_max_left _ _).trans (le_max_right _ _))

/-- Supremum Sobolev bias weight bound $\le \max(\mu^p, \mu^2, \mu^{p - 2})$ for $p > 0$ and
$0 < \mu < 1$. -/
theorem sSup_bias_weight_le {ω β ν x₀ α p μ : ℝ} (i : Fin 3) (hω : 0 < ω) (hβ : 0 < β)
    (hν : 0 < ν) (hx₀ : 0 < x₀) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hp : 0 < p) (hμ₀ : 0 < μ)
    (hμ₁ : μ < 1) :
    sSup (Set.range fun ξ : ℝ ↦ ‖((1 + ξ ^ 2) ^ (-p / 2) : ℝ) *
        (1 - regSymbol i ω β ν x₀ α μ ξ / invSourceSymbol ω β ν x₀ α ξ)‖) ≤
      max (μ ^ p) (max (μ ^ 2) (μ ^ (p - 2))) :=
  csSup_le (Set.range_nonempty _) fun _ ⟨ξ, hξ⟩ ↦
    hξ ▸ norm_bias_weight_le i hω hβ hν hx₀ hα₀ hα₁ hp hμ₀ hμ₁ ξ

end Papers.arxiv_2604_03055
