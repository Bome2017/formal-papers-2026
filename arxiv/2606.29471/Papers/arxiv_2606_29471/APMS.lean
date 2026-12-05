module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyadip Sarkar, "Structured Proper Loss
   Geometries for Multiclass Classification: Theory and Controlled Empirical Evaluation",
   arXiv:2606.29471 (v1), https://arxiv.org/abs/2606.29471v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29471.HPG
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.BregmanMirror.RelativeSmooth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Annealed Probability-Margin Shaping (APMS)

This module formalizes Annealed Probability-Margin Shaping (APMS) from `arXiv:2606.29471v1`
("Structured Proper Loss Geometries for Multiclass Classification: Theory and Controlled Empirical
Evaluation", Section 3.4 and Appendices A.5–A.6, Theorem 3).

## Main declarations

- `Papers.arxiv_2606_29471.softplus`,
  `Papers.arxiv_2606_29471.smoothedProbMargin`,
  `Papers.arxiv_2606_29471.apmsPenalty`,
  `Papers.arxiv_2606_29471.apmsAnnealCoeff`,
  `Papers.arxiv_2606_29471.apmsLoss`,
  `Papers.arxiv_2606_29471.apmsPenaltyRisk`:
  the smooth softplus function, the smoothed probability margin
  `m_τ(p, y) = p_y - τ log ∑_{j ≠ y} exp(p_j / τ)`, the bounded margin penalty
  `r(p, y) = ν softplus((κ - m_τ(p, y)) / ν)`, the polynomial annealing schedule `β_t`, and the
  time-indexed APMS objective `ℓ_{A,t}(p, y) = ℓ_H(p, y) + β_t r(p, y)`.
- `Papers.arxiv_2606_29471.apmsMarginMin`,
  `Papers.arxiv_2606_29471.apmsMarginMax`,
  `Papers.arxiv_2606_29471.apmsMarginMin_le_smoothedProbMargin`,
  `Papers.arxiv_2606_29471.smoothedProbMargin_le_apmsMarginMax`,
  `Papers.arxiv_2606_29471.exists_smoothedProbMargin_eq_apmsMarginMin`,
  `Papers.arxiv_2606_29471.exists_smoothedProbMargin_eq_apmsMarginMax`,
  `Papers.arxiv_2606_29471.apmsPenaltyMin`,
  `Papers.arxiv_2606_29471.apmsPenaltyBound`,
  `Papers.arxiv_2606_29471.apmsPenalty_bounds`:
  exact minimum `-τ log(exp(1 / τ) + K - 2)` and maximum `1 - τ log(K - 1)` of `m_τ(p, y)` over
  the probability simplex `probSimplex K` (`K ≥ 2`), with exact simplex attainment witnesses and
  induced lower and upper bounds on `r(p, y)` and `apmsPenaltyRisk`.
- `Papers.arxiv_2606_29471.hasGradientAt_smoothedProbMargin`,
  `Papers.arxiv_2606_29471.hasGradientAt_apmsPenalty`,
  `Papers.arxiv_2606_29471.norm_gradient_apmsPenalty_le`,
  `Papers.arxiv_2606_29471.hasGradientAt_apmsPenaltyRisk`,
  `Papers.arxiv_2606_29471.norm_gradient_apmsPenaltyRisk_le`:
  exact Euclidean gradients of `m_τ`, `r`, and `apmsPenaltyRisk`, and the uniform `√2` Euclidean
  gradient norm bound on `probSimplex K`.
- `Papers.arxiv_2606_29471.exists_minOn_apmsRisk`,
  `Papers.arxiv_2606_29471.norm_sub_le_sqrt_of_isMinOn_apmsRisk`,
  `Papers.arxiv_2606_29471.norm_sub_le_linear_of_isMinOn_apmsRisk`,
  `Papers.arxiv_2606_29471.tendsto_apms_minimizer_nhds`,
  `Papers.arxiv_2606_29471.apms_hpg_displacement_bounds`:
  existence of conditional minimizers `p_β^⋆ ∈ probSimplex K`, the square-root displacement
  bound `‖p_β^⋆ - η‖ ≤ √(2 β C_r / m)`, the linear displacement bound `‖p_β^⋆ - η‖ ≤ √2 β / m`,
  convergence `p_β^⋆ → η` as `β → 0⁺`, and direct instantiation for the HPG core.
- `Papers.arxiv_2606_29471.apmsLoss_eq_hpgLoss_of_le`,
  `Papers.arxiv_2606_29471.isStrictlyProperScore_apmsLoss_of_le`,
  `Papers.arxiv_2606_29471.not_isProperScore_of_add_apmsPenalty`,
  `Papers.arxiv_2606_29471.not_isProperScore_apmsLoss`,
  `Papers.arxiv_2606_29471.apmsWitness_properties`:
  terminal coincidence with `hpgLoss` (`t ≥ T_s`), the binary counterexample demonstrating that
  positive-`β` APMS is not generally proper, and a concrete `K = 3, R = 2` witness verifying all
  Theorem 3 guarantees.

## Source correspondence

- `manuscript_body.tex` (Section 3.4):
  - Smoothed probability margin `m_τ(p, y)`: `smoothedProbMargin`.
  - `\label{eq:apms-penalty}`: `apmsPenalty`.
  - `\label{eq:apms-loss}`: `apmsAnnealCoeff`, `apmsLoss`.
  - `\label{thm:apms}`, `\label{eq:apms-linear-bound}`:
    `apmsMarginMin`, `apmsMarginMax`, `apmsMarginMin_le_smoothedProbMargin`,
    `smoothedProbMargin_le_apmsMarginMax`, `apmsPenalty_bounds`,
    `norm_sub_le_sqrt_of_isMinOn_apmsRisk`, `norm_sub_le_linear_of_isMinOn_apmsRisk`,
    `tendsto_apms_minimizer_nhds`, `apms_hpg_displacement_bounds`.
- `appendix.tex` (Appendices A.5–A.6):
  - Proof of Theorem 3 and binary non-propriety counterexample for `β > 0`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2606_29471

/-! ### Softplus, smoothed probability margin, penalty, and annealing schedule -/

/-- The smooth softplus function `softplus(x) = log(1 + exp(x))`. -/
noncomputable def softplus (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp x)

/-- Definitional unfolding of `softplus`. -/
theorem softplus_def (x : ℝ) : softplus x = Real.log (1 + Real.exp x) :=
  rfl

private lemma one_add_exp_pos (x : ℝ) : 0 < 1 + Real.exp x :=
  add_pos zero_lt_one (Real.exp_pos x)

/-- `softplus x` is strictly positive for all `x : ℝ`. -/
theorem softplus_pos (x : ℝ) : 0 < softplus x :=
  Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos x))

/-- `softplus x` is nonnegative for all `x : ℝ`. -/
theorem softplus_nonneg (x : ℝ) : 0 ≤ softplus x :=
  (softplus_pos x).le

/-- `softplus` is strictly increasing on `ℝ`. -/
theorem strictMono_softplus : StrictMono softplus := by
  intro a b hab
  exact Real.log_lt_log (one_add_exp_pos a) (by gcongr)

/-- `softplus` is monotone on `ℝ`. -/
theorem mono_softplus : Monotone softplus :=
  strictMono_softplus.monotone

/-- `softplus` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_softplus {n : WithTop ℕ∞} : ContDiff ℝ n softplus :=
  ContDiff.log (contDiff_const.add Real.contDiff_exp) fun x ↦ (one_add_exp_pos x).ne'

/-- Exact derivative of `softplus`: `softplus'(x) = exp(x) / (1 + exp(x))`. -/
theorem hasDerivAt_softplus (x : ℝ) :
    HasDerivAt softplus (Real.exp x / (1 + Real.exp x)) x := by
  have h : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp y) (0 + Real.exp x) x :=
    (hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)
  rw [zero_add] at h
  exact h.log (one_add_exp_pos x).ne'

private lemma logistic_pos (x : ℝ) : 0 < Real.exp x / (1 + Real.exp x) :=
  div_pos (Real.exp_pos x) (one_add_exp_pos x)

private lemma logistic_lt_one (x : ℝ) : Real.exp x / (1 + Real.exp x) < 1 :=
  (div_lt_one (one_add_exp_pos x)).mpr (lt_one_add (Real.exp x))

private lemma abs_logistic_le_one (x : ℝ) : |Real.exp x / (1 + Real.exp x)| ≤ 1 := by
  rw [abs_of_pos (logistic_pos x)]
  exact (logistic_lt_one x).le

/-- The smoothed probability margin `m_τ(p, y) = p_y - τ log ∑_{j ≠ y} exp(p_j / τ)`. -/
noncomputable def smoothedProbMargin {K : ℕ} (tau : ℝ) (p : EuclideanSpace ℝ (Fin K))
    (y : Fin K) : ℝ :=
  p y - tau * (Finset.univ.erase y).logSumExp (fun j ↦ p j / tau)

/-- Definitional unfolding of `smoothedProbMargin`. -/
theorem smoothedProbMargin_def {K : ℕ} (tau : ℝ) (p : EuclideanSpace ℝ (Fin K))
    (y : Fin K) :
    smoothedProbMargin tau p y =
      p y - tau * Real.log (∑ j ∈ Finset.univ.erase y, Real.exp (p j / tau)) :=
  rfl

/-- The bounded APMS margin penalty `r(p, y) = ν softplus((κ - m_τ(p, y)) / ν)`. -/
noncomputable def apmsPenalty {K : ℕ} (tau nu kappa : ℝ) (p : EuclideanSpace ℝ (Fin K))
    (y : Fin K) : ℝ :=
  nu * softplus ((kappa - smoothedProbMargin tau p y) / nu)

/-- Definitional unfolding of `apmsPenalty`. -/
theorem apmsPenalty_def {K : ℕ} (tau nu kappa : ℝ) (p : EuclideanSpace ℝ (Fin K))
    (y : Fin K) :
    apmsPenalty tau nu kappa p y =
      nu * softplus ((kappa - smoothedProbMargin tau p y) / nu) :=
  rfl

/-- For `ν > 0`, `apmsPenalty` is strictly positive everywhere. -/
theorem apmsPenalty_pos {K : ℕ} (tau : ℝ) {nu : ℝ} (hnu : 0 < nu) (kappa : ℝ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    0 < apmsPenalty tau nu kappa p y :=
  mul_pos hnu (softplus_pos _)

/-- For `ν ≥ 0`, `apmsPenalty` is nonnegative everywhere. -/
theorem apmsPenalty_nonneg {K : ℕ} (tau : ℝ) {nu : ℝ} (hnu : 0 ≤ nu) (kappa : ℝ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    0 ≤ apmsPenalty tau nu kappa p y :=
  mul_nonneg hnu (softplus_nonneg _)

/-- Polynomial annealing coefficient `β_t = β_0 (1 - min(t / T_s, 1))^q` at optimization step `t`.
-/
noncomputable def apmsAnnealCoeff (beta0 Ts q : ℝ) (t : ℕ) : ℝ :=
  beta0 * (1 - min ((t : ℝ) / Ts) 1) ^ q

/-- Definitional unfolding of `apmsAnnealCoeff`. -/
theorem apmsAnnealCoeff_def (beta0 Ts q : ℝ) (t : ℕ) :
    apmsAnnealCoeff beta0 Ts q t = beta0 * (1 - min ((t : ℝ) / Ts) 1) ^ q :=
  rfl

/-- At `t = 0`, `apmsAnnealCoeff beta0 Ts q 0 = beta0`. -/
@[simp]
theorem apmsAnnealCoeff_zero (beta0 Ts q : ℝ) :
    apmsAnnealCoeff beta0 Ts q 0 = beta0 := by
  simp [apmsAnnealCoeff_def]

/-- For `β_0 ≥ 0`, `apmsAnnealCoeff beta0 Ts q t` is nonnegative at every step `t`. -/
theorem apmsAnnealCoeff_nonneg {beta0 : ℝ} (hbeta : 0 ≤ beta0) (Ts q : ℝ) (t : ℕ) :
    0 ≤ apmsAnnealCoeff beta0 Ts q t := by
  rw [apmsAnnealCoeff_def]
  have hbase : 0 ≤ 1 - min ((t : ℝ) / Ts) 1 := sub_nonneg.mpr (min_le_right _ _)
  exact mul_nonneg hbeta (Real.rpow_nonneg hbase q)

/-- For `β_0 > 0`, `T_s > 0`, and `t < T_s`, `apmsAnnealCoeff beta0 Ts q t` is strictly positive.
-/
theorem apmsAnnealCoeff_pos {beta0 Ts : ℝ} (hbeta : 0 < beta0) (hTs : 0 < Ts) (q : ℝ)
    {t : ℕ} (ht : (t : ℝ) < Ts) :
    0 < apmsAnnealCoeff beta0 Ts q t := by
  rw [apmsAnnealCoeff_def]
  have hmin : min ((t : ℝ) / Ts) 1 < 1 := min_lt_iff.mpr (Or.inl ((div_lt_one hTs).mpr ht))
  exact mul_pos hbeta (Real.rpow_pos_of_pos (sub_pos.mpr hmin) q)

/-- For `T_s > 0`, `q > 0`, and `t ≥ T_s`, `apmsAnnealCoeff beta0 Ts q t = 0`. -/
theorem apmsAnnealCoeff_eq_zero_of_le (beta0 : ℝ) {Ts q : ℝ} (hTs : 0 < Ts) (hq : 0 < q)
    {t : ℕ} (ht : Ts ≤ t) :
    apmsAnnealCoeff beta0 Ts q t = 0 := by
  rw [apmsAnnealCoeff_def]
  have hmin : min ((t : ℝ) / Ts) 1 = 1 := min_eq_right ((one_le_div hTs).mpr ht)
  rw [hmin, sub_self, Real.zero_rpow hq.ne', mul_zero]

/-- The step-`t` APMS objective `ℓ_{A,t}(p, y) = ℓ_H(p, y) + β_t r(p, y)`. -/
noncomputable def apmsLoss {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (tau nu kappa beta0 Ts q : ℝ) (t : ℕ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) : ℝ :=
  hpgLoss s lam a rho b w p y + apmsAnnealCoeff beta0 Ts q t * apmsPenalty tau nu kappa p y

/-- Definitional unfolding of `apmsLoss`. -/
theorem apmsLoss_def {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (tau nu kappa beta0 Ts q : ℝ) (t : ℕ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    apmsLoss s lam a rho b w tau nu kappa beta0 Ts q t p y =
      hpgLoss s lam a rho b w p y + apmsAnnealCoeff beta0 Ts q t * apmsPenalty tau nu kappa p y :=
  rfl

/-- At terminal and post-schedule steps `t ≥ T_s` (`T_s > 0`, `q > 0`), `apmsLoss` coincides
identically with `hpgLoss`. -/
theorem apmsLoss_eq_hpgLoss_of_le {K R : ℕ} (s lam : ℝ) (a rho b : Fin R → ℝ)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (tau nu kappa beta0 : ℝ) {Ts q : ℝ}
    (hTs : 0 < Ts) (hq : 0 < q) {t : ℕ} (ht : Ts ≤ t) :
    apmsLoss s lam a rho b w tau nu kappa beta0 Ts q t = hpgLoss s lam a rho b w := by
  ext p y
  rw [apmsLoss_def, apmsAnnealCoeff_eq_zero_of_le beta0 hTs hq ht, zero_mul, add_zero]

/-- At terminal and post-schedule steps `t ≥ T_s` (`T_s > 0`, `q > 0`), `apmsLoss` is strictly
proper on `probSimplex K` whenever the underlying HPG parameters satisfy `s > 0`, `λ > 0`,
`a_r ≥ 0`, and `ρ_r > 0`. -/
theorem isStrictlyProperScore_apmsLoss_of_le {K R : ℕ} {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) (tau nu kappa beta0 : ℝ) {Ts q : ℝ}
    (hTs : 0 < Ts) (hq : 0 < q) {t : ℕ} (ht : Ts ≤ t) :
    IsStrictlyProperScore K (apmsLoss s lam a rho b w tau nu kappa beta0 Ts q t) := by
  rw [apmsLoss_eq_hpgLoss_of_le s lam a rho b w tau nu kappa beta0 hTs hq ht]
  exact isStrictlyProperScore_hpgLoss hs hlam ha hrho w

/-- Conditional expected APMS penalty risk `R_pen(η, p) = ∑ y, η_y r(p, y)`. -/
noncomputable def apmsPenaltyRisk {K : ℕ} (tau nu kappa : ℝ)
    (η p : EuclideanSpace ℝ (Fin K)) : ℝ :=
  ∑ y : Fin K, η y * apmsPenalty tau nu kappa p y

/-- Definitional unfolding of `apmsPenaltyRisk`. -/
theorem apmsPenaltyRisk_def {K : ℕ} (tau nu kappa : ℝ) (η p : EuclideanSpace ℝ (Fin K)) :
    apmsPenaltyRisk tau nu kappa η p = ∑ y : Fin K, η y * apmsPenalty tau nu kappa p y :=
  rfl

/-! ### Exact margin extrema and penalty range on `probSimplex K` -/

/-- Exact global minimum of the smoothed probability margin `m_τ(p, y)` over `probSimplex K` for
`K ≥ 2` and `τ > 0`: `m_min = -τ log(exp(1 / τ) + K - 2)`. -/
noncomputable def apmsMarginMin (K : ℕ) (tau : ℝ) : ℝ :=
  -tau * Real.log (Real.exp (1 / tau) + (K : ℝ) - 2)

/-- Definitional unfolding of `apmsMarginMin`. -/
theorem apmsMarginMin_def (K : ℕ) (tau : ℝ) :
    apmsMarginMin K tau = -tau * Real.log (Real.exp (1 / tau) + (K : ℝ) - 2) :=
  rfl

/-- Exact global maximum of the smoothed probability margin `m_τ(p, y)` over `probSimplex K` for
`K ≥ 2` and `τ > 0`: `m_max = 1 - τ log(K - 1)`. -/
noncomputable def apmsMarginMax (K : ℕ) (tau : ℝ) : ℝ :=
  1 - tau * Real.log ((K : ℝ) - 1)

/-- Definitional unfolding of `apmsMarginMax`. -/
theorem apmsMarginMax_def (K : ℕ) (tau : ℝ) :
    apmsMarginMax K tau = 1 - tau * Real.log ((K : ℝ) - 1) :=
  rfl

/-- Exact lower bound on the APMS penalty `r(p, y)` over `probSimplex K`:
`ν softplus((κ - m_max) / ν)`. -/
noncomputable def apmsPenaltyMin (K : ℕ) (tau nu kappa : ℝ) : ℝ :=
  nu * softplus ((kappa - apmsMarginMax K tau) / nu)

/-- Definitional unfolding of `apmsPenaltyMin`. -/
theorem apmsPenaltyMin_def (K : ℕ) (tau nu kappa : ℝ) :
    apmsPenaltyMin K tau nu kappa = nu * softplus ((kappa - apmsMarginMax K tau) / nu) :=
  rfl

/-- Exact upper bound `C_r` on the APMS penalty `r(p, y)` over `probSimplex K`:
`C_r = ν softplus((κ - m_min) / ν)`. -/
noncomputable def apmsPenaltyBound (K : ℕ) (tau nu kappa : ℝ) : ℝ :=
  nu * softplus ((kappa - apmsMarginMin K tau) / nu)

/-- Definitional unfolding of `apmsPenaltyBound`. -/
theorem apmsPenaltyBound_def (K : ℕ) (tau nu kappa : ℝ) :
    apmsPenaltyBound K tau nu kappa = nu * softplus ((kappa - apmsMarginMin K tau) / nu) :=
  rfl

private lemma erase_nonempty {K : ℕ} (hK : 2 ≤ K) (y : Fin K) :
    (Finset.univ.erase y).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ y),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma card_erase_cast {K : ℕ} (hK : 1 ≤ K) (y : Fin K) :
    ((Finset.univ.erase y).card : ℝ) = (K : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hK, Nat.cast_one]

/-- **Lower bound on the smoothed probability margin**: for `K ≥ 2`, `τ > 0`, `p ∈ probSimplex K`,
and any class `y : Fin K`, `apmsMarginMin K tau ≤ smoothedProbMargin tau p y`. -/
theorem apmsMarginMin_le_smoothedProbMargin {K : ℕ} (hK : 2 ≤ K) {tau : ℝ} (htau : 0 < tau)
    {p : EuclideanSpace ℝ (Fin K)} (hp : p ∈ probSimplex K) (y : Fin K) :
    apmsMarginMin K tau ≤ smoothedProbMargin tau p y := by
  set S : Finset (Fin K) := Finset.univ.erase y
  have hS_ne : S.Nonempty := erase_nonempty hK y
  have hcard : (S.card : ℝ) = (K : ℝ) - 1 := card_erase_cast (by omega) y
  have hsum_p : ∑ j ∈ S, p j = 1 - p y := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ y), hp.2]
  have hterm : ∀ j ∈ S, Real.exp (p j / tau) ≤ 1 + p j * (Real.exp (1 / tau) - 1) := by
    intro j _
    have hj := mem_Icc_of_mem_probSimplex hp j
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / tau))
      (sub_nonneg.mpr hj.2) hj.1 (sub_add_cancel 1 (p j))
    have harg : (1 - p j) • (0 : ℝ) + p j • (1 / tau) = p j / tau := by
      simp only [smul_eq_mul]
      ring
    rw [harg, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
    linarith
  have hsum_le : ∑ j ∈ S, Real.exp (p j / tau) ≤ Real.exp (1 / tau) + (K : ℝ) - 2 := by
    have h1 : ∑ j ∈ S, Real.exp (p j / tau) ≤
        ∑ j ∈ S, (1 + p j * (Real.exp (1 / tau) - 1)) :=
      Finset.sum_le_sum hterm
    have h2 : ∑ j ∈ S, (1 + p j * (Real.exp (1 / tau) - 1)) =
        Real.exp (1 / tau) + (K : ℝ) - 2 - p y * (Real.exp (1 / tau) - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
        ← Finset.sum_mul, hsum_p]
      ring
    have hexp_ge : 0 ≤ Real.exp (1 / tau) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (one_div_nonneg.mpr htau.le))
    have hpy_nn : 0 ≤ p y * (Real.exp (1 / tau) - 1) := mul_nonneg (hp.1 y) hexp_ge
    linarith
  have hsum_pos : 0 < ∑ j ∈ S, Real.exp (p j / tau) := Finset.sum_exp_pos hS_ne _
  have hepy_ge : 1 ≤ Real.exp (p y / tau) := Real.one_le_exp (div_nonneg (hp.1 y) htau.le)
  have hdiv_le : (∑ j ∈ S, Real.exp (p j / tau)) / Real.exp (p y / tau) ≤
      Real.exp (1 / tau) + (K : ℝ) - 2 := by
    calc
      (∑ j ∈ S, Real.exp (p j / tau)) / Real.exp (p y / tau)
        ≤ (∑ j ∈ S, Real.exp (p j / tau)) / 1 :=
          div_le_div_of_nonneg_left hsum_pos.le zero_lt_one hepy_ge
      _ = ∑ j ∈ S, Real.exp (p j / tau) := div_one _
      _ ≤ Real.exp (1 / tau) + (K : ℝ) - 2 := hsum_le
  have hlog_le : S.logSumExp (fun j ↦ p j / tau) - p y / tau ≤
      Real.log (Real.exp (1 / tau) + (K : ℝ) - 2) := by
    rw [Finset.logSumExp_def, ← Real.log_exp (p y / tau),
      ← Real.log_div hsum_pos.ne' (Real.exp_ne_zero _)]
    exact Real.log_le_log (div_pos hsum_pos (Real.exp_pos _)) hdiv_le
  have hmul_le : tau * (S.logSumExp (fun j ↦ p j / tau) - p y / tau) ≤
      tau * Real.log (Real.exp (1 / tau) + (K : ℝ) - 2) :=
    mul_le_mul_of_nonneg_left hlog_le htau.le
  have hmul_eq : tau * (S.logSumExp (fun j ↦ p j / tau) - p y / tau) =
      tau * S.logSumExp (fun j ↦ p j / tau) - p y := by
    field_simp [htau.ne']
  rw [hmul_eq, Finset.logSumExp_def] at hmul_le
  rw [apmsMarginMin_def, smoothedProbMargin_def]
  linarith

/-- **Upper bound on the smoothed probability margin**: for `K ≥ 2`, `τ > 0`, `p ∈ probSimplex K`,
and any class `y : Fin K`, `smoothedProbMargin tau p y ≤ apmsMarginMax K tau`. -/
theorem smoothedProbMargin_le_apmsMarginMax {K : ℕ} (hK : 2 ≤ K) {tau : ℝ} (htau : 0 < tau)
    {p : EuclideanSpace ℝ (Fin K)} (hp : p ∈ probSimplex K) (y : Fin K) :
    smoothedProbMargin tau p y ≤ apmsMarginMax K tau := by
  set S : Finset (Fin K) := Finset.univ.erase y
  have hcard : (S.card : ℝ) = (K : ℝ) - 1 := card_erase_cast (by omega) y
  have hKm1_pos : 0 < (K : ℝ) - 1 := by
    have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hsum_p : ∑ j ∈ S, p j = 1 - p y := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ y), hp.2]
  set μ : ℝ := (1 - p y) / (((K : ℝ) - 1) * tau)
  have hterm : ∀ j ∈ S, Real.exp μ * (1 + (p j / tau - μ)) ≤ Real.exp (p j / tau) := by
    intro j _
    have hlin := Real.add_one_le_exp (p j / tau - μ)
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : 1 + (p j / tau - μ) ≤ Real.exp (p j / tau - μ)) (Real.exp_pos μ).le
    rwa [← Real.exp_add, add_sub_cancel] at hmul
  have hsum_ge : ((K : ℝ) - 1) * Real.exp μ ≤ ∑ j ∈ S, Real.exp (p j / tau) := by
    have h1 := Finset.sum_le_sum hterm
    have h2 : ∑ j ∈ S, Real.exp μ * (1 + (p j / tau - μ)) = ((K : ℝ) - 1) * Real.exp μ := by
      rw [← Finset.mul_sum]
      have hinner : ∑ j ∈ S, (1 + (p j / tau - μ)) = (K : ℝ) - 1 := by
        have hsub : ∀ j ∈ S, (1 + (p j / tau - μ)) = (1 - μ) + p j / tau := fun j _ ↦ by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          hcard, ← Finset.sum_div, hsum_p]
        dsimp only [μ]
        field_simp [hKm1_pos.ne', htau.ne']
        ring
      rw [hinner]
      ring
    linarith
  have hlog_ge : Real.log ((K : ℝ) - 1) + μ ≤ S.logSumExp (fun j ↦ p j / tau) := by
    rw [Finset.logSumExp_def, ← Real.log_exp μ, ← Real.log_mul hKm1_pos.ne' (Real.exp_ne_zero μ)]
    exact Real.log_le_log (mul_pos hKm1_pos (Real.exp_pos μ)) hsum_ge
  have hmul_ge : tau * Real.log ((K : ℝ) - 1) + (1 - p y) / ((K : ℝ) - 1) ≤
      tau * S.logSumExp (fun j ↦ p j / tau) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ge htau.le
    have hmul_eq : tau * (Real.log ((K : ℝ) - 1) + μ) =
        tau * Real.log ((K : ℝ) - 1) + (1 - p y) / ((K : ℝ) - 1) := by
      dsimp only [μ]
      field_simp [hKm1_pos.ne', htau.ne']
    rwa [hmul_eq] at h1
  have hpy_le : p y ≤ 1 := (mem_Icc_of_mem_probSimplex hp y).2
  have hgap_nn : 0 ≤ (1 - p y) / ((K : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr hpy_le) hKm1_pos.le
  rw [smoothedProbMargin_def, apmsMarginMax_def]
  change p y - tau * S.logSumExp (fun j ↦ p j / tau) ≤ 1 - tau * Real.log (↑K - 1)
  linarith

/-- For `K ≥ 2` and any competitor class `y' ≠ y`, the vertex distribution `e_{y'}` achieves the
exact global minimum `apmsMarginMin K tau`. -/
theorem smoothedProbMargin_single_ne {K : ℕ} (hK : 2 ≤ K) (tau : ℝ) {y y' : Fin K}
    (hne : y' ≠ y) :
    smoothedProbMargin tau (EuclideanSpace.single y' (1 : ℝ)) y = apmsMarginMin K tau := by
  set S : Finset (Fin K) := Finset.univ.erase y
  have hy'_mem : y' ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y'⟩
  have hcard_erase : ((S.erase y').card : ℝ) = (K : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem hy'_mem, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub, Nat.cast_sub hK]
    norm_num
  have hsum : ∑ j ∈ S, Real.exp ((EuclideanSpace.single y' (1 : ℝ)) j / tau) =
      Real.exp (1 / tau) + (K : ℝ) - 2 := by
    rw [← Finset.add_sum_erase S (fun j ↦ Real.exp ((EuclideanSpace.single y' (1 : ℝ)) j / tau))
      hy'_mem]
    have hrest : ∑ j ∈ S.erase y', Real.exp ((EuclideanSpace.single y' (1 : ℝ)) j / tau) =
        (K : ℝ) - 2 := by
      have hterm : ∀ j ∈ S.erase y',
          Real.exp ((EuclideanSpace.single y' (1 : ℝ)) j / tau) = 1 := by
        intro j hj
        have hjy' : j ≠ y' := (Finset.mem_erase.mp hj).1
        simp [hjy']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase]
    have hy'_val : (EuclideanSpace.single y' (1 : ℝ)) y' = 1 := by simp
    rw [hy'_val, hrest]
    ring
  have hy_val : (EuclideanSpace.single y' (1 : ℝ)) y = 0 := by
    simp [hne.symm]
  rw [smoothedProbMargin_def, apmsMarginMin_def, hy_val, hsum]
  ring

/-- Existence of a simplex witness attaining `apmsMarginMin K tau` for every class `y` when `K ≥ 2`.
-/
theorem exists_smoothedProbMargin_eq_apmsMarginMin {K : ℕ} (hK : 2 ≤ K) (tau : ℝ) (y : Fin K) :
    ∃ p ∈ probSimplex K, smoothedProbMargin tau p y = apmsMarginMin K tau := by
  have hy'_ex : ∃ y' : Fin K, y' ≠ y := by
    rcases eq_or_ne y ⟨0, by omega⟩ with rfl | hy0
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, hy0.symm⟩
  obtain ⟨y', hy'⟩ := hy'_ex
  exact ⟨EuclideanSpace.single y' (1 : ℝ), single_mem_probSimplex y',
    smoothedProbMargin_single_ne hK tau hy'⟩

/-- For `K ≥ 2`, the truthful vertex distribution `e_y` achieves the exact global maximum
`apmsMarginMax K tau`. -/
theorem smoothedProbMargin_single_self {K : ℕ} (hK : 2 ≤ K) (tau : ℝ) (y : Fin K) :
    smoothedProbMargin tau (EuclideanSpace.single y (1 : ℝ)) y = apmsMarginMax K tau := by
  set S : Finset (Fin K) := Finset.univ.erase y
  have hcard : (S.card : ℝ) = (K : ℝ) - 1 := card_erase_cast (by omega) y
  have hsum : ∑ j ∈ S, Real.exp ((EuclideanSpace.single y (1 : ℝ)) j / tau) = (K : ℝ) - 1 := by
    have hterm : ∀ j ∈ S, Real.exp ((EuclideanSpace.single y (1 : ℝ)) j / tau) = 1 := by
      intro j hj
      have hjy : j ≠ y := (Finset.mem_erase.mp hj).1
      simp [hjy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hy_val : (EuclideanSpace.single y (1 : ℝ)) y = 1 := by simp
  rw [smoothedProbMargin_def, apmsMarginMax_def, hy_val, hsum]

/-- Existence of a simplex witness attaining `apmsMarginMax K tau` for every class `y` when `K ≥ 2`.
-/
theorem exists_smoothedProbMargin_eq_apmsMarginMax {K : ℕ} (hK : 2 ≤ K) (tau : ℝ) (y : Fin K) :
    ∃ p ∈ probSimplex K, smoothedProbMargin tau p y = apmsMarginMax K tau :=
  ⟨EuclideanSpace.single y (1 : ℝ), single_mem_probSimplex y,
    smoothedProbMargin_single_self hK tau y⟩

/-- For `K ≥ 2` and `τ > 0`, `apmsMarginMin K tau ≤ apmsMarginMax K tau`. -/
theorem apmsMarginMin_le_apmsMarginMax {K : ℕ} (hK : 2 ≤ K) {tau : ℝ} (htau : 0 < tau) :
    apmsMarginMin K tau ≤ apmsMarginMax K tau :=
  (apmsMarginMin_le_smoothedProbMargin hK htau (single_mem_probSimplex ⟨0, by omega⟩)
    ⟨0, by omega⟩).trans
    (smoothedProbMargin_le_apmsMarginMax hK htau (single_mem_probSimplex ⟨0, by omega⟩)
      ⟨0, by omega⟩)

/-- **Two-sided penalty range bound**: for `K ≥ 2`, `τ > 0`, `ν > 0`, `p ∈ probSimplex K`, and
`y : Fin K`, `apmsPenaltyMin K tau nu kappa ≤ apmsPenalty tau nu kappa p y ≤ C_r`. -/
theorem apmsPenalty_bounds {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ} (htau : 0 < tau) (hnu : 0 < nu)
    (kappa : ℝ) {p : EuclideanSpace ℝ (Fin K)} (hp : p ∈ probSimplex K) (y : Fin K) :
    apmsPenaltyMin K tau nu kappa ≤ apmsPenalty tau nu kappa p y ∧
      apmsPenalty tau nu kappa p y ≤ apmsPenaltyBound K tau nu kappa := by
  have hmin := apmsMarginMin_le_smoothedProbMargin hK htau hp y
  have hmax := smoothedProbMargin_le_apmsMarginMax hK htau hp y
  refine ⟨?_, ?_⟩
  · rw [apmsPenaltyMin_def, apmsPenalty_def]
    refine mul_le_mul_of_nonneg_left (mono_softplus ?_) hnu.le
    exact div_le_div_of_nonneg_right (sub_le_sub_left hmax kappa) hnu.le
  · rw [apmsPenalty_def, apmsPenaltyBound_def]
    refine mul_le_mul_of_nonneg_left (mono_softplus ?_) hnu.le
    exact div_le_div_of_nonneg_right (sub_le_sub_left hmin kappa) hnu.le

/-- `apmsPenaltyBound K tau nu kappa` (`C_r`) is strictly positive whenever `ν > 0`. -/
theorem apmsPenaltyBound_pos (K : ℕ) (tau : ℝ) {nu : ℝ} (hnu : 0 < nu) (kappa : ℝ) :
    0 < apmsPenaltyBound K tau nu kappa :=
  mul_pos hnu (softplus_pos _)

/-- Existence of a simplex witness attaining `apmsPenaltyMin K tau nu kappa` for `K ≥ 2`. -/
theorem exists_apmsPenalty_eq_min {K : ℕ} (hK : 2 ≤ K) (tau nu kappa : ℝ) (y : Fin K) :
    ∃ p ∈ probSimplex K, apmsPenalty tau nu kappa p y = apmsPenaltyMin K tau nu kappa := by
  obtain ⟨p, hp, hpm⟩ := exists_smoothedProbMargin_eq_apmsMarginMax hK tau y
  exact ⟨p, hp, by simp only [apmsPenalty_def, apmsPenaltyMin_def, hpm]⟩

/-- Existence of a simplex witness attaining `apmsPenaltyBound K tau nu kappa` (`C_r`) for `K ≥ 2`.
-/
theorem exists_apmsPenalty_eq_bound {K : ℕ} (hK : 2 ≤ K) (tau nu kappa : ℝ) (y : Fin K) :
    ∃ p ∈ probSimplex K, apmsPenalty tau nu kappa p y = apmsPenaltyBound K tau nu kappa := by
  obtain ⟨p, hp, hpm⟩ := exists_smoothedProbMargin_eq_apmsMarginMin hK tau y
  exact ⟨p, hp, by simp only [apmsPenalty_def, apmsPenaltyBound_def, hpm]⟩

/-- **Two-sided conditional penalty risk bounds**: for `K ≥ 2`, `τ > 0`, `ν > 0`, and
`η, p ∈ probSimplex K`, `apmsPenaltyMin K tau nu kappa ≤ apmsPenaltyRisk tau nu kappa η p ≤ C_r`. -/
theorem apmsPenaltyRisk_bounds {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ} (htau : 0 < tau) (hnu : 0 < nu)
    (kappa : ℝ) {η p : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K)
    (hp : p ∈ probSimplex K) :
    apmsPenaltyMin K tau nu kappa ≤ apmsPenaltyRisk tau nu kappa η p ∧
      apmsPenaltyRisk tau nu kappa η p ≤ apmsPenaltyBound K tau nu kappa := by
  rw [apmsPenaltyRisk_def]
  refine ⟨?_, ?_⟩
  · calc
      apmsPenaltyMin K tau nu kappa
        = ∑ y : Fin K, η y * apmsPenaltyMin K tau nu kappa := by
          rw [← Finset.sum_mul, hη.2, one_mul]
      _ ≤ ∑ y : Fin K, η y * apmsPenalty tau nu kappa p y :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (apmsPenalty_bounds hK htau hnu kappa hp y).1 (hη.1 y)
  · calc
      ∑ y : Fin K, η y * apmsPenalty tau nu kappa p y
        ≤ ∑ y : Fin K, η y * apmsPenaltyBound K tau nu kappa :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (apmsPenalty_bounds hK htau hnu kappa hp y).2 (hη.1 y)
      _ = apmsPenaltyBound K tau nu kappa := by rw [← Finset.sum_mul, hη.2, one_mul]

/-! ### Smoothness and Euclidean gradients of margin, penalty, and conditional risk -/

/-- For `K ≥ 2`, `smoothedProbMargin tau · y` is `C^∞` smooth on `EuclideanSpace ℝ (Fin K)`. -/
theorem contDiff_smoothedProbMargin {K : ℕ} (hK : 2 ≤ K) {n : WithTop ℕ∞} (tau : ℝ)
    (y : Fin K) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin K) ↦ smoothedProbMargin tau p y) := by
  have h1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin K) ↦ p y) :=
    (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin K) ↦ ∑ j ∈ Finset.univ.erase y, Real.exp (p j / tau)) := by
    refine ContDiff.sum fun j _ ↦ ?_
    exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ).contDiff.div_const tau).exp
  have hpos : ∀ p : EuclideanSpace ℝ (Fin K),
      (∑ j ∈ Finset.univ.erase y, Real.exp (p j / tau)) ≠ 0 :=
    fun p ↦ (Finset.sum_exp_pos (erase_nonempty hK y) _).ne'
  exact h1.sub (contDiff_const.mul (h2.log hpos))

/-- For `K ≥ 2`, `apmsPenalty tau nu kappa · y` is `C^∞` smooth on `EuclideanSpace ℝ (Fin K)`. -/
theorem contDiff_apmsPenalty {K : ℕ} (hK : 2 ≤ K) {n : WithTop ℕ∞} (tau nu kappa : ℝ)
    (y : Fin K) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin K) ↦ apmsPenalty tau nu kappa p y) :=
  contDiff_const.mul
    (contDiff_softplus.comp
      ((contDiff_const.sub (contDiff_smoothedProbMargin hK tau y)).div_const nu))

/-- For `K ≥ 2`, `apmsPenaltyRisk tau nu kappa η` is `C^∞` smooth on `EuclideanSpace ℝ (Fin K)`. -/
theorem contDiff_apmsPenaltyRisk {K : ℕ} (hK : 2 ≤ K) {n : WithTop ℕ∞} (tau nu kappa : ℝ)
    (η : EuclideanSpace ℝ (Fin K)) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin K) ↦ apmsPenaltyRisk tau nu kappa η p) :=
  ContDiff.sum fun y _ ↦ contDiff_const.mul (contDiff_apmsPenalty hK tau nu kappa y)

/-- Softmax distribution supported on the competing classes `j ≠ y`:
`(competingSoftmaxVec tau p y)_y = 0` and `(competingSoftmaxVec tau p y)_j =
exp(p_j / τ) / ∑_{i ≠ y} exp(p_i / τ)` for `j ≠ y`. -/
noncomputable def competingSoftmaxVec {K : ℕ} (tau : ℝ) (p : EuclideanSpace ℝ (Fin K))
    (y : Fin K) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun j ↦
    if j = y then 0 else Real.exp (p j / tau) / ∑ i ∈ Finset.univ.erase y, Real.exp (p i / tau)

/-- Coordinate evaluation of `competingSoftmaxVec`. -/
@[simp, grind =]
theorem competingSoftmaxVec_apply {K : ℕ} (tau : ℝ) (p : EuclideanSpace ℝ (Fin K))
    (y j : Fin K) :
    competingSoftmaxVec tau p y j =
      if j = y then 0
      else Real.exp (p j / tau) / ∑ i ∈ Finset.univ.erase y, Real.exp (p i / tau) :=
  rfl

/-- For `K ≥ 2`, `competingSoftmaxVec tau p y` belongs to `probSimplex K`. -/
theorem competingSoftmaxVec_mem_probSimplex {K : ℕ} (hK : 2 ≤ K) (tau : ℝ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    competingSoftmaxVec tau p y ∈ probSimplex K := by
  set S : Finset (Fin K) := Finset.univ.erase y
  have hsum_pos : 0 < ∑ i ∈ S, Real.exp (p i / tau) := Finset.sum_exp_pos (erase_nonempty hK y) _
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [competingSoftmaxVec_apply]
    split_ifs
    · exact le_rfl
    · positivity
  · rw [← Finset.add_sum_erase Finset.univ (fun j ↦ competingSoftmaxVec tau p y j)
      (Finset.mem_univ y)]
    have hy_zero : competingSoftmaxVec tau p y y = 0 := by simp [competingSoftmaxVec_apply]
    have hrest : ∑ j ∈ S, competingSoftmaxVec tau p y j =
        (∑ j ∈ S, Real.exp (p j / tau)) / ∑ i ∈ S, Real.exp (p i / tau) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjy : j ≠ y := (Finset.mem_erase.mp hj).1
      simp only [competingSoftmaxVec_apply, hjy, ↓reduceIte]
      rfl
    rw [hy_zero, zero_add, hrest, div_self hsum_pos.ne']

/-- **Euclidean norm bound on `∇_p m_τ(p, y) = e_y - q_{-y}`**: for `K ≥ 2`,
`‖e_y - competingSoftmaxVec tau p y‖ ≤ √2`. -/
theorem norm_single_sub_competingSoftmaxVec_le {K : ℕ} (hK : 2 ≤ K) (tau : ℝ)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    ‖EuclideanSpace.single y (1 : ℝ) - competingSoftmaxVec tau p y‖ ≤ Real.sqrt 2 :=
  norm_sub_le_sqrt_two_of_mem_probSimplex (single_mem_probSimplex y)
    (competingSoftmaxVec_mem_probSimplex hK tau p y)

/-- **Exact Euclidean gradient of `smoothedProbMargin`**: for `K ≥ 2` and `τ ≠ 0`,
`∇_p m_τ(p, y) = e_y - q_{-y}(p)`. -/
theorem hasGradientAt_smoothedProbMargin {K : ℕ} (hK : 2 ≤ K) {tau : ℝ} (htau : tau ≠ 0)
    (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    HasGradientAt (fun q ↦ smoothedProbMargin tau q y)
      (EuclideanSpace.single y (1 : ℝ) - competingSoftmaxVec tau p y) p := by
  set S : Finset (Fin K) := Finset.univ.erase y
  set Z : ℝ := ∑ i ∈ S, Real.exp (p i / tau)
  have hZ_pos : 0 < Z := Finset.sum_exp_pos (erase_nonempty hK y) _
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  let projCLM : Fin K → (EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
  have hterm : ∀ j : Fin K,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin K) ↦ Real.exp (q j / tau))
        ((tau⁻¹ * Real.exp (p j / tau)) • projCLM j) p := by
    intro j
    have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin K) ↦ q j / tau)
        (tau⁻¹ • projCLM j) p := by
      have hmul : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin K) ↦ tau⁻¹ * projCLM j q)
          (tau⁻¹ • projCLM j) p :=
        (projCLM j).hasFDerivAt.const_mul tau⁻¹
      convert hmul using 1
      ext q
      simp [projCLM, div_eq_inv_mul]
    have hexp := hlin.exp
    convert hexp using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin K) ↦ ∑ j ∈ S, Real.exp (q j / tau))
      (∑ j ∈ S, (tau⁻¹ * Real.exp (p j / tau)) • projCLM j) p :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hlog : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin K) ↦ tau * Real.log (∑ j ∈ S, Real.exp (q j / tau)))
      (tau • (Z⁻¹ • ∑ j ∈ S, (tau⁻¹ * Real.exp (p j / tau)) • projCLM j)) p :=
    (hsum.log hZ_ne).const_mul tau
  have htotal := (projCLM y).hasFDerivAt.sub hlog
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htotal.congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, sum_apply, projCLM, PiLp.proj_apply,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, PiLp.sub_apply, PiLp.single_apply, competingSoftmaxVec_apply, smul_eq_mul]
  have hsingle : (∑ i : Fin K, v i * ((if i = y then (1 : ℝ) else 0) -
      if i = y then 0 else Real.exp (p i / tau) / Z)) =
      v y - ∑ j ∈ S, (Real.exp (p j / tau) / Z) * v j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
    simp only [↓reduceIte, sub_zero, mul_one]
    rw [sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    change (∑ j ∈ S, v j * ((if j = y then (1 : ℝ) else 0) -
        if j = y then 0 else Real.exp (p j / tau) / Z)) =
      ∑ j ∈ S, -((Real.exp (p j / tau) / Z) * v j)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjy : j ≠ y := (Finset.mem_erase.mp hj).1
    simp only [hjy, ↓reduceIte]
    ring
  rw [hsingle]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [htau, hZ_ne]

/-- **Exact Euclidean gradient of `apmsPenalty`**: for `K ≥ 2`, `τ ≠ 0`, `ν ≠ 0`,
`∇_p r(p, y) = -σ'((κ - m_τ(p, y)) / ν) • (e_y - q_{-y}(p))`. -/
theorem hasGradientAt_apmsPenalty {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ} (htau : tau ≠ 0)
    (hnu : nu ≠ 0) (kappa : ℝ) (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    HasGradientAt (fun q ↦ apmsPenalty tau nu kappa q y)
      (-(Real.exp ((kappa - smoothedProbMargin tau p y) / nu) /
          (1 + Real.exp ((kappa - smoothedProbMargin tau p y) / nu))) •
        (EuclideanSpace.single y (1 : ℝ) - competingSoftmaxVec tau p y)) p := by
  let u : EuclideanSpace ℝ (Fin K) → ℝ := fun q ↦ (kappa - smoothedProbMargin tau q y) / nu
  have hu : HasFDerivAt u
      ((-nu⁻¹) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K))
        (EuclideanSpace.single y (1 : ℝ) - competingSoftmaxVec tau p y)) p := by
    have hsub := (hasGradientAt_smoothedProbMargin hK htau p y).hasFDerivAt.const_sub kappa
    have hmul := hsub.const_mul nu⁻¹
    convert hmul using 1
    · ext q
      simp only [u, div_eq_inv_mul]
    · ext v
      simp only [smul_apply, neg_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      ring
  have hcomp := ((hasDerivAt_softplus (u p)).comp_hasFDerivAt p hu).const_mul nu
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul, u]
  field_simp [hnu]

/-- **Euclidean norm bound on `∇_p r(p, y)`**: for `K ≥ 2`, `τ ≠ 0`, `ν ≠ 0`,
`‖∇_p r(p, y)‖ ≤ √2`. -/
theorem norm_gradient_apmsPenalty_le {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ} (htau : tau ≠ 0)
    (hnu : nu ≠ 0) (kappa : ℝ) (p : EuclideanSpace ℝ (Fin K)) (y : Fin K) :
    ‖gradient (fun q ↦ apmsPenalty tau nu kappa q y) p‖ ≤ Real.sqrt 2 := by
  rw [(hasGradientAt_apmsPenalty hK htau hnu kappa p y).gradient, norm_smul, Real.norm_eq_abs,
    abs_neg]
  have h1 := abs_logistic_le_one ((kappa - smoothedProbMargin tau p y) / nu)
  have h2 := norm_single_sub_competingSoftmaxVec_le hK tau p y
  calc
    |Real.exp ((kappa - smoothedProbMargin tau p y) / nu) /
        (1 + Real.exp ((kappa - smoothedProbMargin tau p y) / nu))| *
        ‖EuclideanSpace.single y (1 : ℝ) - competingSoftmaxVec tau p y‖
      ≤ 1 * Real.sqrt 2 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = Real.sqrt 2 := one_mul _

/-- **Exact Euclidean gradient of `apmsPenaltyRisk`**: for `K ≥ 2`, `τ ≠ 0`, `ν ≠ 0`,
`∇_p R_pen(η, p) = ∑ y, η_y • ∇_p r(p, y)`. -/
theorem hasGradientAt_apmsPenaltyRisk {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ} (htau : tau ≠ 0)
    (hnu : nu ≠ 0) (kappa : ℝ) (η p : EuclideanSpace ℝ (Fin K)) :
    HasGradientAt (fun q ↦ apmsPenaltyRisk tau nu kappa η q)
      (∑ y : Fin K, η y • gradient (fun q ↦ apmsPenalty tau nu kappa q y) p) p := by
  have hterm : ∀ y : Fin K,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin K) ↦ η y * apmsPenalty tau nu kappa q y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K))
          (η y • gradient (fun q ↦ apmsPenalty tau nu kappa q y) p)) p := by
    intro y
    have h := (hasGradientAt_apmsPenalty hK htau hnu kappa p y).hasFDerivAt
    rw [← (hasGradientAt_apmsPenalty hK htau hnu kappa p y).gradient] at h
    have hmul := h.const_mul (η y)
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  have hsum : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin K) ↦ ∑ y : Fin K, η y * apmsPenalty tau nu kappa q y)
      (∑ y : Fin K, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K))
        (η y • gradient (fun q ↦ apmsPenalty tau nu kappa q y) p)) p :=
    HasFDerivAt.fun_sum fun y _ ↦ hterm y
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, InnerProductSpace.toDual_apply_apply, sum_inner]

/-- **Euclidean norm bound on `∇_p R_pen(η, p)`**: for `K ≥ 2`, `τ ≠ 0`, `ν ≠ 0`, and any true
distribution `η ∈ probSimplex K`, `‖∇_p R_pen(η, p)‖ ≤ √2`. -/
theorem norm_gradient_apmsPenaltyRisk_le {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ} (htau : tau ≠ 0)
    (hnu : nu ≠ 0) (kappa : ℝ) {η : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K)
    (p : EuclideanSpace ℝ (Fin K)) :
    ‖gradient (fun q ↦ apmsPenaltyRisk tau nu kappa η q) p‖ ≤ Real.sqrt 2 := by
  rw [(hasGradientAt_apmsPenaltyRisk hK htau hnu kappa η p).gradient]
  calc
    ‖∑ y : Fin K, η y • gradient (fun q ↦ apmsPenalty tau nu kappa q y) p‖
      ≤ ∑ y : Fin K, ‖η y • gradient (fun q ↦ apmsPenalty tau nu kappa q y) p‖ :=
        norm_sum_le _ _
    _ = ∑ y : Fin K, η y * ‖gradient (fun q ↦ apmsPenalty tau nu kappa q y) p‖ := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hη.1 y)]
    _ ≤ ∑ y : Fin K, η y * Real.sqrt 2 :=
        Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (norm_gradient_apmsPenalty_le hK htau hnu kappa p y) (hη.1 y)
    _ = Real.sqrt 2 := by rw [← Finset.sum_mul, hη.2, one_mul]

/-! ### Conditional target displacement bounds, existence, and convergence -/

/-- **Existence of conditional APMS minimizers on `probSimplex K`**: for `K ≥ 2` and any `C²`
generator `F` on an open set `U ⊇ probSimplex K`, the regularized conditional risk
`R_0(η, p) + β R_pen(η, p)` attains a global minimum on `probSimplex K`. -/
theorem exists_minOn_apmsRisk {K : ℕ} (hK : 2 ≤ K)
    {U : Set (EuclideanSpace ℝ (Fin K))} {F : EuclideanSpace ℝ (Fin K) → ℝ}
    (hU : IsOpen U) (hsub : probSimplex K ⊆ U) (hF : ContDiffOn ℝ 2 F U)
    (tau nu kappa beta : ℝ) (η : EuclideanSpace ℝ (Fin K)) :
    ∃ p_star ∈ probSimplex K,
      IsMinOn (fun p ↦ conditionalRisk F η p + beta * apmsPenaltyRisk tau nu kappa η p)
        (probSimplex K) p_star := by
  have : NeZero K := ⟨by omega⟩
  have hF_cont : ContinuousOn F U := hF.continuousOn
  have hfderiv_cont : ContinuousOn (fderiv ℝ F) U :=
    hF.continuousOn_fderiv_of_isOpen hU (by decide)
  have hpair_cont : Continuous
      (fun q : (EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin K) ↦ q.1 q.2) :=
    isBoundedBilinearMap_apply.continuous
  have hscore_cont : ∀ y : Fin K,
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) ↦ bregmanScore F p y) (probSimplex K) := by
    intro y
    have heq : (fun p : EuclideanSpace ℝ (Fin K) ↦ bregmanScore F p y) =
        fun p ↦ F (EuclideanSpace.single y (1 : ℝ)) - F p -
          fderiv ℝ F p (EuclideanSpace.single y (1 : ℝ) - p) :=
      funext fun p ↦ bregmanScore_def F p y
    rw [heq]
    have hdiff_vec : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin K) ↦ EuclideanSpace.single y (1 : ℝ) - p)
        (probSimplex K) :=
      (continuous_const.sub continuous_id).continuousOn
    have happly_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin K) ↦
          fderiv ℝ F p (EuclideanSpace.single y (1 : ℝ) - p)) (probSimplex K) :=
      hpair_cont.comp_continuousOn ((hfderiv_cont.mono hsub).prodMk hdiff_vec)
    exact (continuousOn_const.sub (hF_cont.mono hsub)).sub happly_cont
  have hcond_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) ↦ conditionalRisk F η p) (probSimplex K) := by
    have hsum_cont : ∀ s : Finset (Fin K), ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin K) ↦ ∑ y ∈ s, η y * bregmanScore F p y)
        (probSimplex K) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [continuousOn_const]
      | insert y s hy ih =>
        have hfun : (fun p : EuclideanSpace ℝ (Fin K) ↦
              ∑ x ∈ insert y s, η x * bregmanScore F p x) =
            fun p ↦ η y * bregmanScore F p y + ∑ x ∈ s, η x * bregmanScore F p x := by
          ext p
          simp [Finset.sum_insert hy]
        rw [hfun]
        exact (continuousOn_const.mul (hscore_cont y)).add ih
    simpa only [conditionalRisk_def] using hsum_cont Finset.univ
  have hpen_cont : Continuous
      (fun p : EuclideanSpace ℝ (Fin K) ↦ beta * apmsPenaltyRisk tau nu kappa η p) :=
    continuous_const.mul (contDiff_apmsPenaltyRisk hK (n := 0) tau nu kappa η).continuous
  exact (isCompact_probSimplex K).exists_isMinOn (nonempty_probSimplex K)
    (hcond_cont.add hpen_cont.continuousOn)

/-- **Square-root conditional target displacement bound**: for `K ≥ 2`, `τ > 0`, `ν > 0`,
`β ≥ 0`, `m > 0`, any `C²` generator `F` with `m ‖v‖² ≤ ⟪v, H_F(z) v⟫` on an open convex set
`U ⊇ probSimplex K`, `η ∈ probSimplex K`, and any conditional minimizer `p_β^⋆ ∈ probSimplex K`,
`‖p_β^⋆ - η‖ ≤ √(2 β C_r / m)`. -/
theorem norm_sub_le_sqrt_of_isMinOn_apmsRisk {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ}
    (htau : 0 < tau) (hnu : 0 < nu) (kappa : ℝ) {beta m : ℝ} (hbeta : 0 ≤ beta) (hm : 0 < m)
    {U : Set (EuclideanSpace ℝ (Fin K))} {F : EuclideanSpace ℝ (Fin K) → ℝ}
    (hU : IsOpen U) (hU_conv : Convex ℝ U) (hsub : probSimplex K ⊆ U)
    (hF : ContDiffOn ℝ 2 F U)
    (hlow : ∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin K),
      m * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient F) z v⟫_ℝ)
    {η p_star : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K)
    (hp : p_star ∈ probSimplex K)
    (hmin : IsMinOn (fun p ↦ conditionalRisk F η p + beta * apmsPenaltyRisk tau nu kappa η p)
      (probSimplex K) p_star) :
    ‖p_star - η‖ ≤ Real.sqrt (2 * beta * apmsPenaltyBound K tau nu kappa / m) := by
  have hp_diff : DifferentiableAt ℝ F p_star :=
    (hF.differentiableOn (by decide) p_star (hsub hp)).differentiableAt (hU.mem_nhds (hsub hp))
  have hη_diff : DifferentiableAt ℝ F η :=
    (hF.differentiableOn (by decide) η (hsub hη)).differentiableAt (hU.mem_nhds (hsub hη))
  have hopt : conditionalRisk F η p_star + beta * apmsPenaltyRisk tau nu kappa η p_star ≤
      conditionalRisk F η η + beta * apmsPenaltyRisk tau nu kappa η η :=
    hmin hη
  have hreg_le : bregmanDivergence F η p_star ≤
      beta * (apmsPenaltyRisk tau nu kappa η η - apmsPenaltyRisk tau nu kappa η p_star) := by
    rw [← conditionalRisk_sub_self_eq_bregmanDivergence hη hp_diff hη_diff]
    linarith
  have hpen_nn : 0 ≤ apmsPenaltyRisk tau nu kappa η p_star := by
    rw [apmsPenaltyRisk_def]
    exact Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hη.1 y) (apmsPenalty_nonneg tau hnu.le kappa p_star y)
  have hpen_upp : apmsPenaltyRisk tau nu kappa η η ≤ apmsPenaltyBound K tau nu kappa :=
    (apmsPenaltyRisk_bounds hK htau hnu kappa hη hη).2
  have hbreg_le : bregmanDivergence F η p_star ≤ beta * apmsPenaltyBound K tau nu kappa :=
    hreg_le.trans (mul_le_mul_of_nonneg_left (by linarith) hbeta)
  have hquad : m / 2 * ‖η - p_star‖ ^ 2 ≤ bregmanDivergence F η p_star :=
    PaperLib.Optimization.half_mul_norm_sq_le_bregmanDivergence_of_le_hessian hU hU_conv hF hlow
      (hsub hη) (hsub hp)
  have hnorm_sq : ‖p_star - η‖ ^ 2 ≤ 2 * beta * apmsPenaltyBound K tau nu kappa / m := by
    rw [norm_sub_rev, le_div_iff₀ hm]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma inner_gradient_sub_le_zero_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {g : E}
    {x : E} (hx : x ∈ s) (hmin : IsMinOn f s x) (hf : HasGradientAt f g x)
    {y : E} (hy : y ∈ s) :
    ⟪g, x - y⟫_ℝ ≤ 0 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • (y - x))
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
    have hadd := hsm.const_add x
    simpa only [one_smul] using hadd
  have h0_eq : x + (0 : ℝ) • (y - x) = x := by simp
  have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (x + (0 : ℝ) • (y - x)) := by
    simpa only [h0_eq] using hf.hasFDerivAt
  have hφ : HasDerivAt φ ⟪g, y - x⟫_ℝ (0 : ℝ) := by
    have h := hf'.comp_hasDerivAt (0 : ℝ) hline
    rw [InnerProductSpace.toDual_apply_apply] at h
    exact h
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (0 + t) - φ 0)) (𝓝[>] 0) (𝓝 ⟪g, y - x⟫_ℝ) := by
    simpa only [smul_eq_mul] using hφ.tendsto_slope_zero_right
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) ≤ t⁻¹ * (φ (0 + t) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : x + t • (y - x) ∈ s := by
      have heq : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact hs hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hle : φ 0 ≤ φ (0 + t) := by
      dsimp only [φ]
      rw [zero_smul, add_zero, zero_add]
      exact hmin hmem
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hle)
  have hge : 0 ≤ ⟪g, y - x⟫_ℝ := ge_of_tendsto htend hnonneg
  have hneg : y - x = -(x - y) := by abel
  rw [hneg, inner_neg_right] at hge
  linarith

/-- **Linear conditional target displacement bound**: for `K ≥ 2`, `τ > 0`, `ν > 0`, `β ≥ 0`,
`m > 0`, any `C²` generator `F` with `m ‖v‖² ≤ ⟪v, H_F(z) v⟫` on an open convex set
`U ⊇ probSimplex K`, `η ∈ probSimplex K`, and any conditional minimizer `p_β^⋆ ∈ probSimplex K`,
`‖p_β^⋆ - η‖ ≤ √2 β / m`. -/
theorem norm_sub_le_linear_of_isMinOn_apmsRisk {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ}
    (htau : 0 < tau) (hnu : 0 < nu) (kappa : ℝ) {beta m : ℝ} (hbeta : 0 ≤ beta) (hm : 0 < m)
    {U : Set (EuclideanSpace ℝ (Fin K))} {F : EuclideanSpace ℝ (Fin K) → ℝ}
    (hU : IsOpen U) (hsub : probSimplex K ⊆ U) (hF : ContDiffOn ℝ 2 F U)
    (hlow : ∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin K),
      m * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient F) z v⟫_ℝ)
    {η p_star : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K)
    (hp : p_star ∈ probSimplex K)
    (hmin : IsMinOn (fun p ↦ conditionalRisk F η p + beta * apmsPenaltyRisk tau nu kappa η p)
      (probSimplex K) p_star) :
    ‖p_star - η‖ ≤ Real.sqrt 2 * beta / m := by
  have hpU : p_star ∈ U := hsub hp
  have hη_diff : DifferentiableAt ℝ F η :=
    (hF.differentiableOn (by decide) η (hsub hη)).differentiableAt (hU.mem_nhds (hsub hη))
  have hp_c2 : ContDiffAt ℝ 2 F p_star := (hF p_star hpU).contDiffAt (hU.mem_nhds hpU)
  have hbreg_grad : HasGradientAt (fun q ↦ bregmanDivergence F η q)
      (fderiv ℝ (gradient F) p_star (p_star - η)) p_star :=
    hasGradientAt_bregmanDivergence_right hp_c2 η
  have hcond_eq : (fun q ↦ conditionalRisk F η q) =ᶠ[𝓝 p_star]
      fun q ↦ conditionalRisk F η η + bregmanDivergence F η q := by
    filter_upwards [hU.mem_nhds hpU] with q hq
    have hq_diff : DifferentiableAt ℝ F q :=
      (hF.differentiableOn (by decide) q hq).differentiableAt (hU.mem_nhds hq)
    linarith [conditionalRisk_sub_self_eq_bregmanDivergence hη hq_diff hη_diff]
  have hcond_grad : HasGradientAt (fun q ↦ conditionalRisk F η q)
      (fderiv ℝ (gradient F) p_star (p_star - η)) p_star := by
    have hadd := (hasFDerivAt_const (conditionalRisk F η η) p_star).add hbreg_grad.hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hadd.congr_of_eventuallyEq hcond_eq).congr_fderiv ?_
    ext v
    simp
  set g_pen := ∑ y : Fin K, η y • gradient (fun q ↦ apmsPenalty tau nu kappa q y) p_star
  have hpen_grad := hasGradientAt_apmsPenaltyRisk hK htau.ne' hnu.ne' kappa η p_star
  have htotal_grad : HasGradientAt
      (fun p ↦ conditionalRisk F η p + beta * apmsPenaltyRisk tau nu kappa η p)
      (fderiv ℝ (gradient F) p_star (p_star - η) + beta • g_pen) p_star := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hadd := hcond_grad.hasFDerivAt.add (hpen_grad.hasFDerivAt.const_mul beta)
    refine hadd.congr_fderiv ?_
    ext v
    simp [g_pen]
  have hvi := inner_gradient_sub_le_zero_of_isMinOn (convex_probSimplex K) hp hmin htotal_grad hη
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hvi
  have hlow_at : m * ‖p_star - η‖ ^ 2 ≤
      ⟪fderiv ℝ (gradient F) p_star (p_star - η), p_star - η⟫_ℝ := by
    rw [real_inner_comm]
    exact hlow p_star hpU (p_star - η)
  have hcs : |⟪g_pen, p_star - η⟫_ℝ| ≤ ‖g_pen‖ * ‖p_star - η‖ :=
    abs_real_inner_le_norm g_pen (p_star - η)
  have hg_pen : ‖g_pen‖ ≤ Real.sqrt 2 := by
    dsimp only [g_pen]
    rw [← hpen_grad.gradient]
    exact norm_gradient_apmsPenaltyRisk_le hK htau.ne' hnu.ne' kappa hη p_star
  have hrhs : -beta * ⟪g_pen, p_star - η⟫_ℝ ≤ Real.sqrt 2 * beta * ‖p_star - η‖ := by
    have h1 : -⟪g_pen, p_star - η⟫_ℝ ≤ Real.sqrt 2 * ‖p_star - η‖ := by
      have habs : -⟪g_pen, p_star - η⟫_ℝ ≤ |⟪g_pen, p_star - η⟫_ℝ| := neg_le_abs _
      exact habs.trans (hcs.trans (mul_le_mul_of_nonneg_right hg_pen (norm_nonneg _)))
    calc
      -beta * ⟪g_pen, p_star - η⟫_ℝ = beta * (-⟪g_pen, p_star - η⟫_ℝ) := by ring
      _ ≤ beta * (Real.sqrt 2 * ‖p_star - η‖) := mul_le_mul_of_nonneg_left h1 hbeta
      _ = Real.sqrt 2 * beta * ‖p_star - η‖ := by ring
  have hquad : m * ‖p_star - η‖ ^ 2 ≤ Real.sqrt 2 * beta * ‖p_star - η‖ := by
    linarith
  by_cases hnorm : ‖p_star - η‖ = 0
  · rw [hnorm]
    positivity
  · have hnorm_pos : 0 < ‖p_star - η‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
    have hmul : m * ‖p_star - η‖ ≤ Real.sqrt 2 * beta := by
      nlinarith
    rw [le_div_iff₀ hm, mul_comm]
    exact hmul

/-- **Asymptotic convergence of conditional APMS minimizers as `β → 0⁺`**: for any family
`p_star : ℝ → EuclideanSpace ℝ (Fin K)` of conditional minimizers over `probSimplex K`,
`p_star β → η` as `β → 0⁺`. -/
theorem tendsto_apms_minimizer_nhds {K : ℕ} (hK : 2 ≤ K) {tau nu : ℝ}
    (htau : 0 < tau) (hnu : 0 < nu) (kappa : ℝ) {m : ℝ} (hm : 0 < m)
    {U : Set (EuclideanSpace ℝ (Fin K))} {F : EuclideanSpace ℝ (Fin K) → ℝ}
    (hU : IsOpen U) (hsub : probSimplex K ⊆ U) (hF : ContDiffOn ℝ 2 F U)
    (hlow : ∀ z ∈ U, ∀ v : EuclideanSpace ℝ (Fin K),
      m * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient F) z v⟫_ℝ)
    {η : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K)
    {p_star : ℝ → EuclideanSpace ℝ (Fin K)}
    (hp_mem : ∀ ⦃beta : ℝ⦄, 0 < beta → p_star beta ∈ probSimplex K)
    (hp_min : ∀ ⦃beta : ℝ⦄, 0 < beta →
      IsMinOn (fun p ↦ conditionalRisk F η p + beta * apmsPenaltyRisk tau nu kappa η p)
        (probSimplex K) (p_star beta)) :
    Tendsto p_star (𝓝[>] 0) (𝓝 η) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun beta : ℝ ↦ Real.sqrt 2 * beta / m) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun beta : ℝ ↦ Real.sqrt 2 * beta / m) :=
      (continuous_const.mul continuous_id).div_const m
    have h0 : Tendsto (fun beta : ℝ ↦ Real.sqrt 2 * beta / m) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.sqrt 2 * 0 / m)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, zero_div] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun beta ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with beta hbeta
  exact norm_sub_le_linear_of_isMinOn_apmsRisk hK htau hnu kappa (le_of_lt hbeta) hm
    hU hsub hF hlow hη (hp_mem hbeta) (hp_min hbeta)

/-- **APMS conditional minimizer existence and target displacement for the HPG core**:
specializes `exists_minOn_apmsRisk`, `norm_sub_le_sqrt_of_isMinOn_apmsRisk`, and
`norm_sub_le_linear_of_isMinOn_apmsRisk` to `hpgGenerator s lam a rho b w` with `m = s * λ`
and schedule coefficient `β_t = apmsAnnealCoeff beta0 Ts q t`. -/
theorem apms_hpg_displacement_bounds {K R : ℕ} (hK : 2 ≤ K) {s lam : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) {a rho b : Fin R → ℝ}
    (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin K)) {tau nu : ℝ} (htau : 0 < tau) (hnu : 0 < nu)
    (kappa : ℝ) {beta0 : ℝ} (hbeta0 : 0 ≤ beta0) (Ts q : ℝ) (t : ℕ)
    {η : EuclideanSpace ℝ (Fin K)} (hη : η ∈ probSimplex K) :
    ∃ p_star ∈ probSimplex K,
      IsMinOn
          (fun p ↦ conditionalRisk (hpgGenerator s lam a rho b w) η p +
            apmsAnnealCoeff beta0 Ts q t * apmsPenaltyRisk tau nu kappa η p)
          (probSimplex K) p_star ∧
        ‖p_star - η‖ ≤
          Real.sqrt (2 * apmsAnnealCoeff beta0 Ts q t *
            apmsPenaltyBound K tau nu kappa / hpgMinCurv s lam) ∧
        ‖p_star - η‖ ≤
          Real.sqrt 2 * apmsAnnealCoeff beta0 Ts q t / hpgMinCurv s lam := by
  have hF : ContDiffOn ℝ 2 (hpgGenerator s lam a rho b w) Set.univ :=
    (contDiff_hpgGenerator s lam a rho b w).contDiffOn
  have hrho_ne : ∀ r : Fin R, rho r ≠ 0 := fun r ↦ (hrho r).ne'
  have hm : 0 < hpgMinCurv s lam := mul_pos hs hlam
  have hbeta_nn : 0 ≤ apmsAnnealCoeff beta0 Ts q t := apmsAnnealCoeff_nonneg hbeta0 Ts q t
  have hlow : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin K))),
      ∀ v : EuclideanSpace ℝ (Fin K),
        hpgMinCurv s lam * ‖v‖ ^ 2 ≤
          ⟪v, fderiv ℝ (gradient (hpgGenerator s lam a rho b w)) z v⟫_ℝ := by
    intro z _ v
    rw [fderiv_gradient_hpgGenerator s lam a rho b hrho_ne w z]
    exact (hpgHessian_inner_bounds hs ha w z v).1
  obtain ⟨p_star, hp_mem, hp_min⟩ := exists_minOn_apmsRisk hK isOpen_univ (Set.subset_univ _)
    hF tau nu kappa (apmsAnnealCoeff beta0 Ts q t) η
  refine ⟨p_star, hp_mem, hp_min, ?_, ?_⟩
  · exact norm_sub_le_sqrt_of_isMinOn_apmsRisk hK htau hnu kappa hbeta_nn hm isOpen_univ
      convex_univ (Set.subset_univ _) hF hlow hη hp_mem hp_min
  · exact norm_sub_le_linear_of_isMinOn_apmsRisk hK htau hnu kappa hbeta_nn hm isOpen_univ
      (Set.subset_univ _) hF hlow hη hp_mem hp_min

/-! ### Binary counterexample showing positive-`β` APMS is not generally proper -/

private noncomputable def binarySimplexPath (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, 1 - x]

private lemma binarySimplexPath_apply_zero (x : ℝ) :
    binarySimplexPath x 0 = x :=
  rfl

private lemma binarySimplexPath_apply_one (x : ℝ) :
    binarySimplexPath x 1 = 1 - x :=
  rfl

private lemma binarySimplexPath_mem_probSimplex {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binarySimplexPath x ∈ probSimplex 2 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact hx0
    · change 0 ≤ 1 - x
      linarith
  · simp [Fin.sum_univ_two, binarySimplexPath_apply_zero, binarySimplexPath_apply_one]

private lemma binarySimplexPath_margin_zero (x : ℝ) :
    smoothedProbMargin 1 (binarySimplexPath x) 0 = 2 * x - 1 := by
  have herase : Finset.univ.erase (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
  rw [smoothedProbMargin_def, herase, Finset.sum_singleton, binarySimplexPath_apply_zero,
    binarySimplexPath_apply_one, div_one, Real.log_exp]
  ring

private lemma binarySimplexPath_margin_one (x : ℝ) :
    smoothedProbMargin 1 (binarySimplexPath x) 1 = 1 - 2 * x := by
  have herase : Finset.univ.erase (1 : Fin 2) = ({0} : Finset (Fin 2)) := by decide
  rw [smoothedProbMargin_def, herase, Finset.sum_singleton, binarySimplexPath_apply_one,
    binarySimplexPath_apply_zero, div_one, Real.log_exp]
  ring

private lemma binarySimplexPath_penaltyRisk (x : ℝ) :
    apmsPenaltyRisk 1 1 0 (binarySimplexPath (4 / 5)) (binarySimplexPath x) =
      (4 / 5 : ℝ) * softplus (1 - 2 * x) + (1 / 5 : ℝ) * softplus (2 * x - 1) := by
  rw [apmsPenaltyRisk_def, Fin.sum_univ_two, binarySimplexPath_apply_zero,
    binarySimplexPath_apply_one, apmsPenalty_def, apmsPenalty_def,
    binarySimplexPath_margin_zero, binarySimplexPath_margin_one]
  norm_num

private lemma binarySimplexPath_penaltyRisk_deriv :
    let c : ℝ :=
      (-(8 / 5 : ℝ)) * (Real.exp (-3 / 5) / (1 + Real.exp (-3 / 5))) +
        (2 / 5 : ℝ) * (Real.exp (3 / 5) / (1 + Real.exp (3 / 5)))
    HasDerivAt
        (fun x : ℝ ↦ apmsPenaltyRisk 1 1 0 (binarySimplexPath (4 / 5)) (binarySimplexPath x))
        c (4 / 5 : ℝ) ∧
      c < 0 := by
  intro c
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) (4 / 5 : ℝ) := by
    have h := (hasDerivAt_const (4 / 5 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (4 / 5 : ℝ)).const_mul (2 : ℝ))
    have h' : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (0 - 2 * 1) (4 / 5 : ℝ) :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
    exact h'.congr_deriv (by norm_num)
  have hs1 : HasDerivAt (fun x : ℝ ↦ softplus (1 - 2 * x))
      ((Real.exp (1 - 2 * (4 / 5)) / (1 + Real.exp (1 - 2 * (4 / 5)))) * (-2)) (4 / 5 : ℝ) :=
    (hasDerivAt_softplus (1 - 2 * (4 / 5))).comp_of_eq (4 / 5 : ℝ) h1 rfl
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 (4 / 5 : ℝ) := by
    have h := ((hasDerivAt_id (4 / 5 : ℝ)).const_mul (2 : ℝ)).sub
      (hasDerivAt_const (4 / 5 : ℝ) (1 : ℝ))
    have h' : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) (2 * 1 - 0) (4 / 5 : ℝ) :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
    exact h'.congr_deriv (by norm_num)
  have hs2 : HasDerivAt (fun x : ℝ ↦ softplus (2 * x - 1))
      ((Real.exp (2 * (4 / 5) - 1) / (1 + Real.exp (2 * (4 / 5) - 1))) * 2) (4 / 5 : ℝ) :=
    (hasDerivAt_softplus (2 * (4 / 5) - 1)).comp_of_eq (4 / 5 : ℝ) h2 rfl
  have hcomb := (hs1.const_mul (4 / 5 : ℝ)).add (hs2.const_mul (1 / 5 : ℝ))
  have hderiv : HasDerivAt
      (fun x : ℝ ↦ apmsPenaltyRisk 1 1 0 (binarySimplexPath (4 / 5)) (binarySimplexPath x))
      c (4 / 5 : ℝ) := by
    have hfun : (fun x : ℝ ↦ apmsPenaltyRisk 1 1 0 (binarySimplexPath (4 / 5))
        (binarySimplexPath x)) =
        fun x : ℝ ↦ (4 / 5 : ℝ) * softplus (1 - 2 * x) + (1 / 5 : ℝ) * softplus (2 * x - 1) :=
      funext binarySimplexPath_penaltyRisk
    rw [hfun]
    convert hcomb using 1
    dsimp only [c]
    norm_num
    ring
  refine ⟨hderiv, ?_⟩
  have hexp_neg : Real.exp (-3 / 5) = (Real.exp (3 / 5))⁻¹ := by
    rw [show (-3 / 5 : ℝ) = -(3 / 5) by ring, Real.exp_neg]
  have hpos : 0 < Real.exp (3 / 5) := Real.exp_pos _
  have hratio : Real.exp (-3 / 5) / (1 + Real.exp (-3 / 5)) = 1 / (1 + Real.exp (3 / 5)) := by
    rw [hexp_neg]
    field_simp [hpos.ne']
    ring
  have hlt3 : Real.exp (3 / 5) < 3 := by
    have hlt_exp1 : Real.exp (3 / 5) < Real.exp 1 := Real.exp_strictMono (by norm_num)
    exact (hlt_exp1.trans Real.exp_one_lt_d9).trans (by norm_num)
  have hc_eq : c = (2 * (Real.exp (3 / 5) - 4)) / (5 * (1 + Real.exp (3 / 5))) := by
    dsimp only [c]
    rw [hratio]
    field_simp [(one_add_exp_pos (3 / 5)).ne']
    ring
  rw [hc_eq]
  exact div_neg_of_neg_of_pos (by linarith) (mul_pos (by norm_num) (one_add_exp_pos (3 / 5)))

/-- **General binary non-propriety counterexample**: for any differentiable proper score `ℓ₀` on
`probSimplex 2` and any positive penalty weight `β > 0`, adding `β * apmsPenalty 1 1 0` yields a
non-proper score on `probSimplex 2`. -/
theorem not_isProperScore_of_add_apmsPenalty
    {ell0 : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    (hell0_proper : IsProperScore 2 ell0)
    (hell0_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∑ y : Fin 2, WithLp.toLp 2 (![4 / 5, 1 / 5] : Fin 2 → ℝ) y * ell0 p y)
      (WithLp.toLp 2 ![4 / 5, 1 / 5]))
    {beta : ℝ} (hbeta : 0 < beta) :
    ¬ IsProperScore 2 (fun p y ↦ ell0 p y + beta * apmsPenalty 1 1 0 p y) := by
  intro hproper
  set η₀ : EuclideanSpace ℝ (Fin 2) := binarySimplexPath (4 / 5)
  have hη₀_eq : η₀ = WithLp.toLp 2 ![4 / 5, 1 / 5] := by
    ext i
    fin_cases i
    · norm_num [η₀, binarySimplexPath]
    · norm_num [η₀, binarySimplexPath]
  have hη₀ : η₀ ∈ probSimplex 2 := binarySimplexPath_mem_probSimplex (by norm_num) (by norm_num)
  have hpath_diff : DifferentiableAt ℝ binarySimplexPath (4 / 5 : ℝ) := by
    have h0 : HasDerivAt (fun x : ℝ ↦ x) 1 (4 / 5 : ℝ) := hasDerivAt_id _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (4 / 5 : ℝ) := by
      have h := (hasDerivAt_const (4 / 5 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (4 / 5 : ℝ))
      have h' : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) (4 / 5 : ℝ) :=
        h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
      exact h'.congr_deriv (by norm_num)
    have hpi : HasFDerivAt (fun x : ℝ ↦ ![x, 1 - x])
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (if i = 0 then 1 else -1))
        (4 / 5 : ℝ) := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact h0.hasFDerivAt
      · exact h1.hasFDerivAt
    have heq : HasFDerivAt binarySimplexPath
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.pi fun i : Fin 2 ↦
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (if i = 0 then 1 else -1)))
        (4 / 5 : ℝ) :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
        |>.hasFDerivAt).comp (4 / 5 : ℝ) hpi
    exact heq.differentiableAt
  have hell0_diff' : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ ∑ y : Fin 2, η₀ y * ell0 p y)
      (binarySimplexPath (4 / 5)) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ ∑ y : Fin 2, η₀ y * ell0 p y) =
        fun p : EuclideanSpace ℝ (Fin 2) ↦
          ∑ y : Fin 2, WithLp.toLp 2 (![4 / 5, 1 / 5] : Fin 2 → ℝ) y * ell0 p y := by
      ext p
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hη₀_eq]
    rw [heq]
    change DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∑ y : Fin 2, WithLp.toLp 2 (![4 / 5, 1 / 5] : Fin 2 → ℝ) y * ell0 p y) η₀
    rw [hη₀_eq]
    exact hell0_diff
  have h0_comp : DifferentiableAt ℝ
      (fun x : ℝ ↦ ∑ y : Fin 2, η₀ y * ell0 (binarySimplexPath x) y) (4 / 5 : ℝ) :=
    hell0_diff'.comp (4 / 5 : ℝ) hpath_diff
  have h0_min : IsLocalMin
      (fun x : ℝ ↦ ∑ y : Fin 2, η₀ y * ell0 (binarySimplexPath x) y) (4 / 5 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)] with x hx
    exact hell0_proper hη₀ (binarySimplexPath_mem_probSimplex hx.1.le hx.2.le)
  have h0_deriv : HasDerivAt
      (fun x : ℝ ↦ ∑ y : Fin 2, η₀ y * ell0 (binarySimplexPath x) y) 0 (4 / 5 : ℝ) := by
    have hzero := h0_min.hasDerivAt_eq_zero h0_comp.hasDerivAt
    exact hzero ▸ h0_comp.hasDerivAt
  obtain ⟨hpen_deriv, hc_neg⟩ := binarySimplexPath_penaltyRisk_deriv
  have htot_eq : (fun x : ℝ ↦ ∑ y : Fin 2,
        η₀ y * (ell0 (binarySimplexPath x) y + beta * apmsPenalty 1 1 0 (binarySimplexPath x) y)) =
      fun x : ℝ ↦ (∑ y : Fin 2, η₀ y * ell0 (binarySimplexPath x) y) +
        beta * apmsPenaltyRisk 1 1 0 η₀ (binarySimplexPath x) := by
    ext x
    have hterm : ∀ y : Fin 2,
        η₀ y * (ell0 (binarySimplexPath x) y + beta * apmsPenalty 1 1 0 (binarySimplexPath x) y) =
        η₀ y * ell0 (binarySimplexPath x) y +
          beta * (η₀ y * apmsPenalty 1 1 0 (binarySimplexPath x) y) :=
      fun y ↦ by ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib, ← Finset.mul_sum,
      apmsPenaltyRisk_def]
  have htot_min : IsLocalMin
      (fun x : ℝ ↦ ∑ y : Fin 2,
        η₀ y * (ell0 (binarySimplexPath x) y + beta * apmsPenalty 1 1 0 (binarySimplexPath x) y))
      (4 / 5 : ℝ) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)] with x hx
    exact hproper hη₀ (binarySimplexPath_mem_probSimplex hx.1.le hx.2.le)
  have htot_deriv : HasDerivAt
      (fun x : ℝ ↦ ∑ y : Fin 2,
        η₀ y * (ell0 (binarySimplexPath x) y + beta * apmsPenalty 1 1 0 (binarySimplexPath x) y))
      (beta * ((-(8 / 5 : ℝ)) * (Real.exp (-3 / 5) / (1 + Real.exp (-3 / 5))) +
        (2 / 5 : ℝ) * (Real.exp (3 / 5) / (1 + Real.exp (3 / 5))))) (4 / 5 : ℝ) := by
    rw [htot_eq]
    convert h0_deriv.add (hpen_deriv.const_mul beta) using 1
    ring
  have hzero_eq : beta * ((-(8 / 5 : ℝ)) * (Real.exp (-3 / 5) / (1 + Real.exp (-3 / 5))) +
      (2 / 5 : ℝ) * (Real.exp (3 / 5) / (1 + Real.exp (3 / 5)))) = 0 :=
    htot_min.hasDerivAt_eq_zero htot_deriv
  have hneg_prod : beta * ((-(8 / 5 : ℝ)) * (Real.exp (-3 / 5) / (1 + Real.exp (-3 / 5))) +
      (2 / 5 : ℝ) * (Real.exp (3 / 5) / (1 + Real.exp (3 / 5)))) < 0 :=
    mul_neg_of_pos_of_neg hbeta hc_neg
  linarith

/-- **Non-propriety of positive-`β` APMS**: for any valid HPG core (`s > 0`, `λ > 0`, `a_r ≥ 0`,
`ρ_r > 0`) and any annealing schedule with `β_0 > 0`, `T_s > 0`, and `t < T_s`, the step-`t` binary
APMS loss `apmsLoss s lam a rho b w 1 1 0 beta0 Ts q t` is not proper on `probSimplex 2`. -/
theorem not_isProperScore_apmsLoss {R : ℕ} {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam)
    {a rho b : Fin R → ℝ} (ha : ∀ r : Fin R, 0 ≤ a r) (hrho : ∀ r : Fin R, 0 < rho r)
    (w : Fin R → EuclideanSpace ℝ (Fin 2)) {beta0 Ts : ℝ} (hbeta0 : 0 < beta0)
    (hTs : 0 < Ts) (q : ℝ) {t : ℕ} (ht : (t : ℝ) < Ts) :
    ¬ IsProperScore 2 (apmsLoss s lam a rho b w 1 1 0 beta0 Ts q t) := by
  have hcore_proper : IsProperScore 2 (hpgLoss s lam a rho b w) :=
    (isStrictlyProperScore_hpgLoss hs hlam ha hrho w).isProperScore
  have hcore_diff : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∑ y : Fin 2, WithLp.toLp 2 (![4 / 5, 1 / 5] : Fin 2 → ℝ) y * hpgLoss s lam a rho b w p y)
      (WithLp.toLp 2 ![4 / 5, 1 / 5]) := by
    have hscore_diff : ∀ y : Fin 2,
        DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ hpgLoss s lam a rho b w p y)
          (WithLp.toLp 2 ![4 / 5, 1 / 5]) := by
      intro y
      have hF : ContDiffAt ℝ 2 (hpgGenerator s lam a rho b w)
          (WithLp.toLp 2 ![4 / 5, 1 / 5]) :=
        (contDiff_hpgGenerator s lam a rho b w).contDiffAt
      exact (hasGradientAt_bregmanScore hF y).differentiableAt
    exact DifferentiableAt.fun_sum fun y _ ↦ (hscore_diff y).const_mul _
  have hbeta_pos : 0 < apmsAnnealCoeff beta0 Ts q t := apmsAnnealCoeff_pos hbeta0 hTs q ht
  change ¬ IsProperScore 2
    (fun p y ↦ hpgLoss s lam a rho b w p y + apmsAnnealCoeff beta0 Ts q t * apmsPenalty 1 1 0 p y)
  exact not_isProperScore_of_add_apmsPenalty hcore_proper hcore_diff hbeta_pos

/-! ### Concrete `K = 3, R = 2` non-degenerate APMS witness -/

/-- Verification of exact margin extrema, penalty range bounds, conditional minimizer existence,
target displacement bounds, terminal strict propriety, and binary non-propriety on a concrete
`K = 3, R = 2` APMS instance built from the non-parallel HPG core (`hpgWitnessW`, `hpgWitnessB`)
with `τ = 1`, `ν = 1`, `κ = 1 / 2`, `β₀ = 1 / 4`, `T_s = 10`, and `q = 2`:
1. Exact margin extrema `m_min = -log(exp 1 + 1)` and `m_max = 1 - log 2` on `probSimplex 3`;
2. Two-sided penalty range
   `apmsPenaltyMin 3 1 1 (1 / 2) ≤ r(p, y) ≤ apmsPenaltyBound 3 1 1 (1 / 2)`;
3. Existence of a conditional minimizer `p_star ∈ probSimplex 3` at step `t = 0` obeying both
   `‖p_star - η‖ ≤ √(2 * (1 / 4) * C_r)` and `‖p_star - η‖ ≤ √2 * (1 / 4)`;
4. Strict propriety at terminal step `t = 10 ≥ T_s`;
5. Explicit binary non-propriety at step `t = 0` (`β_0 = 1 / 4 > 0`). -/
theorem apmsWitness_properties {η : EuclideanSpace ℝ (Fin 3)} (hη : η ∈ probSimplex 3) :
    (∀ ⦃p : EuclideanSpace ℝ (Fin 3)⦄, p ∈ probSimplex 3 → ∀ y : Fin 3,
      -Real.log (Real.exp 1 + 1) ≤ smoothedProbMargin 1 p y ∧
        smoothedProbMargin 1 p y ≤ 1 - Real.log 2) ∧
    (∀ ⦃p : EuclideanSpace ℝ (Fin 3)⦄, p ∈ probSimplex 3 → ∀ y : Fin 3,
      apmsPenaltyMin 3 1 1 (1 / 2) ≤ apmsPenalty 1 1 (1 / 2) p y ∧
        apmsPenalty 1 1 (1 / 2) p y ≤ apmsPenaltyBound 3 1 1 (1 / 2)) ∧
    (∃ p_star ∈ probSimplex 3,
      IsMinOn
          (fun p ↦
            conditionalRisk (hpgGenerator 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW)
              η p +
            apmsAnnealCoeff (1 / 4) 10 2 0 * apmsPenaltyRisk 1 1 (1 / 2) η p)
          (probSimplex 3) p_star ∧
        ‖p_star - η‖ ≤
          Real.sqrt (2 * (1 / 4) * apmsPenaltyBound 3 1 1 (1 / 2)) ∧
        ‖p_star - η‖ ≤ Real.sqrt 2 * (1 / 4)) ∧
    IsStrictlyProperScore 3
      (apmsLoss 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB hpgWitnessW 1 1 (1 / 2) (1 / 4) 10 2 10) ∧
    ¬ IsProperScore 2
      (apmsLoss 1 1 (fun _ ↦ 1) (fun _ ↦ 1) hpgWitnessB
        (fun r : Fin 2 ↦ if r = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
          else EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        1 1 0 (1 / 4) 10 2 0) := by
  have hm_min_eq : apmsMarginMin 3 1 = -Real.log (Real.exp 1 + 1) := by
    rw [apmsMarginMin_def]
    ring_nf
  have hm_max_eq : apmsMarginMax 3 1 = 1 - Real.log 2 := by
    rw [apmsMarginMax_def]
    norm_num
  obtain ⟨p_star, hp_mem, hp_min, hsqrt, hlin⟩ :=
    apms_hpg_displacement_bounds (K := 3) (R := 2) (by decide) zero_lt_one zero_lt_one
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) hpgWitnessW (b := hpgWitnessB)
      zero_lt_one zero_lt_one (1 / 2) (beta0 := (1 / 4 : ℝ)) (by norm_num) 10 2 0 hη
  have hcurv_eq : hpgMinCurv 1 1 = 1 := by rw [hpgMinCurv_def, one_mul]
  have hcoeff_eq : apmsAnnealCoeff (1 / 4) 10 2 0 = 1 / 4 :=
    apmsAnnealCoeff_zero (1 / 4) 10 2
  rw [hcurv_eq, hcoeff_eq] at hsqrt hlin
  have hsqrt' : ‖p_star - η‖ ≤ Real.sqrt (2 * (1 / 4) * apmsPenaltyBound 3 1 1 (1 / 2)) := by
    simpa only [div_one] using hsqrt
  have hlin' : ‖p_star - η‖ ≤ Real.sqrt 2 * (1 / 4) := by
    simpa only [div_one] using hlin
  refine ⟨?_, ?_, ⟨p_star, hp_mem, hp_min, hsqrt', hlin'⟩, ?_, ?_⟩
  · intro p hp y
    rw [← hm_min_eq, ← hm_max_eq]
    exact ⟨apmsMarginMin_le_smoothedProbMargin (by decide) zero_lt_one hp y,
      smoothedProbMargin_le_apmsMarginMax (by decide) zero_lt_one hp y⟩
  · intro p hp y
    exact apmsPenalty_bounds (by decide) zero_lt_one zero_lt_one (1 / 2) hp y
  · exact isStrictlyProperScore_apmsLoss_of_le (R := 2) zero_lt_one zero_lt_one
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) hpgWitnessW (b := hpgWitnessB)
      1 1 (1 / 2) (1 / 4) (Ts := 10) (q := 2) (t := 10) (by norm_num) (by norm_num) (by norm_num)
  · exact not_isProperScore_apmsLoss (R := 2) zero_lt_one zero_lt_one
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_lt_one) _ (b := hpgWitnessB)
      (beta0 := (1 / 4 : ℝ)) (Ts := 10) (by norm_num) (by norm_num) 2 (t := 0) (by norm_num)

end Papers.arxiv_2606_29471

