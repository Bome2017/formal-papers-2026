module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongju Park, Zhenyao Ye, Shuo Chen, "A Fast
   Screening Approach for High-dimensional Outcomes and High-dimensional Predictors",
   arXiv:2606.03018 (v1), https://arxiv.org/abs/2606.03018. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03018.BipartiteDensity
public import Papers.arxiv_2606_03018.ErdosRenyiConcentration
public import Papers.arxiv_2606_03018.GreedyAlgorithm
public import Papers.arxiv_2606_03018.GreedyLambdaBounds
public import Papers.arxiv_2606_03018.NoiseConcentration

import Mathlib.Tactic

/-!
# Phase 1 Sure Screening Guarantee for GIDS

Formalizes Section 5.2 and Section 6.10 of Park, Ye, and Chen (`arXiv:2606.03018v1`) in standard
Lean axioms: the finite-sample error bound $\delta(p, p_0, q, q_0, n)$, its pointwise and uniform
exponential-linear upper bounds, counterexamples to the unadjusted uniform two-term bound, strict
joint concentration on the good screening event, deterministic signal-set preservation along greedy
exclusion trajectories, and Theorem 5.1 including terminal Phase 1 sizes.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Papers.arxiv_2606_03018
noncomputable section

/-! ### Section 5.2 & Section 6.10: Error Bound and Phase 1 Sure Screening -/

/-- Total finite-sample failure probability bound $\delta(p, p_0, q, q_0, n) = \delta_0 + \delta_1$
for GIDS screening and subgraph recovery. -/
def gidsErrorBound (p p₀ q q₀ n : ℕ) (ρ₀ ε η s₁ s₂ : ℝ) : ℝ :=
  2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) +
  Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
    ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) + (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) +
  Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
    ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) + (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ))

theorem gidsErrorBound_def (p p₀ q q₀ n : ℕ) (ρ₀ ε η s₁ s₂ : ℝ) :
    gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ =
      2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) +
      Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) +
      Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) := by
  unfold gidsErrorBound; rfl

/-- Pointwise asymptotic exponential-linear upper bound on `gidsErrorBound` (`main.tex:882`,
`1635`): for fixed $(p, q, p_0, q_0)$, there exist $c_1, c_2 > 0$ (depending on $(p, q, p_0, q_0)$
and the noise parameters, while independent of $n$) such that
$\delta(p, p_0, q, q_0, n) \le \exp(-c_1 p_0 n + c_2 p) + \exp(-c_1 q_0 n + c_2 q)$ for all $n$.
See `gidsErrorBound_uniform_counterexample` and `gidsErrorBound_cross_dim_counterexample` for why
uniform constants require bounded $(p_0, q_0)$ and logarithmic cross-dimension growth, and
`gidsErrorBound_le_exp_linear_uniform` for the sharp uniform bound. -/
theorem gidsErrorBound_le_exp_linear {p p₀ q q₀ : ℕ} {ρ₀ ε η s₁ s₂ : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀)
    (hρ₀ : 0 < ρ₀) (hη : 2 < η) (hε : 0 < ε) (hs₁ : 0 < s₁) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ,
      gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ ≤
        Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) +
          Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr hp₀
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have hη_pos : 0 < η := by linarith
  have hs_pos : 0 < s₁ ^ 2 + s₂ ^ 2 := by nlinarith
  let r₀ : ℝ := ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2 * (p₀ : ℝ))
  let r₁ : ℝ := (η - 2) * ρ₀ / (2 * η) * (ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)))
  have hr₀ : 0 < r₀ := by positivity
  have hr₁ : 0 < r₁ := mul_pos (div_pos (mul_pos (by linarith) hρ₀) (by positivity)) (by positivity)
  let c₁ : ℝ := min r₀ r₁
  have hc₁ : 0 < c₁ := lt_min hr₀ hr₁
  let M : ℝ := 2 * (p : ℝ) * (q : ℝ) + (5 : ℝ) ^ p * (q : ℝ) ^ 2
  have hM_ge : 1 < M := by
    have h1 : (1 : ℝ) < 2 * (p : ℝ) * (q : ℝ) := by nlinarith
    have h2 : 0 ≤ (5 : ℝ) ^ p * (q : ℝ) ^ 2 := by positivity
    linarith
  let c₂ : ℝ := max (Real.log M / (p : ℝ) + 1) (((q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) /
    (q : ℝ) + 1)
  have hc₂ : 0 < c₂ := by
    have h1 : 0 < Real.log M / (p : ℝ) + 1 := add_pos_of_nonneg_of_pos
      (div_nonneg (Real.log_nonneg hM_ge.le) hp_pos.le) zero_lt_one
    exact h1.trans_le (le_max_left _ _)
  refine ⟨c₁, c₂, hc₁, hc₂, fun n ↦ ?_⟩
  have h_e1 : -(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) ≤ -c₁ * (p₀ : ℝ) * (n : ℝ) := by
    have hr₀_eq : r₀ * (p₀ : ℝ) * (n : ℝ) = (n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) := by
      dsimp [r₀]; field_simp [hp₀_pos.ne']
    have hmul : c₁ * (p₀ : ℝ) * (n : ℝ) ≤ r₀ * (p₀ : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hp₀_pos.le)
        (Nat.cast_nonneg n)
    rw [show -(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) =
      -((n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) by ring]
    linarith
  have h_e2 : -(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) ≤ -c₁ * (p₀ : ℝ) * (n : ℝ) := by
    have hr₁_eq : r₁ * (p₀ : ℝ) * (n : ℝ) = (p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) := by dsimp [r₁]; ring
    have hmul : c₁ * (p₀ : ℝ) * (n : ℝ) ≤ r₁ * (p₀ : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hp₀_pos.le)
        (Nat.cast_nonneg n)
    rw [show -(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) * ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) =
      -((p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) * ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)))) by ring]
    linarith
  have h_e3 : -(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) ≤ -c₁ * (q₀ : ℝ) * (n : ℝ) := by
    have hr₁_eq : r₁ * (q₀ : ℝ) * (n : ℝ) = (q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) := by dsimp [r₁]; ring
    have hmul : c₁ * (q₀ : ℝ) * (n : ℝ) ≤ r₁ * (q₀ : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hq₀_pos.le)
        (Nat.cast_nonneg n)
    rw [show -(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) * ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) =
      -((q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) * ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2)))) by ring]
    linarith
  have ht1 : 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) ≤
      2 * (p : ℝ) * (q : ℝ) * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_e1) (by positivity)
  have ht2 : Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) ≤
      ((5 : ℝ) ^ p * (q : ℝ) ^ 2) * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ)) := by
    rw [add_assoc, Real.exp_add, Real.exp_add,
      show (p : ℝ) * Real.log 5 = Real.log ((5 : ℝ) ^ p) by rw [Real.log_pow],
      show 2 * Real.log (q : ℝ) = Real.log ((q : ℝ) ^ 2) by rw [Real.log_pow, Nat.cast_ofNat],
      Real.exp_log (by positivity), Real.exp_log (sq_pos_of_pos hq_pos), mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_e2) (by positivity)
  have ht12 : 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) +
      Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) ≤
      Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) := by
    have hM_le : M ≤ Real.exp (c₂ * (p : ℝ)) := by
      have hlogM : Real.log M ≤ c₂ * (p : ℝ) :=
        (div_le_iff₀ hp_pos).mp (le_trans (by linarith) (le_max_left _ _))
      calc M = Real.exp (Real.log M) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (c₂ * (p : ℝ)) := Real.exp_le_exp.mpr hlogM
    calc _ ≤ (2 * (p : ℝ) * (q : ℝ) + (5 : ℝ) ^ p * (q : ℝ) ^ 2) *
          Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ)) := by linarith
      _ = M * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ)) := rfl
      _ ≤ Real.exp (c₂ * (p : ℝ)) * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le
      _ = Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) := by rw [← Real.exp_add, add_comm]
  have ht3 : Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) ≤
      Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hq_le : (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ) ≤ c₂ * (q : ℝ) :=
      (div_le_iff₀ hq_pos).mp (le_trans (by linarith) (le_max_right _ _))
    linarith
  rw [gidsErrorBound_def]; linarith

/-- Counterexample to the unadjusted uniform-in-$(p, q, p_0, q_0, n)$ two-term asymptotic bound
of `main.tex:882, 899, 1633-1636, 1685-1689`: because the first term of `gidsErrorBound` has
$n$-decay rate $r = \rho_0^2 / (2 \eta^2 s_1^2)$ independent of $p_0$, for any fixed constants
$C, c_1 > 0$ choosing $p_0 = q_0 \ge 2$ with $r < c_1 p_0$, $p = q = 2 p_0$, and $n$ sufficiently
large violates $C (\exp(-c_1 p_0 n + c_2 p) + \exp(-c_1 q_0 n + c_2 q))$ (for all
$\varepsilon, s_2, c_2 \in \mathbb{R}$, in particular $0 < \varepsilon$, $0 \le s_2$, $0 < c_2$).
-/
theorem gidsErrorBound_uniform_counterexample
    {ρ₀ ε η s₁ s₂ C c₁ c₂ : ℝ}
    (hρ₀ : 0 < ρ₀) (hη : 2 < η) (hs₁ : 0 < s₁)
    (hC : 0 < C) (hc₁ : 0 < c₁) :
    ∃ p q p₀ q₀ n : ℕ, 2 ≤ p₀ ∧ p₀ < p ∧ p = q ∧ p₀ = q₀ ∧ 3 < n ∧
      C * (Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) +
        Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ))) <
      gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ := by
  have hη_pos : 0 < η := by linarith
  let r : ℝ := ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)
  have hr_pos : 0 < r := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (r / c₁)
  let p₀ : ℕ := max 2 k
  have hp₀2 : 2 ≤ p₀ := le_max_left 2 k
  have hp₀_r : r < c₁ * (p₀ : ℝ) := by
    have hk_le : (k : ℝ) ≤ (p₀ : ℝ) := Nat.cast_le.mpr (le_max_right 2 k)
    exact mul_comm (p₀ : ℝ) c₁ ▸ (div_lt_iff₀ hc₁).mp (hk.trans_le hk_le)
  let p : ℕ := 2 * p₀
  have hp₀_lt : p₀ < p := by omega
  have hdiff_pos : 0 < c₁ * (p₀ : ℝ) - r := sub_pos.mpr hp₀_r
  obtain ⟨m, hm⟩ := exists_nat_gt ((c₂ * (p : ℝ) + Real.log C) / (c₁ * (p₀ : ℝ) - r))
  let n : ℕ := max 4 m
  have hn3 : 3 < n := by omega
  have hn_gt : (c₂ * (p : ℝ) + Real.log C) / (c₁ * (p₀ : ℝ) - r) < (n : ℝ) :=
    hm.trans_le (Nat.cast_le.mpr (le_max_right 4 m))
  have hexp_lt : Real.log C + (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) < -r * (n : ℝ) := by
    have hmul := (div_lt_iff₀ hdiff_pos).mp hn_gt
    linarith
  have hC_exp : C * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) +
    c₂ * (p : ℝ)) < Real.exp (-r * (n : ℝ)) := by
    calc C * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ))
        = Real.exp (Real.log C) * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) := by
          rw [Real.exp_log hC]
      _ = Real.exp (Real.log C + (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ))) := by
          rw [← Real.exp_add]
      _ < Real.exp (-r * (n : ℝ)) := Real.exp_lt_exp.mpr hexp_lt
  have hpq_ge : (1 : ℝ) ≤ (p : ℝ) * (p : ℝ) := by
    have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
    nlinarith
  have ht1_le : 2 * Real.exp (-r * (n : ℝ)) ≤
      2 * (p : ℝ) * (p : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) := by
    have hr_eq : -(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) = -r * (n : ℝ) := by dsimp [r]; ring
    rw [hr_eq]
    nlinarith [Real.exp_pos (-r * (n : ℝ))]
  refine ⟨p, p, p₀, p₀, n, hp₀2, hp₀_lt, rfl, rfl, hn3, ?_⟩
  rw [gidsErrorBound_def]
  have ht2_pos : 0 < Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) + (p : ℝ) * Real.log 5 +
      2 * Real.log (p : ℝ)) := Real.exp_pos _
  have ht3_pos : 0 < Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) + (p : ℝ) * Real.log 5 +
      2 * Real.log (p : ℝ)) := Real.exp_pos _
  linarith

/-- Counterexample to the unadjusted uniform two-term asymptotic bound of `main.tex:882, 899,
1633-1636, 1685-1689` via the cross-dimension $+2 \log q$ term: keeping $p = 4, p_0 = 2$ fixed
and setting $q = 2 q_0$ with $n > 3$ chosen so $c_1 n \ge 2 c_2$, the two-term expression
$C(\exp(-2 c_1 n + 4 c_2) + \exp(-c_1 q_0 n + c_2 q))$ stays bounded by a constant in $q_0$ while
the second term of `gidsErrorBound` grows as $\Omega(q_0^2)$ when $q_0 \to \infty$. Holds for all
$\rho_0, \varepsilon, \eta, s_1, s_2, c_2 \in \mathbb{R}$ (in particular on the GIDS domain
$0 < \rho_0$, $0 < \varepsilon$, $2 < \eta$, $0 < s_1$, $0 \le s_2$, $0 < c_2$) whenever
$0 < C$ and $0 < c_1$. -/
theorem gidsErrorBound_cross_dim_counterexample
    {ρ₀ ε η s₁ s₂ C c₁ c₂ : ℝ}
    (hC : 0 < C) (hc₁ : 0 < c₁) :
    ∃ q q₀ n : ℕ, 4 ≤ q ∧ 2 ≤ q₀ ∧ q₀ < q ∧ 3 < n ∧
      C * (Real.exp (-c₁ * (2 : ℝ) * (n : ℝ) + c₂ * (4 : ℝ)) +
        Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ))) <
      gidsErrorBound 4 2 q q₀ n ρ₀ ε η s₁ s₂ := by
  obtain ⟨m_n, hm_n⟩ := exists_nat_gt ((2 * c₂) / c₁)
  let n : ℕ := max 4 m_n
  have hn3 : 3 < n := by omega
  have hn_cond : 2 * c₂ ≤ c₁ * (n : ℝ) := by
    have hm_le : (m_n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right 4 m_n)
    exact (mul_comm (n : ℝ) c₁ ▸ ((div_lt_iff₀ hc₁).mp (hm_n.trans_le hm_le))).le
  let A : ℝ := -(2 : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) + (4 : ℝ) * Real.log 5
  let B : ℝ := C * (Real.exp (-c₁ * (2 : ℝ) * (n : ℝ) + c₂ * (4 : ℝ)) + 1)
  have hA_pos : 0 < Real.exp A := Real.exp_pos A
  obtain ⟨m_q, hm_q⟩ := exists_nat_gt (B / Real.exp A)
  let q₀ : ℕ := max 2 m_q
  let q : ℕ := 2 * q₀
  have hq₀2 : 2 ≤ q₀ := le_max_left 2 m_q
  have hq4 : 4 ≤ q := by omega
  have hq₀_lt : q₀ < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_le_sq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    nlinarith
  have h_rhs_le :
      C * (Real.exp (-c₁ * (2 : ℝ) * (n : ℝ) + c₂ * (4 : ℝ)) +
        Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ))) ≤ B := by
    have hexp_le : Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hq_cast : (q : ℝ) = 2 * (q₀ : ℝ) := by exact_mod_cast rfl
      rw [hq_cast]
      have : -c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (2 * (q₀ : ℝ)) =
          (q₀ : ℝ) * (2 * c₂ - c₁ * (n : ℝ)) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q₀) (sub_nonpos.mpr hn_cond)
    dsimp [B]
    gcongr
  have h_term2_gt : B <
      Real.exp (-(2 : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (4 : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) := by
    have hm_le : (m_q : ℝ) ≤ (q₀ : ℝ) := Nat.cast_le.mpr (le_max_right 2 m_q)
    have hq_gt_div : B / Real.exp A < (q : ℝ) := by
      have : (q₀ : ℝ) < (q : ℝ) := by exact_mod_cast hq₀_lt
      exact (hm_q.trans_le hm_le).trans this
    have hB_lt : B < Real.exp A * (q : ℝ) ^ 2 := by
      have hB1 : B < Real.exp A * (q : ℝ) := by
        have := (div_lt_iff₀ hA_pos).mp hq_gt_div
        linarith
      exact hB1.trans_le (mul_le_mul_of_nonneg_left hq_le_sq hA_pos.le)
    have h_eq : Real.exp (-(2 : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (4 : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) = Real.exp A * (q : ℝ) ^ 2 := by
      rw [show -(2 : ℝ) * (η - 2) * ρ₀ / (2 * η) *
          ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
          (4 : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ) = A + 2 * Real.log (q : ℝ) by rfl,
        Real.exp_add, show 2 * Real.log (q : ℝ) = Real.log ((q : ℝ) ^ 2) by
          rw [Real.log_pow, Nat.cast_ofNat],
        Real.exp_log (sq_pos_of_pos hq_pos)]
    exact hB_lt.trans_eq h_eq.symm
  refine ⟨q, q₀, n, hq4, hq₀2, hq₀_lt, hn3, ?_⟩
  rw [gidsErrorBound_def]
  have ht1_pos : 0 < 2 * ((4 : ℕ) : ℝ) * (q : ℝ) *
      Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) := by positivity
  have ht3_pos : 0 < Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
      (q : ℝ) * Real.log 5 + 2 * Real.log ((4 : ℕ) : ℝ)) := Real.exp_pos _
  norm_num only [Nat.cast_ofNat] at ht1_pos h_term2_gt ⊢
  linarith

/-- Uniform exponential-linear upper bound on `gidsErrorBound` with constants $c_1, c_2 > 0$
independent of $(p, q, p_0, q_0, n)$ whenever $p_0, q_0 \le M$ and cross-dimension logarithmic
growth $\log q \le K p$ and $\log p \le K q$ holds. Holds for all $s_2 \in \mathbb{R}$ (in
particular $0 \le s_2$, as $s_2$ enters only through $s_2^2$). -/
theorem gidsErrorBound_le_exp_linear_uniform
    {ρ₀ ε η s₁ s₂ : ℝ} {M : ℕ} {K : ℝ}
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hη : 2 < η) (hs₁ : 0 < s₁)
    (hM : 1 ≤ M) (hK : 0 ≤ K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (p q p₀ q₀ n : ℕ), 2 ≤ p → 2 ≤ q → 1 ≤ p₀ → p₀ ≤ M → 1 ≤ q₀ → q₀ ≤ M →
        Real.log (q : ℝ) ≤ K * (p : ℝ) → Real.log (p : ℝ) ≤ K * (q : ℝ) →
        gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ ≤
          Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) +
            Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ)) := by
  have hη_pos : 0 < η := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hs_pos : 0 < s₁ ^ 2 + s₂ ^ 2 := by nlinarith
  let r₀ : ℝ := ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2 * (M : ℝ))
  let r₁ : ℝ := (η - 2) * ρ₀ * ε ^ 2 / (4 * η * (s₁ ^ 2 + s₂ ^ 2))
  have hr₀ : 0 < r₀ := by positivity
  have hr₁ : 0 < r₁ := div_pos (mul_pos (mul_pos (by linarith) hρ₀) (sq_pos_of_pos hε))
    (by positivity)
  let c₁ : ℝ := min r₀ r₁
  have hc₁ : 0 < c₁ := lt_min hr₀ hr₁
  let L₁ : ℝ := Real.log 2 + 1 + K
  let L₂ : ℝ := Real.log 5 + 2 * K
  let c₂ : ℝ := Real.log 2 + max L₁ L₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hc₂ : 0 < c₂ := by
    have : 0 < L₁ := by dsimp [L₁]; linarith
    dsimp [c₂]; linarith [le_max_left L₁ L₂]
  refine ⟨c₁, c₂, hc₁, hc₂, fun p q p₀ q₀ n hp hq hp₀ hp₀M hq₀ hq₀M hlogq hlogp ↦ ?_⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hp₀_nn : (0 : ℝ) ≤ (p₀ : ℝ) := Nat.cast_nonneg p₀
  have hq₀_nn : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg q₀
  have hp₀_le_M : (p₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hp₀M
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h_e1 : -(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) ≤ -c₁ * (p₀ : ℝ) * (n : ℝ) := by
    have h_rate : c₁ * (p₀ : ℝ) ≤ ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) := by
      have h1 : c₁ * (p₀ : ℝ) ≤ r₀ * (M : ℝ) :=
        mul_le_mul (min_le_left _ _) hp₀_le_M hp₀_nn hr₀.le
      have h2 : r₀ * (M : ℝ) = ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) := by
        dsimp [r₀]; field_simp [hM_pos.ne']
      linarith
    have hmul : c₁ * (p₀ : ℝ) * (n : ℝ) ≤ ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h_rate hn_nn
    have heq : -(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) =
        -(ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) * (n : ℝ)) := by ring
    linarith
  have h_e2 : -(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) ≤ -c₁ * (p₀ : ℝ) * (n : ℝ) := by
    have h_eq : (p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) = r₁ * (p₀ : ℝ) * (n : ℝ) := by
      dsimp [r₁]; field_simp [hη_pos.ne', hs_pos.ne']; ring
    have hmul : c₁ * (p₀ : ℝ) * (n : ℝ) ≤ r₁ * (p₀ : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hp₀_nn) hn_nn
    have heq : -(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) = -(r₁ * (p₀ : ℝ) * (n : ℝ)) := by
      rw [← h_eq]; ring
    linarith
  have h_e3 : -(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
      ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) ≤ -c₁ * (q₀ : ℝ) * (n : ℝ) := by
    have h_eq : (q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) = r₁ * (q₀ : ℝ) * (n : ℝ) := by
      dsimp [r₁]; field_simp [hη_pos.ne', hs_pos.ne']; ring
    have hmul : c₁ * (q₀ : ℝ) * (n : ℝ) ≤ r₁ * (q₀ : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hq₀_nn) hn_nn
    have heq : -(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) = -(r₁ * (q₀ : ℝ) * (n : ℝ)) := by
      rw [← h_eq]; ring
    linarith
  have h_t1_pref : 2 * (p : ℝ) * (q : ℝ) ≤ Real.exp (max L₁ L₂ * (p : ℝ)) := by
    have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hp_pos]
    have hlog2_le : Real.log 2 ≤ Real.log 2 * (p : ℝ) := by nlinarith
    have hlog_bd : Real.log (2 * (p : ℝ) * (q : ℝ)) ≤ max L₁ L₂ * (p : ℝ) := by
      rw [Real.log_mul (by positivity) hq_pos.ne', Real.log_mul (by norm_num) hp_pos.ne']
      have hL1 : Real.log 2 + Real.log (p : ℝ) + Real.log (q : ℝ) ≤ L₁ * (p : ℝ) := by
        dsimp [L₁]; linarith
      exact hL1.trans (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) hp_pos.le)
    exact (Real.exp_log (by positivity : 0 < 2 * (p : ℝ) * (q : ℝ))).symm.trans_le
      (Real.exp_le_exp.mpr hlog_bd)
  have ht1 : 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) ≤
      Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + max L₁ L₂ * (p : ℝ)) := by
    calc 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2))
        ≤ Real.exp (max L₁ L₂ * (p : ℝ)) * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ)) :=
          mul_le_mul h_t1_pref (Real.exp_le_exp.mpr h_e1) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + max L₁ L₂ * (p : ℝ)) := by
          rw [← Real.exp_add, add_comm]
  have ht2 : Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) ≤
      Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + max L₁ L₂ * (p : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hL2 : (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ) ≤ L₂ * (p : ℝ) := by
      dsimp [L₂]; linarith
    have hmax : L₂ * (p : ℝ) ≤ max L₁ L₂ * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) hp_pos.le
    linarith
  have ht12 : 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) +
      Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) ≤
      Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) := by
    have h2_le : (2 : ℝ) ≤ Real.exp (Real.log 2 * (p : ℝ)) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ Real.exp (Real.log 2 * (p : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    calc _ ≤ 2 * Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + max L₁ L₂ * (p : ℝ)) := by linarith
      _ ≤ Real.exp (Real.log 2 * (p : ℝ)) *
            Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + max L₁ L₂ * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
      _ = Real.exp (-c₁ * (p₀ : ℝ) * (n : ℝ) + c₂ * (p : ℝ)) := by
          rw [← Real.exp_add]; congr 1; dsimp [c₂]; ring
  have ht3 : Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) ≤
      Real.exp (-c₁ * (q₀ : ℝ) * (n : ℝ) + c₂ * (q : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hL2 : (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ) ≤ L₂ * (q : ℝ) := by
      dsimp [L₂]; linarith
    have hc2_ge : L₂ ≤ c₂ := by
      dsimp [c₂]; linarith [le_max_right L₁ L₂]
    have hc2_mul : L₂ * (q : ℝ) ≤ c₂ * (q : ℝ) :=
      mul_le_mul_of_nonneg_right hc2_ge hq_pos.le
    linarith
  rw [gidsErrorBound_def]; linarith

/-- Joint concentration probability lower bound on the intersection of the uniform correlation
accuracy event and the active noise-difference concentration events. -/
theorem gids_joint_good_event_prob_ge
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_target q_target T n : ℕ} {ρ₀ ε η s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp : 0 < p) (hq : 0 < q) (hρ₀ : 0 < ρ₀) (hη : 2 ≤ η) (hε : 0 < ε)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    {C : Set Ω}
    (h_sub : ∀ ω,
      (∀ i j, |R i j ω - ρ i j| < ρ₀ / η) →
      (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
        |∑ i ∈ (traj ω).U t \ I_X,
          (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤
          (p₀ : ℝ) * ((η - 2) / η * ρ₀)) →
      (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
        |∑ j ∈ (traj ω).V t \ I_Y,
          (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤
          (q₀ : ℝ) * ((η - 2) / η * ρ₀)) →
      ω ∈ C) :
    1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ ≤ P.real C := by
  have hη_pos : 0 < η := by linarith
  let A : Set Ω := {ω | ∀ i : Fin p, ∀ j : Fin q, |R i j ω - ρ i j| < ρ₀ / η}
  have hA_meas : MeasurableSet A := measurableSet_uniform_corr_ball R ρ (ρ₀ / η) hR_meas
  have hA_prob :
      1 - 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) ≤
        P.real A := by
    have h2 := lemma_two_uniform_correlation_concentration P R ρ (div_pos hρ₀ hη_pos) hR_meas hSub
    have hexp : -(n : ℝ) * (ρ₀ / η) ^ 2 / (2 * s₁ ^ 2) =
        -(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) := by ring
    rwa [hexp] at h2
  let B_X : ℝ := (p₀ : ℝ) * ((η - 2) / η * ρ₀)
  let B_Y : ℝ := (q₀ : ℝ) * ((η - 2) / η * ρ₀)
  let G : Set Ω := {ω |
    (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
      |∑ i ∈ (traj ω).U t \ I_X,
        (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤ B_X) ∧
    (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
      |∑ j ∈ (traj ω).V t \ I_Y,
        (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤ B_Y)}
  have hG_meas : MeasurableSet G :=
    measurableSet_noise_diff_good_event R ε I_X I_Y traj hR_meas hU_meas hV_meas B_X B_Y
  have hG_prob := lemma_four_noise_difference_concentration (η := η) (ρ₀ := ρ₀) (p₀ := p₀)
    (q₀ := q₀) P R ρ I_X I_Y traj ℱ_row ℱ_col hp hq hρ₀ hη hε hR_meas hU_meas hV_meas hSub hMGF
  have hAc : P.real Aᶜ ≤
      2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) := by
    rw [measureReal_compl hA_meas, probReal_univ]; linarith
  have hGc : P.real Gᶜ ≤
      Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) + (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) +
      Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) := by
    rw [measureReal_compl hG_meas, probReal_univ]; linarith
  have hAGc : P.real (A ∩ G)ᶜ ≤ gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ := by
    rw [Set.compl_inter, gidsErrorBound_def, add_assoc]
    exact (measureReal_union_le Aᶜ Gᶜ).trans (add_le_add hAc hGc)
  have hAG : 1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ ≤ P.real (A ∩ G) := by
    rw [measureReal_compl (hA_meas.inter hG_meas), probReal_univ] at hAGc
    linarith
  refine hAG.trans (measureReal_mono (fun ω ⟨hωA, hωG⟩ ↦ h_sub ω hωA hωG.1 hωG.2)
    (measure_ne_top P _))

/-- Strict joint concentration probability lower bound on the intersection of the uniform
correlation accuracy event and the active noise-difference concentration events when $I_X$ is
nonempty. -/
theorem gids_joint_good_event_prob_gt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_target q_target T n : ℕ} {ρ₀ ε η s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_target q_target T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp : 0 < p) (hq : 0 < q) (hρ₀ : 0 < ρ₀) (hη : 2 ≤ η) (hε : 0 < ε)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (hIX : I_X.Nonempty)
    {C : Set Ω}
    (h_sub : ∀ ω,
      (∀ i j, |R i j ω - ρ i j| < ρ₀ / η) →
      (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
        |∑ i ∈ (traj ω).U t \ I_X,
          (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤
          (p₀ : ℝ) * ((η - 2) / η * ρ₀)) →
      (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
        |∑ j ∈ (traj ω).V t \ I_Y,
          (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤
          (q₀ : ℝ) * ((η - 2) / η * ρ₀)) →
      ω ∈ C) :
    1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ < P.real C := by
  have hη_pos : 0 < η := by linarith
  let A : Set Ω := {ω | ∀ i : Fin p, ∀ j : Fin q, |R i j ω - ρ i j| < ρ₀ / η}
  have hA_meas : MeasurableSet A := measurableSet_uniform_corr_ball R ρ (ρ₀ / η) hR_meas
  have hA_prob :
      1 - 2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) ≤
        P.real A := by
    have h2 := lemma_two_uniform_correlation_concentration P R ρ (div_pos hρ₀ hη_pos) hR_meas hSub
    have hexp : -(n : ℝ) * (ρ₀ / η) ^ 2 / (2 * s₁ ^ 2) =
        -(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2) := by ring
    rwa [hexp] at h2
  let B_X : ℝ := (p₀ : ℝ) * ((η - 2) / η * ρ₀)
  let B_Y : ℝ := (q₀ : ℝ) * ((η - 2) / η * ρ₀)
  let G : Set Ω := {ω |
    (∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
      |∑ i ∈ (traj ω).U t \ I_X,
        (truncCorr ε (R i j₁ ω) - truncCorr ε (R i j₂ ω))| ≤ B_X) ∧
    (∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
      |∑ j ∈ (traj ω).V t \ I_Y,
        (truncCorr ε (R i₁ j ω) - truncCorr ε (R i₂ j ω))| ≤ B_Y)}
  have hG_meas : MeasurableSet G :=
    measurableSet_noise_diff_good_event R ε I_X I_Y traj hR_meas hU_meas hV_meas B_X B_Y
  have hG_prob := lemma_four_noise_difference_concentration_lt (η := η) (ρ₀ := ρ₀) (p₀ := p₀)
    (q₀ := q₀) P R ρ I_X I_Y traj ℱ_row ℱ_col hp hq hρ₀ hη hε hR_meas hU_meas hV_meas hSub
    hMGF hIX
  have hAc : P.real Aᶜ ≤
      2 * (p : ℝ) * (q : ℝ) * Real.exp (-(n : ℝ) * ρ₀ ^ 2 / (2 * η ^ 2 * s₁ ^ 2)) := by
    rw [measureReal_compl hA_meas, probReal_univ]; linarith
  have hGc : P.real Gᶜ <
      Real.exp (-(p₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) + (p : ℝ) * Real.log 5 + 2 * Real.log (q : ℝ)) +
      Real.exp (-(q₀ : ℝ) * (η - 2) * ρ₀ / (2 * η) *
        ((n : ℝ) * ε ^ 2 / (2 * (s₁ ^ 2 + s₂ ^ 2))) +
        (q : ℝ) * Real.log 5 + 2 * Real.log (p : ℝ)) := by
    rw [measureReal_compl hG_meas, probReal_univ]; linarith
  have hAGc : P.real (A ∩ G)ᶜ < gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ := by
    rw [Set.compl_inter, gidsErrorBound_def, add_assoc]
    exact (measureReal_union_le Aᶜ Gᶜ).trans_lt (add_lt_add_of_le_of_lt hAc hGc)
  have hAG : 1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ < P.real (A ∩ G) := by
    rw [measureReal_compl (hA_meas.inter hG_meas), probReal_univ] at hAGc
    linarith
  exact hAG.trans_le (measureReal_mono (fun ω ⟨hωA, hωG⟩ ↦ h_sub ω hωA hωG.1 hωG.2)
    (measure_ne_top P _))

/-- Deterministic preservation of latent signal row and column sets along a greedy exclusion
trajectory when signal-versus-noise row and column gaps dominate active noise differences. -/
theorem greedy_trajectory_preserves_signal_sets_bound {p q p_target q_target T : ℕ}
    (W : Fin p → Fin q → ℝ) (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : GreedyExclusionTrajectory W Finset.univ Finset.univ p_target q_target T)
    (hp_target : I_X.card ≤ p_target) (hq_target : I_Y.card ≤ q_target)
    {B_X B_Y : ℝ}
    (h_row_sig : ∀ i₁ ∈ I_X, ∀ i₂ ∉ I_X, B_Y < ∑ j ∈ I_Y, (W i₁ j - W i₂ j))
    (h_col_sig : ∀ j₁ ∈ I_Y, ∀ j₂ ∉ I_Y, B_X < ∑ i ∈ I_X, (W i j₁ - W i j₂))
    (h_col_noise : ∀ t : Fin (T + 1), ∀ j₁ j₂ : Fin q,
      |∑ i ∈ traj.U t \ I_X, (W i j₁ - W i j₂)| ≤ B_X)
    (h_row_noise : ∀ t : Fin (T + 1), ∀ i₁ i₂ : Fin p,
      |∑ j ∈ traj.V t \ I_Y, (W i₁ j - W i₂ j)| ≤ B_Y)
    (t : Fin (T + 1)) : I_X ⊆ traj.U t ∧ I_Y ⊆ traj.V t := by
  induction t using Fin.induction with
  | zero => rw [traj.init_U, traj.init_V]; exact ⟨Finset.subset_univ _, Finset.subset_univ _⟩
  | succ k ih =>
    obtain ⟨hIX_k, hIY_k⟩ := ih
    rcases (isGreedyExclusionStep_iff W p_target q_target (traj.U k.castSucc) (traj.V k.castSucc)
        (traj.U k.succ) (traj.V k.succ)).mp (traj.step k) with
      ⟨_, u_t, hu_min, _, hU_next, hV_next⟩ | ⟨_, v_t, hv_min, _, hU_next, hV_next⟩
    · rw [hU_next, hV_next]
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hIX_k]; omega)
      rw [Finset.mem_sdiff] at hi₂
      have hu_not : u_t ∉ I_X := fun hu_in ↦ by
        have hlt := activeRowSum_noise_lt_signal W I_Y (traj.V k.castSucc) hIY_k
          (h_row_sig u_t hu_in i₂ hi₂.2) (h_row_noise k.castSucc u_t i₂)
        linarith [hu_min.le i₂ hi₂.1]
      exact ⟨fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ hu_not (h ▸ hi), hIX_k hi⟩, hIY_k⟩
    · rw [hU_next, hV_next]
      obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hIY_k]; omega)
      rw [Finset.mem_sdiff] at hj₂
      have hv_not : v_t ∉ I_Y := fun hv_in ↦ by
        have hlt := activeColSum_noise_lt_signal W I_X (traj.U k.castSucc) hIX_k
          (h_col_sig v_t hv_in j₂ hj₂.2) (h_col_noise k.castSucc v_t j₂)
        linarith [hv_min.le j₂ hj₂.1]
      exact ⟨hIX_k, fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv_not (h ▸ hj), hIY_k hj⟩⟩

/-- Phase 1 sure screening theorem for GIDS (`\label{thm:1}`, `main.tex:871-884`, `1610-1637`):
when $p_0 \le p_{\mathrm{phase1}} \le p$ and $q_0 \le q_{\mathrm{phase1}} \le q$, the Phase 1
greedy trajectory retains $I_X \times I_Y$ with probability strictly greater than
$1 - \delta(p, p_0, q, q_0, n)$. -/
theorem theorem_one_phase_one_sure_screening
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_phase1 q_phase1 T n : ℕ} {ρ₀ η ε s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_phase1 q_phase1 T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 0 < p₀) (hp_phase1 : p₀ ≤ p_phase1) (hp_hi : p_phase1 ≤ p)
    (hq₀ : I_Y.card = q₀) (hq₀_pos : 0 < q₀) (hq_phase1 : q₀ ≤ q_phase1) (hq_hi : q_phase1 ≤ q)
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hε_pos : 0 < ε) (hε_hi : ε ≤ (η - 1) / η * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) :
    1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ <
      P.real {ω | I_X ×ˢ I_Y ⊆ (traj ω).U (Fin.last T) ×ˢ (traj ω).V (Fin.last T)} := by
  have hp : 0 < p := hp₀_pos.trans_le (hp_phase1.trans hp_hi)
  have hq : 0 < q := hq₀_pos.trans_le (hq_phase1.trans hq_hi)
  have hη_pos : 0 < η := by linarith
  refine gids_joint_good_event_prob_gt P R ρ I_X I_Y traj ℱ_row ℱ_col hp hq hρ₀ (by linarith)
    hε_pos hR_meas hU_meas hV_meas hSub hMGF (Finset.card_pos.mp (hp₀ ▸ hp₀_pos))
    fun ω hωA hω_col hω_row ↦ ?_
  have h_pres := greedy_trajectory_preserves_signal_sets_bound
    (fun i j ↦ truncCorr ε (R i j ω)) I_X I_Y (traj ω) (hp₀ ▸ hp_phase1) (hq₀ ▸ hq_phase1)
    (fun i₁ hi₁ i₂ hi₂ ↦ signal_row_sum_sub_gt hq₀ hq₀_pos hη_pos hε_hi h_sig h_noise hωA hi₁ hi₂)
    (fun j₁ hj₁ j₂ hj₂ ↦ signal_col_sum_sub_gt hp₀ hp₀_pos hη_pos hε_hi h_sig h_noise hωA hj₁ hj₂)
    hω_col hω_row (Fin.last T)
  exact Finset.product_subset_product h_pres.1 h_pres.2

/-- Terminal Phase 1 sure screening theorem (`\label{thm:1}`, `main.tex:871-884`, `1610-1637`):
when $T = (p - p_{\mathrm{phase1}}) + (q - q_{\mathrm{phase1}})$, the terminal Phase 1 greedy
sets have exact cardinalities $(p_{\mathrm{phase1}}, q_{\mathrm{phase1}})$ and retain
$I_X \times I_Y$ with probability strictly greater than $1 - \delta(p, p_0, q, q_0, n)$. -/
theorem theorem_one_phase_one_sure_screening_terminal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {p q p₀ q₀ p_phase1 q_phase1 T n : ℕ} {ρ₀ η ε s₁ s₂ : ℝ}
    (R : Fin p → Fin q → Ω → ℝ) (ρ : Fin p → Fin q → ℝ)
    (I_X : Finset (Fin p)) (I_Y : Finset (Fin q))
    (traj : ∀ ω, GreedyExclusionTrajectory (fun i j ↦ truncCorr ε (R i j ω))
      Finset.univ Finset.univ p_phase1 q_phase1 T)
    (ℱ_row ℱ_col : Filtration ℕ mΩ)
    (hp₀ : I_X.card = p₀) (hp₀_pos : 0 < p₀) (hp_phase1 : p₀ ≤ p_phase1) (hp_hi : p_phase1 ≤ p)
    (hq₀ : I_Y.card = q₀) (hq₀_pos : 0 < q₀) (hq_phase1 : q₀ ≤ q_phase1) (hq_hi : q_phase1 ≤ q)
    (hT : T = (p - p_phase1) + (q - q_phase1))
    (hρ₀ : 0 < ρ₀) (hη : 3 < η) (hε_pos : 0 < ε) (hε_hi : ε ≤ (η - 1) / η * ρ₀)
    (hR_meas : ∀ i j, Measurable (R i j))
    (hU_meas : ∀ t S, MeasurableSet {ω | (traj ω).U t = S})
    (hV_meas : ∀ t T', MeasurableSet {ω | (traj ω).V t = T'})
    (hSub : HasSubgaussianCorrelationConcentration P R ρ n s₁)
    (hMGF : HasGreedyNoiseCondMGF P R n ε s₁ s₂ I_X I_Y traj ℱ_row ℱ_col)
    (h_sig : ∀ i ∈ I_X, ∀ j ∈ I_Y, ρ₀ ≤ |ρ i j|)
    (h_noise : ∀ i j, (i ∉ I_X ∨ j ∉ I_Y) → ρ i j = 0) :
    1 - gidsErrorBound p p₀ q q₀ n ρ₀ ε η s₁ s₂ <
      P.real {ω | I_X ×ˢ I_Y ⊆ (traj ω).U (Fin.last T) ×ˢ (traj ω).V (Fin.last T) ∧
        ((traj ω).U (Fin.last T)).card = p_phase1 ∧
        ((traj ω).V (Fin.last T)).card = q_phase1} := by
  have h_eq :
      {ω | I_X ×ˢ I_Y ⊆ (traj ω).U (Fin.last T) ×ˢ (traj ω).V (Fin.last T)} =
      {ω | I_X ×ˢ I_Y ⊆ (traj ω).U (Fin.last T) ×ˢ (traj ω).V (Fin.last T) ∧
        ((traj ω).U (Fin.last T)).card = p_phase1 ∧
        ((traj ω).V (Fin.last T)).card = q_phase1} := by
    ext ω
    have hsum := (traj ω).card_add_at (Fin.last T)
    simp only [Fin.val_last, Finset.card_univ, Fintype.card_fin] at hsum
    have hU := (traj ω).card_U_ge (by simpa using hp_hi) (Fin.last T)
    have hV := (traj ω).card_V_ge (by simpa using hq_hi) (Fin.last T)
    exact ⟨fun h ↦ ⟨h, by omega, by omega⟩, fun h ↦ h.1⟩
  rw [← h_eq]
  exact theorem_one_phase_one_sure_screening P R ρ I_X I_Y traj ℱ_row ℱ_col
    hp₀ hp₀_pos hp_phase1 hp_hi hq₀ hq₀_pos hq_phase1 hq_hi
    hρ₀ hη hε_pos hε_hi hR_meas hU_meas hV_meas hSub hMGF h_sig h_noise

end
end Papers.arxiv_2606_03018
