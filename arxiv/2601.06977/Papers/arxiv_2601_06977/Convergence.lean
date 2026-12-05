/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengjie Xiong, Yangyang Xu, "Alternating
   Direction Method of Multipliers for nonlinear constrained convex problems and applications to
   distributed resource allocation and constrained machine learning", arXiv:2601.06977 (v2),
   https://arxiv.org/abs/2601.06977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06977.CoreInequality
public import Papers.arxiv_2601_06977.LyapunovAnalysis

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Global Convergence of NL-ADMM to Optimality

Formalizes the Lyapunov descent inequality, the telescoping dual-step summability
bound, and global convergence of both
feasibility residuals and objective values (`Theorem 3.3`, ) from
Section 3.2 of Xiong and Xu (`arXiv:2601.06977v2`).

## Main declarations

* `Papers.arxiv_2601_06977.lyapunov_descent_ineq`: one-step Lyapunov descent inequality for all
  `k ≥ 1`, feasible `(x', y')`, `u₁' ≥ 0`, and `u₂'` (, `main.tex:996-1015`).
* `Papers.arxiv_2601_06977.telescoping_lyapunov_bound`: finite-horizon summed Lyapunov inequality
  (, `main.tex:1051-1079`).
* `Papers.arxiv_2601_06977.dual_step_finite_sum_le_rateC3`: finite partial-sum bound `≤ c₃`
  (, `main.tex:1100-1111`).
* `Papers.arxiv_2601_06977.dual_step_summable`: infinite series convergence of squared dual steps
  (, `main.tex:1126-1128`).
* `Papers.arxiv_2601_06977.tendsto_constraint_violation`: convergence of constraint violation
  `‖[h(x^k) - B y^k]_+‖ + ‖A x^k + C y^k - d‖ → 0` (`Theorem 3.3`, ).
* `Papers.arxiv_2601_06977.tendsto_objective_gap`: convergence of objective value gap
  `f(x^k) + g(y^k) - (f(x*) + g(y*)) → 0` (`Theorem 3.3`, ).

## Source correspondence

Read against `main.tex` (`arXiv:2601.06977v2`):

* Lyapunov descent (`main.tex:996-1015`, ): `lyapunov_descent_ineq`.
* Telescoping sum (`main.tex:1051-1079`, ): `telescoping_lyapunov_bound`.
* Dual step summability (`main.tex:1100-1143`, , ,
  ): `dual_step_finite_sum_le_rateC3`, `dual_step_summable`.
* Objective upper bound (`main.tex:1193-1210`, ): `obj_gap_upper_bound`.
* Theorem 3.3 (`main.tex:935-952`, ): `tendsto_constraint_violation`,
  `tendsto_objective_gap`.
-/

public section
noncomputable section

open Filter Set Topology BigOperators
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2601_06977

/-! ### Private Algebraic Helpers -/

section Helpers

private lemma norm_neg_add_sq_eq_sub {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖-a + b‖ ^ 2 = ‖a - b‖ ^ 2 := by
  have h : -a + b = -(a - b) := by abel
  rw [h, norm_neg]

private lemma coeff_decomp {β γ : ℝ} (hγ : γ ≠ 0) :
    (β / (2 * γ)) - (β / γ) * (1 - 1 / γ) = β * ((2 - γ) / (2 * γ ^ 2)) := by
  field_simp [hγ]
  ring

private lemma inner_posPart_bound {n : ℕ} (v u : EuclideanSpace ℝ (Fin n)) (hu : NonnegVec u) :
    ⟪v, u⟫ ≤ ‖u‖ * ‖posPart v‖ := by
  calc ⟪v, u⟫
    _ ≤ ⟪posPart v, u⟫ := inner_posPart_nonneg_of_vecLe (vecLe_posPart v) hu
    _ ≤ ‖posPart v‖ * ‖u‖ := real_inner_le_norm (posPart v) u
    _ = ‖u‖ * ‖posPart v‖ := mul_comm _ _

private lemma inner_norm_bound {n : ℕ} (v u : EuclideanSpace ℝ (Fin n)) :
    ⟪v, u⟫ ≤ ‖u‖ * ‖v‖ := by
  calc ⟪v, u⟫
    _ ≤ |⟪v, u⟫| := le_abs_self _
    _ ≤ ‖v‖ * ‖u‖ := abs_real_inner_le_norm v u
    _ = ‖u‖ * ‖v‖ := mul_comm _ _

end Helpers

/-! ### Lyapunov Descent Inequality and Telescoping Dual-Step Summability -/

section LyapunovDescent

/-- One-step Lyapunov descent inequality (, `main.tex:996-1017`): for all `k ≥ 1`,
any feasible `(x', y')`, any `u₁' ≥ 0`, and any `u₂'`. -/
theorem lyapunov_descent_ineq {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (hh : ComponentConvex P.h)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂)
    {k : ℕ} (hk : 1 ≤ k)
    {x' : EuclideanSpace ℝ (Fin n₁)} {y' : EuclideanSpace ℝ (Fin n₂)}
    (hfeas : IsFeasible P x' y')
    {u₁' : EuclideanSpace ℝ (Fin m₁)} (hu₁' : NonnegVec u₁')
    (u₂' : EuclideanSpace ℝ (Fin m₂)) :
    (P.f (x (k + 1))).toReal + (P.g (y (k + 1))).toReal -
      ((P.f x').toReal + (P.g y').toReal) +
      β₁ * ⟪P.h (x (k + 1)) - mulVecE P.B (y (k + 1)), u₁'⟫ +
      β₂ * ⟪mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d, u₂'⟫ +
      β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2)) * ‖u₁ (k + 1) - u₁ k‖ ^ 2 +
      β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 +
      lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁' u₂' y' (k + 1) ≤
      lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁' u₂' y' k +
      (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖u₁ k - u₁ (k - 1)‖ ^ 2 +
      (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖u₂ k - u₂ (k - 1)‖ ^ 2 := by
  let s' : EuclideanSpace ℝ (Fin m₁) := mulVecE P.B y' - P.h x'
  have hs' : NonnegVec s' := (vecLe_iff_nonnegVec_sub _ _).mp hfeas.1
  have hH_feas : reformH P x' s' = mulVecE P.B y' := by
    rw [reformH_def]
    dsimp only [s']
    abel
  have hL_feas : reformL P x' + mulVecE P.C y' = 0 := by
    rw [reformL_def, ← hfeas.2.1]
    abel
  have hcore := core_ineq P hf hg hh hβ₁ hβ₂ hγ₁ hγ₂ x s y u₁ u₂ htraj hk
    hs' hH_feas hL_feas hfeas.2.2.1 hfeas.2.2.2 u₁' u₂'
  have hsk1 : NonnegVec (s (k + 1)) := htraj.nonneg_s k
  have hinner_s : 0 ≤ ⟪s (k + 1), u₁'⟫ := by
    rw [inner_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hsk1 i) (hu₁' i)
  have hH_split : ⟪reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1)), u₁'⟫ =
      ⟪P.h (x (k + 1)) - mulVecE P.B (y (k + 1)), u₁'⟫ + ⟪s (k + 1), u₁'⟫ := by
    have hvec : reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1)) =
        (P.h (x (k + 1)) - mulVecE P.B (y (k + 1))) + s (k + 1) := by
      rw [reformH_def]; abel
    rw [hvec, inner_add_left]
  have hL_eq : reformL P (x (k + 1)) + mulVecE P.C (y (k + 1)) =
      mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d := by
    rw [reformL_def]; abel
  have hV_diff := lyapunovV_sub_succ P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁' u₂' y' k
  rw [norm_neg_add_sq_eq_sub (mulVecE P.C (y k)),
    norm_neg_add_sq_eq_sub (mulVecE P.C (y (k + 1)))] at hV_diff
  have hc1 := coeff_decomp (β := β₁) hγ₁
  have hc2 := coeff_decomp (β := β₂) hγ₂
  rw [hH_split, hL_eq] at hcore
  have hs_nonneg : 0 ≤ β₁ * ⟪s (k + 1), u₁'⟫ := mul_nonneg hβ₁.le hinner_s
  nlinarith

/-- Telescoping sum of the Lyapunov descent inequality over `k = 1, ..., K` (,
`main.tex:1053-1079`). -/
theorem telescoping_lyapunov_bound {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (hh : ComponentConvex P.h)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₂0 : 0 < γ₂)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂)
    {xStar : EuclideanSpace ℝ (Fin n₁)} {yStar : EuclideanSpace ℝ (Fin n₂)}
    {u₁Star : EuclideanSpace ℝ (Fin m₁)} {u₂Star : EuclideanSpace ℝ (Fin m₂)}
    (hkkt : IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star)
    {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.range K,
      ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal -
        ((P.f xStar).toReal + (P.g yStar).toReal) +
        β₁ * ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁Star⟫ +
        β₂ * ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂Star⟫)) +
      β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - (1 / 2) * (1 - 1 / γ₁) ^ 2) *
        (∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2) +
      β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - (1 / 2) * (1 - 1 / γ₂) ^ 2) *
        (∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) +
      β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2)) * ‖u₁ (K + 1) - u₁ K‖ ^ 2 +
      β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2)) * ‖u₂ (K + 1) - u₂ K‖ ^ 2 +
      lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar (K + 1) ≤
      lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar 1 +
      (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖u₁ 1 - u₁ 0‖ ^ 2 +
      (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖u₂ 1 - u₂ 0‖ ^ 2 := by
  have hfeas := hkkt.isFeasible
  have hu₁Star : NonnegVec u₁Star := hkkt.2.2.2.2.1
  let V : ℕ → ℝ := lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar
  let lag : ℕ → ℝ := fun k ↦
    (P.f (x (k + 1))).toReal + (P.g (y (k + 1))).toReal -
      ((P.f xStar).toReal + (P.g yStar).toReal) +
      β₁ * ⟪P.h (x (k + 1)) - mulVecE P.B (y (k + 1)), u₁Star⟫ +
      β₂ * ⟪mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d, u₂Star⟫
  let a₁ : ℝ := β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2))
  let a₂ : ℝ := β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2))
  let b₁ : ℝ := (β₁ / 2) * (1 - 1 / γ₁) ^ 2
  let b₂ : ℝ := (β₂ / 2) * (1 - 1 / γ₂) ^ 2
  have hstep : ∀ k : ℕ, 1 ≤ k →
      lag k + a₁ * ‖u₁ (k + 1) - u₁ k‖ ^ 2 + a₂ * ‖u₂ (k + 1) - u₂ k‖ ^ 2 + V (k + 1) ≤
        V k + b₁ * ‖u₁ k - u₁ (k - 1)‖ ^ 2 + b₂ * ‖u₂ k - u₂ (k - 1)‖ ^ 2 :=
    fun k hk ↦ lyapunov_descent_ineq P hf hg hh hβ₁ hβ₂ hγ₁0.ne' hγ₂0.ne'
      x s y u₁ u₂ htraj hk hfeas hu₁Star u₂Star
  have ha₁_sub : β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - (1 / 2) * (1 - 1 / γ₁) ^ 2) = a₁ - b₁ := by
    dsimp only [a₁, b₁]; ring
  have ha₂_sub : β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - (1 / 2) * (1 - 1 / γ₂) ^ 2) = a₂ - b₂ := by
    dsimp only [a₂, b₂]; ring
  rw [ha₁_sub, ha₂_sub]
  change (∑ k ∈ Finset.range K, lag (k + 1)) +
    (a₁ - b₁) * (∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2) +
    (a₂ - b₂) * (∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) +
    a₁ * ‖u₁ (K + 1) - u₁ K‖ ^ 2 + a₂ * ‖u₂ (K + 1) - u₂ K‖ ^ 2 + V (K + 1) ≤
    V 1 + b₁ * ‖u₁ 1 - u₁ 0‖ ^ 2 + b₂ * ‖u₂ 1 - u₂ 0‖ ^ 2
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
  induction m with
  | zero =>
    simp only [zero_add, Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero,
      Finset.range_one, Finset.sum_singleton]
    have h1 := hstep 1 le_rfl
    simp only [Nat.sub_self] at h1
    linarith
  | succ m ih =>
    have hnext := hstep (m + 1 + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hnext
    have hsum_lag : ∑ k ∈ Finset.range (m + 1 + 1), lag (k + 1) =
        (∑ k ∈ Finset.range (m + 1), lag (k + 1)) + lag (m + 1 + 1) :=
      Finset.sum_range_succ _ (m + 1)
    have hsum_u₁ : ∑ k ∈ Finset.range (m + 1 + 1 - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 =
        (∑ k ∈ Finset.range (m + 1 - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2) +
          ‖u₁ (m + 1 + 1) - u₁ (m + 1)‖ ^ 2 := by
      have hrw : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
      rw [hrw, Finset.sum_range_succ]
      have hidx : (m + 1 - 1) + 2 = m + 1 + 1 := by omega
      have hidx2 : (m + 1 - 1) + 1 = m + 1 := by omega
      rw [hidx, hidx2]
    have hsum_u₂ : ∑ k ∈ Finset.range (m + 1 + 1 - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2 =
        (∑ k ∈ Finset.range (m + 1 - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) +
          ‖u₂ (m + 1 + 1) - u₂ (m + 1)‖ ^ 2 := by
      have hrw : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
      rw [hrw, Finset.sum_range_succ]
      have hidx : (m + 1 - 1) + 2 = m + 1 + 1 := by omega
      have hidx2 : (m + 1 - 1) + 1 = m + 1 := by omega
      rw [hidx, hidx2]
    rw [hsum_lag, hsum_u₁, hsum_u₂]
    have ih' := ih (by omega)
    linarith

/-- Finite partial-sum bound `∑_{k=1}^{K-1} (‖u₁^{k+1} - u₁^k‖² + ‖u₂^{k+1} - u₂^k‖²) ≤ c₃`
(, `main.tex:1100-1111`). -/
theorem dual_step_finite_sum_le_rateC3 {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (hh : ComponentConvex P.h)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂)
    {xStar : EuclideanSpace ℝ (Fin n₁)} {yStar : EuclideanSpace ℝ (Fin n₂)}
    {u₁Star : EuclideanSpace ℝ (Fin m₁)} {u₂Star : EuclideanSpace ℝ (Fin m₂)}
    (hkkt : IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range (K - 1),
      (‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 + ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) ≤
      rateC3 P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by
  have htele := telescoping_lyapunov_bound P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₂0
    x s y u₁ u₂ htraj hkkt hK
  have hlag_nonneg : 0 ≤ ∑ k ∈ Finset.range K,
      ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal -
        ((P.f xStar).toReal + (P.g yStar).toReal) +
        β₁ * ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁Star⟫ +
        β₂ * ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂Star⟫) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact kkt_saddle_ineq P hβ₁.le β₂ hkkt
      (xSubproblem_ne_top P hf β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj (k + 1))
      (ySubproblem_ne_top P hg β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj (k + 1))
  have hV_nonneg :
      0 ≤ lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar (K + 1) :=
    lyapunovV_nonneg P.B P.C hβ₁.le hβ₂.le hγ₁0 hγ₂0 y u₁ u₂ u₁Star u₂Star yStar (K + 1)
  have hc2_pos := rateC2_pos hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
  have hs1_nonneg : 0 ≤ ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2_nonneg : 0 ≤ ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_right (rateC2_le_left β₁ β₂ γ₁ γ₂) hs1_nonneg
  have h2 := mul_le_mul_of_nonneg_right (rateC2_le_right β₁ β₂ γ₁ γ₂) hs2_nonneg
  have hb1 :=
    mul_le_mul_of_nonneg_right (rateC1_ge_left β₁ β₂ γ₁ γ₂) (sq_nonneg ‖u₁ 1 - u₁ 0‖)
  have hb2 :=
    mul_le_mul_of_nonneg_right (rateC1_ge_right β₁ β₂ γ₁ γ₂) (sq_nonneg ‖u₂ 1 - u₂ 0‖)
  have htail1 : 0 ≤ β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2)) * ‖u₁ (K + 1) - u₁ K‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ₁.le (overrelaxation_lead_pos hγ₁0 hγ₁).le) (sq_nonneg _)
  have htail2 : 0 ≤ β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2)) * ‖u₂ (K + 1) - u₂ K‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ₂.le (overrelaxation_lead_pos hγ₂0 hγ₂).le) (sq_nonneg _)
  have hmul_le : rateC2 β₁ β₂ γ₁ γ₂ *
      ∑ k ∈ Finset.range (K - 1),
        (‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 + ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) ≤
      lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar 1 +
        rateC1 β₁ β₂ γ₁ γ₂ * (‖u₁ 1 - u₁ 0‖ ^ 2 + ‖u₂ 1 - u₂ 0‖ ^ 2) := by
    rw [Finset.sum_add_distrib, mul_add]
    have h12 :
        rateC2 β₁ β₂ γ₁ γ₂ * ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
        rateC2 β₁ β₂ γ₁ γ₂ * ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2 ≤
        β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - 1 / 2 * (1 - 1 / γ₁) ^ 2) *
          ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
        β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - 1 / 2 * (1 - 1 / γ₂) ^ 2) *
          ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2 :=
      add_le_add h1 h2
    have h12_lift :
        β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - 1 / 2 * (1 - 1 / γ₁) ^ 2) *
          ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
        β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - 1 / 2 * (1 - 1 / γ₂) ^ 2) *
          ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2 ≤
        (∑ k ∈ Finset.range K,
          ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal -
            ((P.f xStar).toReal + (P.g yStar).toReal) +
            β₁ * ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁Star⟫ +
            β₂ * ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂Star⟫)) +
        β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - 1 / 2 * (1 - 1 / γ₁) ^ 2) *
          ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
        β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - 1 / 2 * (1 - 1 / γ₂) ^ 2) *
          ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2 +
        β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2)) * ‖u₁ (K + 1) - u₁ K‖ ^ 2 +
        β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2)) * ‖u₂ (K + 1) - u₂ K‖ ^ 2 +
        lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar (K + 1) := by
      have ha :
          β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - 1 / 2 * (1 - 1 / γ₁) ^ 2) *
            ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
          β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - 1 / 2 * (1 - 1 / γ₂) ^ 2) *
            ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2 ≤
          (∑ k ∈ Finset.range K,
            ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal -
              ((P.f xStar).toReal + (P.g yStar).toReal) +
              β₁ * ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁Star⟫ +
              β₂ * ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂Star⟫)) +
          (β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - 1 / 2 * (1 - 1 / γ₁) ^ 2) *
            ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
          β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - 1 / 2 * (1 - 1 / γ₂) ^ 2) *
            ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) :=
        le_add_of_nonneg_left hlag_nonneg
      have hb :
          (∑ k ∈ Finset.range K,
            ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal -
              ((P.f xStar).toReal + (P.g yStar).toReal) +
              β₁ * ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁Star⟫ +
              β₂ * ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂Star⟫)) +
          (β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - 1 / 2 * (1 - 1 / γ₁) ^ 2) *
            ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
          β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - 1 / 2 * (1 - 1 / γ₂) ^ 2) *
            ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) ≤
          ((∑ k ∈ Finset.range K,
            ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal -
              ((P.f xStar).toReal + (P.g yStar).toReal) +
              β₁ * ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁Star⟫ +
              β₂ * ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂Star⟫)) +
          (β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2) - 1 / 2 * (1 - 1 / γ₁) ^ 2) *
            ∑ k ∈ Finset.range (K - 1), ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
          β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2) - 1 / 2 * (1 - 1 / γ₂) ^ 2) *
            ∑ k ∈ Finset.range (K - 1), ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2)) +
          (β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2)) * ‖u₁ (K + 1) - u₁ K‖ ^ 2 +
          β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2)) * ‖u₂ (K + 1) - u₂ K‖ ^ 2 +
          lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar (K + 1)) :=
        le_add_of_nonneg_right (add_nonneg (add_nonneg htail1 htail2) hV_nonneg)
      have hc := le_trans ha hb
      rw [← add_assoc, ← add_assoc, ← add_assoc] at hc
      exact hc
    have hrhs :
        lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar 1 +
          (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖u₁ 1 - u₁ 0‖ ^ 2 +
          (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖u₂ 1 - u₂ 0‖ ^ 2 ≤
        lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar 1 +
          rateC1 β₁ β₂ γ₁ γ₂ * (‖u₁ 1 - u₁ 0‖ ^ 2 + ‖u₂ 1 - u₂ 0‖ ^ 2) := by
      rw [add_assoc, mul_add]
      exact add_le_add le_rfl (add_le_add hb1 hb2)
    exact le_trans (le_trans h12 h12_lift) (le_trans htele hrhs)
  rw [rateC3_def, le_div_iff₀ hc2_pos, mul_comm]
  exact hmul_le

/-- Infinite series convergence `∑_{k=1}^∞ (‖u₁^{k+1} - u₁^k‖² + ‖u₂^{k+1} - u₂^k‖²) < ∞`
(, `main.tex:1126-1128`). -/
theorem dual_step_summable {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (hh : ComponentConvex P.h)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂)
    {xStar : EuclideanSpace ℝ (Fin n₁)} {yStar : EuclideanSpace ℝ (Fin n₂)}
    {u₁Star : EuclideanSpace ℝ (Fin m₁)} {u₂Star : EuclideanSpace ℝ (Fin m₂)}
    (hkkt : IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star) :
    Summable (fun k ↦ ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 + ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) := by
  refine summable_of_sum_range_le (c := rateC3 P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar)
    (fun k ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) fun N ↦ ?_
  have h := dual_step_finite_sum_le_rateC3 P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
    x s y u₁ u₂ htraj hkkt (K := N + 1) (by omega)
  simpa only [Nat.add_sub_cancel] using h

end LyapunovDescent

/-! ### Global Convergence to Optimality (Theorem 3.3) -/

section GlobalConvergence

/-- Objective value gap upper bound (, `main.tex:1193-1210`). -/
theorem obj_gap_upper_bound {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (hh : ComponentConvex P.h)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂)
    {xStar : EuclideanSpace ℝ (Fin n₁)} {yStar : EuclideanSpace ℝ (Fin n₂)}
    {u₁Star : EuclideanSpace ℝ (Fin m₁)} {u₂Star : EuclideanSpace ℝ (Fin m₂)}
    (hkkt : IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star)
    {k : ℕ} (hk : 1 ≤ k) :
    (P.f (x (k + 1))).toReal + (P.g (y (k + 1))).toReal -
      ((P.f xStar).toReal + (P.g yStar).toReal) ≤
      β₁ * ‖u₁Star‖ *
        ‖reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1))‖ +
      β₂ * ‖u₂Star‖ * ‖mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d‖ +
      (lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar k -
        lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar (k + 1)) +
      (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖u₁ k - u₁ (k - 1)‖ ^ 2 +
      (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖u₂ k - u₂ (k - 1)‖ ^ 2 := by
  have hfeas := hkkt.isFeasible
  let sStar : EuclideanSpace ℝ (Fin m₁) := mulVecE P.B yStar - P.h xStar
  have hsStar : NonnegVec sStar := (vecLe_iff_nonnegVec_sub _ _).mp hfeas.1
  have hH_feas : reformH P xStar sStar = mulVecE P.B yStar := by
    rw [reformH_def]; dsimp only [sStar]; abel
  have hL_feas : reformL P xStar + mulVecE P.C yStar = 0 := by
    rw [reformL_def, ← hfeas.2.1]; abel
  have hcore := core_ineq P hf hg hh hβ₁ hβ₂ hγ₁0.ne' hγ₂0.ne' x s y u₁ u₂ htraj hk
    hsStar hH_feas hL_feas hfeas.2.2.1 hfeas.2.2.2 u₁Star u₂Star
  have ha₁ : 0 ≤ β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2)) * ‖u₁ (k + 1) - u₁ k‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ₁.le (overrelaxation_lead_pos hγ₁0 hγ₁).le) (sq_nonneg _)
  have ha₂ : 0 ≤ β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ₂.le (overrelaxation_lead_pos hγ₂0 hγ₂).le) (sq_nonneg _)
  have hL_eq : reformL P (x (k + 1)) + mulVecE P.C (y (k + 1)) =
      mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d := by
    rw [reformL_def]; abel
  have hV_diff := lyapunovV_sub_succ P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar k
  rw [norm_neg_add_sq_eq_sub (mulVecE P.C (y k)),
    norm_neg_add_sq_eq_sub (mulVecE P.C (y (k + 1)))] at hV_diff
  have hc1 := coeff_decomp (β := β₁) hγ₁0.ne'
  have hc2 := coeff_decomp (β := β₂) hγ₂0.ne'
  have hb₁ : -β₁ * ‖u₁Star‖ *
      ‖reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1))‖ ≤
      β₁ * ⟪reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1)), u₁Star⟫ := by
    have h := inner_norm_bound
      (reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1))) (-u₁Star)
    rw [inner_neg_right, norm_neg] at h
    nlinarith [mul_le_mul_of_nonneg_left h hβ₁.le]
  have hb₂ : -β₂ * ‖u₂Star‖ * ‖mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d‖ ≤
      β₂ * ⟪mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d, u₂Star⟫ := by
    have h := inner_norm_bound (mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d) (-u₂Star)
    rw [inner_neg_right, norm_neg] at h
    nlinarith [mul_le_mul_of_nonneg_left h hβ₂.le]
  rw [hL_eq] at hcore
  have hc1' := congrArg (· * ‖u₁ (k + 1) - u₁ k‖ ^ 2) hc1
  have hc2' := congrArg (· * ‖u₂ (k + 1) - u₂ k‖ ^ 2) hc2
  ring_nf at hcore hV_diff hc1' hc2' ha₁ ha₂ hb₁ hb₂ ⊢
  clear hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂ htraj hk hfeas hsStar hH_feas hL_feas
  linarith

/-- Theorem 3.3 (, part 1): global convergence of primal constraint
violations `‖[h(x^k) - B y^k]_+‖ + ‖A x^k + C y^k - d‖ → 0` as `k → ∞`. -/
theorem tendsto_constraint_violation {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (hh : ComponentConvex P.h)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂)
    (hKKT : HasKKTPoint P β₁ β₂) :
    Tendsto (fun k ↦
      ‖posPart (P.h (x (k + 1)) - mulVecE P.B (y (k + 1)))‖ +
        ‖mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d‖) atTop (𝓝 0) := by
  obtain ⟨xStar, yStar, u₁Star, u₂Star, hkkt⟩ := hKKT
  have hsum := dual_step_summable P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂ x s y u₁ u₂ htraj hkkt
  obtain ⟨hdu₁_shift, hdu₂_shift⟩ :=
    tendsto_norm_zero_of_summable_sq_add (fun k ↦ u₁ (k + 1)) (fun k ↦ u₂ (k + 1)) hsum
  have hdu₁ : Tendsto (fun k ↦ ‖u₁ (k + 1) - u₁ k‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hdu₁_shift
  have hdu₂ : Tendsto (fun k ↦ ‖u₂ (k + 1) - u₂ k‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hdu₂_shift
  have hdom : Tendsto (fun k ↦
      (1 / γ₁) * ‖u₁ (k + 1) - u₁ k‖ + (1 / γ₂) * ‖u₂ (k + 1) - u₂ k‖) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul hdu₁).add (tendsto_const_nhds.mul hdu₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
    (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) fun k ↦ ?_
  have hu₁ := (htraj.2 k).2.2.2.1
  have hu₂ := (htraj.2 k).2.2.2.2
  have hres₁ : P.h (x (k + 1)) + s (k + 1) - mulVecE P.B (y (k + 1)) =
      (1 / γ₁) • (u₁ (k + 1) - u₁ k) := by
    have hdiff : u₁ (k + 1) - u₁ k =
        γ₁ • (P.h (x (k + 1)) + s (k + 1) - mulVecE P.B (y (k + 1))) := by
      rw [hu₁]; abel
    rw [hdiff, smul_smul, one_div_mul_cancel hγ₁0.ne', one_smul]
  have hres₂ : mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d =
      (1 / γ₂) • (u₂ (k + 1) - u₂ k) := by
    have hdiff : u₂ (k + 1) - u₂ k =
        γ₂ • (mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d) := by
      rw [hu₂]; abel
    rw [hdiff, smul_smul, one_div_mul_cancel hγ₂0.ne', one_smul]
  have hpos_le : ‖posPart (P.h (x (k + 1)) - mulVecE P.B (y (k + 1)))‖ ≤
      (1 / γ₁) * ‖u₁ (k + 1) - u₁ k‖ := by
    have hsq := norm_sq_posPart_le_norm_sq_add
      (P.h (x (k + 1)) - mulVecE P.B (y (k + 1))) (htraj.nonneg_s k)
    have hrw : P.h (x (k + 1)) - mulVecE P.B (y (k + 1)) + s (k + 1) =
        P.h (x (k + 1)) + s (k + 1) - mulVecE P.B (y (k + 1)) := by abel
    rw [hrw, hres₁, norm_smul, Real.norm_of_nonneg (by positivity)] at hsq
    nlinarith [norm_nonneg (posPart (P.h (x (k + 1)) - mulVecE P.B (y (k + 1)))),
      mul_nonneg (show 0 ≤ 1 / γ₁ by positivity) (norm_nonneg (u₁ (k + 1) - u₁ k))]
  have heq_norm : ‖mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d‖ =
      (1 / γ₂) * ‖u₂ (k + 1) - u₂ k‖ := by
    rw [hres₂, norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith

/-- Theorem 3.3 (, part 2): global convergence of objective values
`f(x^k) + g(y^k) - (f(x*) + g(y*)) → 0` as `k → ∞`. -/
theorem tendsto_objective_gap {n₁ n₂ m₁ m₂ : ℕ}
    (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
    (hf : IsProperConvexEReal P.f) (hg : IsProperConvexEReal P.g)
    (hh : ComponentConvex P.h)
    {β₁ β₂ γ₁ γ₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hγ₁0 : 0 < γ₁) (hγ₁ : γ₁ < goldenRatioUpper)
    (hγ₂0 : 0 < γ₂) (hγ₂ : γ₂ < goldenRatioUpper)
    (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
    (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
    (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
    (htraj : IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂)
    {xStar : EuclideanSpace ℝ (Fin n₁)} {yStar : EuclideanSpace ℝ (Fin n₂)}
    {u₁Star : EuclideanSpace ℝ (Fin m₁)} {u₂Star : EuclideanSpace ℝ (Fin m₂)}
    (hkkt : IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star) :
    Tendsto (fun k ↦
      (P.f (x (k + 1))).toReal + (P.g (y (k + 1))).toReal -
        ((P.f xStar).toReal + (P.g yStar).toReal)) atTop (𝓝 0) := by
  have hsum := dual_step_summable P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂ x s y u₁ u₂ htraj hkkt
  obtain ⟨hdu₁_shift, hdu₂_shift⟩ :=
    tendsto_norm_zero_of_summable_sq_add (fun k ↦ u₁ (k + 1)) (fun k ↦ u₂ (k + 1)) hsum
  have hdu₁ : Tendsto (fun k ↦ ‖u₁ (k + 1) - u₁ k‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hdu₁_shift
  have hdu₂ : Tendsto (fun k ↦ ‖u₂ (k + 1) - u₂ k‖) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hdu₂_shift
  let V : ℕ → ℝ := lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar
  let ε : ℕ → ℝ := fun k ↦
    (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖u₁ k - u₁ (k - 1)‖ ^ 2 +
      (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖u₂ k - u₂ (k - 1)‖ ^ 2
  have hε_sum : Summable ε := by
    rw [← summable_nat_add_iff 2]
    have hε_shift : (fun k ↦ ε (k + 2)) = fun k ↦
        (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 +
          (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2 := by
      ext k
      dsimp only [ε]
      rw [show k + 2 - 1 = k + 1 by omega]
    rw [hε_shift]
    have h1 : Summable (fun k ↦ ‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ le_add_of_nonneg_right (sq_nonneg _)) hsum
    have h2 : Summable (fun k ↦ ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        (fun k ↦ le_add_of_nonneg_left (sq_nonneg _)) hsum
    exact (h1.mul_left _).add (h2.mul_left _)
  have hV_step : ∀ k ≥ 1, V (k + 1) ≤ V k + ε k := by
    intro k hk
    have hdesc := lyapunov_descent_ineq P hf hg hh hβ₁ hβ₂ hγ₁0.ne' hγ₂0.ne'
      x s y u₁ u₂ htraj hk hkkt.isFeasible hkkt.2.2.2.2.1 u₂Star
    have hlag := kkt_saddle_ineq P hβ₁.le β₂ hkkt
      (xSubproblem_ne_top P hf β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj k)
      (ySubproblem_ne_top P hg β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj k)
    have ha₁ : 0 ≤ β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2)) * ‖u₁ (k + 1) - u₁ k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hβ₁.le (overrelaxation_lead_pos hγ₁0 hγ₁).le) (sq_nonneg _)
    have ha₂ : 0 ≤ β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hβ₂.le (overrelaxation_lead_pos hγ₂0 hγ₂).le) (sq_nonneg _)
    dsimp only [V, ε]
    linarith
  have hV_diff_lim : Tendsto (fun k ↦ V k - V (k + 1)) atTop (𝓝 0) :=
    quasiFejer_tendsto_sub_succ
      (fun k _ ↦ lyapunovV_nonneg P.B P.C hβ₁.le hβ₂.le hγ₁0 hγ₂0 y u₁ u₂ u₁Star u₂Star yStar k)
      (fun k _ ↦ by dsimp only [ε]; positivity)
      hε_sum hV_step
  have hε_lim : Tendsto ε atTop (𝓝 0) := hε_sum.tendsto_atTop_zero
  have hviol := tendsto_constraint_violation P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
    x s y u₁ u₂ htraj ⟨xStar, yStar, u₁Star, u₂Star, hkkt⟩
  have hpos_lim : Tendsto
      (fun k ↦ ‖posPart (P.h (x (k + 1)) - mulVecE P.B (y (k + 1)))‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hviol
      (fun _ ↦ norm_nonneg _) (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _))
  have heq_lim : Tendsto
      (fun k ↦ ‖mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hviol
      (fun _ ↦ norm_nonneg _) (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _))
  have hlower : Tendsto (fun k ↦
      -β₁ * ‖u₁Star‖ * ‖posPart (P.h (x (k + 1)) - mulVecE P.B (y (k + 1)))‖ -
        β₂ * ‖u₂Star‖ * ‖mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds.mul hpos_lim).sub (tendsto_const_nhds.mul heq_lim)
  have hH_res_lim : Tendsto
      (fun k ↦ ‖reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1))‖) atTop (𝓝 0) := by
    have hdom : Tendsto (fun k ↦ (1 / γ₁) * ‖u₁ (k + 1) - u₁ k‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hdu₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hu₁ := (htraj.2 k).2.2.2.1
    have hres₁ : reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1)) =
        (1 / γ₁) • (u₁ (k + 1) - u₁ k) := by
      have hdiff : u₁ (k + 1) - u₁ k =
          γ₁ • (reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1))) := by
        rw [reformH_def, hu₁]; abel
      rw [hdiff, smul_smul, one_div_mul_cancel hγ₁0.ne', one_smul]
    rw [hres₁, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hupper_lim : Tendsto (fun k ↦
      β₁ * ‖u₁Star‖ * ‖reformH P (x (k + 1)) (s (k + 1)) - mulVecE P.B (y (k + 1))‖ +
        β₂ * ‖u₂Star‖ * ‖mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d‖ +
        (V k - V (k + 1)) + ε k) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((tendsto_const_nhds.mul hH_res_lim).add (tendsto_const_nhds.mul heq_lim)).add
        hV_diff_lim).add hε_lim
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hlower.comp (tendsto_add_atTop_nat 1))
    (hupper_lim.comp (tendsto_add_atTop_nat 1)) ?_ ?_
  · intro k
    exact kkt_obj_lower_bound P hβ₁.le hβ₂.le hkkt
      (xSubproblem_ne_top P hf β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj (k + 1))
      (ySubproblem_ne_top P hg β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj (k + 1))
  · intro k
    dsimp only [Function.comp_apply, V, ε]
    exact le_trans
      (obj_gap_upper_bound P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
        x s y u₁ u₂ htraj hkkt (k := k + 1) (Nat.succ_pos k))
      (by rw [add_assoc])

end GlobalConvergence

end Papers.arxiv_2601_06977
