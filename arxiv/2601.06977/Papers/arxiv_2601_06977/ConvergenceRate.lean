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

public import Papers.arxiv_2601_06977.Convergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ergodic O(1/K) Convergence Rate and Non-Vacuity Witness

Formalizes the ergodic variational inequality, the `O(1/K)` ergodic convergence
rate for feasibility residuals and objective gaps (`Theorem 3.4`, `main.tex:1296-1327`), a
counterexample refuting the literal `c₄` / `rateM` formula (`main.tex:1309-1310, 1321, 1325` of
`arXiv:2601.06977v2`), and a concrete non-degenerate nonlinearly constrained convex optimization
instance jointly inhabiting all model, KKT, and NL-ADMM trajectory hypotheses.

## Main declarations

* `Papers.arxiv_2601_06977.ergodic_variational_ineq`: ergodic primal-dual inequality
  (`main.tex:1416-1448`).
* `Papers.arxiv_2601_06977.ergodic_constraint_rate`: ergodic `O(1/K)` bound on constraint
  violations `‖[r̄₁^K]_+‖ + ‖r̄₂^K‖` (`Theorem 3.4`, `main.tex:1317`, using `rateMSharp`).
* `Papers.arxiv_2601_06977.ergodic_objective_rate`: ergodic `O(1/K)` two-sided bound on the
  objective gap `f(x̄^K) + g(ȳ^K) - (f(x*) + g(y*))` (`Theorem 3.4`, `main.tex:1321`, using
  `rateMSharp`).
* `Papers.arxiv_2601_06977.witnessProblem`, `Papers.arxiv_2601_06977.witnessProblem_nonvacuous`:
  concrete `2 × 2` nonlinearly constrained quadratic problem with explicit KKT solution and
  NL-ADMM trajectory.
* `Papers.arxiv_2601_06977.rateM_literal_counterexample`: concrete 1D counterexample refuting the
  literal `c₄` / `rateM` objective upper bound (`main.tex:1309-1310, 1321, 1325` of
  `arXiv:2601.06977v2`).

## Source correspondence

Read against `main.tex` (`arXiv:2601.06977v2`):

* Ergodic variational inequality (`main.tex:1416-1448`, ): `ergodic_variational_ineq`.
* Theorem 3.4 (`main.tex:1296-1327`): `ergodic_constraint_rate`, `ergodic_objective_rate`.
* Literal `c₄` / `rateM` counterexample (`main.tex:1309-1310, 1321, 1325`):
  `rateM_literal_counterexample`.
* Joint non-vacuity witness (`main.tex:120-165`, `337-353`, `935-952`, `1296-1327`):
  `witnessProblem`, `witnessProblem_nonvacuous`.
-/

public section
noncomputable section

open Filter Set Topology BigOperators
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2601_06977

/-! ### Ergodic Variational Inequality and O(1/K) Convergence Rate (Theorem 3.4) -/

section ErgodicRate

/-- Ergodic primal-dual variational inequality (, `main.tex:1416-1448`) for all
`K ≥ 1`, `u₁' ≥ 0`, and `u₂'`. -/
theorem ergodic_variational_ineq {n₁ n₂ m₁ m₂ : ℕ}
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
    {K : ℕ} (hK : 1 ≤ K)
    {u₁' : EuclideanSpace ℝ (Fin m₁)} (hu₁' : NonnegVec u₁')
    (u₂' : EuclideanSpace ℝ (Fin m₂)) :
    P.f (ergodicX x K) ≠ ⊤ ∧ P.g (ergodicY y K) ≠ ⊤ ∧
      (P.f (ergodicX x K)).toReal + (P.g (ergodicY y K)).toReal -
        ((P.f xStar).toReal + (P.g yStar).toReal) +
        β₁ * ⟪ergodicR1 P x y K, u₁'⟫ + β₂ * ⟪ergodicR2 P x y K, u₂'⟫ ≤
        (alpha1 β₁ γ₁ (u₁ 1) u₁' + alpha2 β₂ γ₂ (u₂ 1) u₂' +
          rateC4Sharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar) / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfin : ∀ k ∈ Finset.range K, P.f (x (k + 2)) ≠ ⊤ ∧ P.g (y (k + 2)) ≠ ⊤ := fun k _ ↦
    ⟨xSubproblem_ne_top P hf β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj (k + 1),
      ySubproblem_ne_top P hg β₁ β₂ γ₁ γ₂ x s y u₁ u₂ htraj (k + 1)⟩
  obtain ⟨hfx_erg, hgy_erg, hobj_jensen⟩ := ergodic_obj_le P hf hg x y hK hfin
  refine ⟨hfx_erg, hgy_erg, ?_⟩
  have hR1_jensen := ergodicR1_inner_le P hh x y hK hu₁'
  have hR2_avg := ergodicR2_eq_average P x y hK
  have hR2_inner : ⟪ergodicR2 P x y K, u₂'⟫ =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂'⟫ := by
    rw [hR2_avg, real_inner_smul_left]
    congr 1
    induction Finset.range K using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, inner_add_left, ih, Finset.sum_insert ha]
  let V : ℕ → ℝ := lyapunovV P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁' u₂' yStar
  let term : ℕ → ℝ := fun k ↦
    (P.f (x (k + 1))).toReal + (P.g (y (k + 1))).toReal -
      ((P.f xStar).toReal + (P.g yStar).toReal) +
      β₁ * ⟪P.h (x (k + 1)) - mulVecE P.B (y (k + 1)), u₁'⟫ +
      β₂ * ⟪mulVecE P.A (x (k + 1)) + mulVecE P.C (y (k + 1)) - P.d, u₂'⟫
  let eps : ℕ → ℝ := fun k ↦
    (β₁ / 2) * (1 - 1 / γ₁) ^ 2 * ‖u₁ k - u₁ (k - 1)‖ ^ 2 +
      (β₂ / 2) * (1 - 1 / γ₂) ^ 2 * ‖u₂ k - u₂ (k - 1)‖ ^ 2
  have hstep : ∀ k : ℕ, 1 ≤ k → term k + V (k + 1) ≤ V k + eps k := by
    intro k hk
    dsimp only [term, V, eps]
    have hdesc := lyapunov_descent_ineq P hf hg hh hβ₁ hβ₂ hγ₁0.ne' hγ₂0.ne'
      x s y u₁ u₂ htraj hk hkkt.isFeasible hu₁' u₂'
    have ha₁ : 0 ≤ β₁ * ((2 - γ₁) / (2 * γ₁ ^ 2)) * ‖u₁ (k + 1) - u₁ k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hβ₁.le (overrelaxation_lead_pos hγ₁0 hγ₁).le) (sq_nonneg _)
    have ha₂ : 0 ≤ β₂ * ((2 - γ₂) / (2 * γ₂ ^ 2)) * ‖u₂ (k + 1) - u₂ k‖ ^ 2 :=
      mul_nonneg (mul_nonneg hβ₂.le (overrelaxation_lead_pos hγ₂0 hγ₂).le) (sq_nonneg _)
    linarith
  have htele_nat : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), term (k + 1)) + V (m + 2) ≤
      V 1 + ∑ k ∈ Finset.range (m + 1), eps (k + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      exact hstep 1 le_rfl
    | succ m ih =>
      have hnext := hstep (m + 2) (by omega)
      rw [Finset.sum_range_succ (fun k ↦ term (k + 1)) (m + 1),
        Finset.sum_range_succ (fun k ↦ eps (k + 1)) (m + 1)]
      linarith
  have htele : (∑ k ∈ Finset.range K, term (k + 1)) + V (K + 1) ≤
      V 1 + ∑ k ∈ Finset.range K, eps (k + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
    exact htele_nat m
  have hV_K1 : 0 ≤ V (K + 1) :=
    lyapunovV_nonneg P.B P.C hβ₁.le hβ₂.le hγ₁0 hγ₂0 y u₁ u₂ u₁' u₂' yStar (K + 1)
  have heps_sum : ∑ k ∈ Finset.range K, eps (k + 1) ≤
      rateC1 β₁ β₂ γ₁ γ₂ * (‖u₁ 1 - u₁ 0‖ ^ 2 + ‖u₂ 1 - u₂ 0‖ ^ 2) +
        rateC1 β₁ β₂ γ₁ γ₂ * rateC3 P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
    have hsplit : ∑ k ∈ Finset.range (m + 1), eps (k + 1) =
        eps 1 + ∑ k ∈ Finset.range m, eps (k + 2) := by
      rw [Finset.sum_range_succ', add_comm, zero_add]
    rw [hsplit]
    have h1 : eps 1 ≤ rateC1 β₁ β₂ γ₁ γ₂ * (‖u₁ 1 - u₁ 0‖ ^ 2 + ‖u₂ 1 - u₂ 0‖ ^ 2) := by
      dsimp only [eps]
      simp only [Nat.sub_self]
      have hb1 := mul_le_mul_of_nonneg_right (rateC1_ge_left β₁ β₂ γ₁ γ₂)
        (sq_nonneg ‖u₁ 1 - u₁ 0‖)
      have hb2 := mul_le_mul_of_nonneg_right (rateC1_ge_right β₁ β₂ γ₁ γ₂)
        (sq_nonneg ‖u₂ 1 - u₂ 0‖)
      linarith
    have htail_le : ∑ k ∈ Finset.range m, eps (k + 2) ≤
        rateC1 β₁ β₂ γ₁ γ₂ *
          ∑ k ∈ Finset.range m,
            (‖u₁ (k + 2) - u₁ (k + 1)‖ ^ 2 + ‖u₂ (k + 2) - u₂ (k + 1)‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hksub : k + 2 - 1 = k + 1 := by omega
      dsimp only [eps]
      simp only [hksub]
      have hb1 := mul_le_mul_of_nonneg_right (rateC1_ge_left β₁ β₂ γ₁ γ₂)
        (sq_nonneg ‖u₁ (k + 2) - u₁ (k + 1)‖)
      have hb2 := mul_le_mul_of_nonneg_right (rateC1_ge_right β₁ β₂ γ₁ γ₂)
        (sq_nonneg ‖u₂ (k + 2) - u₂ (k + 1)‖)
      linarith
    have hc3 := dual_step_finite_sum_le_rateC3 P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
      x s y u₁ u₂ htraj hkkt (K := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hc3
    have hc1 := rateC1_nonneg (β₂ := β₂) (γ₁ := γ₁) (γ₂ := γ₂) hβ₁.le
    nlinarith [mul_le_mul_of_nonneg_left hc3 hc1]
  have hV1_plus_eps : V 1 + ∑ k ∈ Finset.range K, eps (k + 1) ≤
      alpha1 β₁ γ₁ (u₁ 1) u₁' + alpha2 β₂ γ₂ (u₂ 1) u₂' +
        rateC4Sharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar := by
    have hV1 : V 1 = alpha1 β₁ γ₁ (u₁ 1) u₁' + alpha2 β₂ γ₂ (u₂ 1) u₂' +
        ((β₁ / 2) * ‖mulVecE P.B (y 1) - mulVecE P.B yStar‖ ^ 2 +
          (β₂ / 2) * ‖-(mulVecE P.C (y 1)) + mulVecE P.C yStar‖ ^ 2) := by
      dsimp only [V]
      rw [lyapunovV_def, alpha1_def, alpha2_def]
      ring
    rw [hV1, rateC4Sharp_def, rateC4_def]
    linarith
  have hsum_term : ∑ k ∈ Finset.range K, term (k + 1) =
      (∑ k ∈ Finset.range K, ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal)) -
        (K : ℝ) * ((P.f xStar).toReal + (P.g yStar).toReal) +
        β₁ * (∑ k ∈ Finset.range K, ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁'⟫) +
        β₂ * (∑ k ∈ Finset.range K,
          ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂'⟫) := by
    dsimp only [term]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    ring
  have hdiv : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, term (k + 1) ≤
      (alpha1 β₁ γ₁ (u₁ 1) u₁' + alpha2 β₂ γ₂ (u₂ 1) u₂' +
        rateC4Sharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar) / (K : ℝ) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hK_pos.le)
  have hinv_expand : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, term (k + 1) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((P.f (x (k + 2))).toReal + (P.g (y (k + 2))).toReal) -
        ((P.f xStar).toReal + (P.g yStar).toReal) +
        β₁ * ((K : ℝ)⁻¹ *
          ∑ k ∈ Finset.range K, ⟪P.h (x (k + 2)) - mulVecE P.B (y (k + 2)), u₁'⟫) +
        β₂ * ((K : ℝ)⁻¹ *
          ∑ k ∈ Finset.range K,
            ⟪mulVecE P.A (x (k + 2)) + mulVecE P.C (y (k + 2)) - P.d, u₂'⟫) := by
    rw [hsum_term]
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    field_simp [hK_ne]
  have hb1 := mul_le_mul_of_nonneg_left hR1_jensen hβ₁.le
  rw [hR2_inner]
  rw [hinv_expand] at hdiv
  linarith

private lemma ergodic_ball_ineq {n₁ n₂ m₁ m₂ : ℕ}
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
    {K : ℕ} (hK : 1 ≤ K)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ‖u₁Star‖ < ρ₁) (hρ₂ : ‖u₂Star‖ < ρ₂) :
    P.f (ergodicX x K) ≠ ⊤ ∧ P.g (ergodicY y K) ≠ ⊤ ∧
      (P.f (ergodicX x K)).toReal + (P.g (ergodicY y K)).toReal -
        ((P.f xStar).toReal + (P.g yStar).toReal) +
        β₁ * ρ₁ * ‖posPart (ergodicR1 P x y K)‖ + β₂ * ρ₂ * ‖ergodicR2 P x y K‖ ≤
        rateMSharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ₁0 : 0 ≤ ρ₁ := le_trans (norm_nonneg _) hρ₁.le
  have hρ₂0 : 0 ≤ ρ₂ := le_trans (norm_nonneg _) hρ₂.le
  let u₁Test := dualBallTestVec ρ₁ (posPart (ergodicR1 P x y K))
  let u₂Test := dualBallTestVec ρ₂ (ergodicR2 P x y K)
  have hu₁_nn : NonnegVec u₁Test := nonnegVec_dualBallTestVec hρ₁0 (nonnegVec_posPart _)
  obtain ⟨hfx, hgy, hvi⟩ :=
    ergodic_variational_ineq P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂ x s y u₁ u₂ htraj hkkt hK
      hu₁_nn u₂Test
  refine ⟨hfx, hgy, ?_⟩
  have hinner₁ : ⟪ergodicR1 P x y K, u₁Test⟫ = ρ₁ * ‖posPart (ergodicR1 P x y K)‖ := by
    dsimp only [u₁Test]
    rw [dualBallTestVec_def]
    split_ifs with hnorm
    · rw [hnorm, mul_zero]
      exact inner_zero_right _
    · rw [real_inner_smul_right, inner_posPart_self, sq, ← mul_assoc, div_mul_cancel₀ _ hnorm]
  have hinner₂ : ⟪ergodicR2 P x y K, u₂Test⟫ = ρ₂ * ‖ergodicR2 P x y K‖ := by
    dsimp only [u₂Test]
    exact inner_dualBallTestVec ρ₂ (ergodicR2 P x y K)
  have hM := alpha1_add_alpha2_add_rateC4Sharp_le_rateMSharp P.B P.C hβ₁.le hβ₂.le hγ₁0 hγ₂0
    y u₁ u₂ u₁Star u₂Star yStar
    (norm_dualBallTestVec_le hρ₁0 (posPart (ergodicR1 P x y K)))
    (norm_dualBallTestVec_le hρ₂0 (ergodicR2 P x y K))
  have hM_div : (alpha1 β₁ γ₁ (u₁ 1) u₁Test + alpha2 β₂ γ₂ (u₂ 1) u₂Test +
      rateC4Sharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar) / (K : ℝ) ≤
      rateMSharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ / (K : ℝ) :=
    div_le_div_of_nonneg_right hM hK_pos.le
  rw [hinner₁, hinner₂] at hvi
  linarith

/-- Theorem 3.4 (`main.tex:1296-1327`, part 1): ergodic `O(1/K)` convergence rate for primal
constraint violations `‖[r̄₁^K]_+‖ + ‖r̄₂^K‖` (with initial-step-inclusive `rateMSharp`). -/
theorem ergodic_constraint_rate {n₁ n₂ m₁ m₂ : ℕ}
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
    {K : ℕ} (hK : 1 ≤ K)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ‖u₁Star‖ < ρ₁) (hρ₂ : ‖u₂Star‖ < ρ₂) :
    ‖posPart (ergodicR1 P x y K)‖ + ‖ergodicR2 P x y K‖ ≤
      rateMSharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ /
        (min (β₁ * (ρ₁ - ‖u₁Star‖)) (β₂ * (ρ₂ - ‖u₂Star‖)) * (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hfx, hgy, hball⟩ := ergodic_ball_ineq P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
    x s y u₁ u₂ htraj hkkt hK hρ₁ hρ₂
  have hlow := kkt_obj_lower_bound P hβ₁.le hβ₂.le hkkt hfx hgy
  rw [← ergodicR1_def, ← ergodicR2_def] at hlow
  let dMin : ℝ := min (β₁ * (ρ₁ - ‖u₁Star‖)) (β₂ * (ρ₂ - ‖u₂Star‖))
  have hdMin_pos : 0 < dMin :=
    lt_min (mul_pos hβ₁ (sub_pos.mpr hρ₁)) (mul_pos hβ₂ (sub_pos.mpr hρ₂))
  have h1 : dMin * ‖posPart (ergodicR1 P x y K)‖ ≤
      (β₁ * (ρ₁ - ‖u₁Star‖)) * ‖posPart (ergodicR1 P x y K)‖ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  have h2 : dMin * ‖ergodicR2 P x y K‖ ≤
      (β₂ * (ρ₂ - ‖u₂Star‖)) * ‖ergodicR2 P x y K‖ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  have hcomb : dMin * (‖posPart (ergodicR1 P x y K)‖ + ‖ergodicR2 P x y K‖) ≤
      rateMSharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ / (K : ℝ) := by
    linarith
  rw [le_div_iff₀ (mul_pos hdMin_pos hK_pos)]
  have hmul := (le_div_iff₀ hK_pos).mp hcomb
  linarith

/-- Theorem 3.4 (`main.tex:1296-1327`, part 2): two-sided ergodic `O(1/K)` convergence rate for
the objective value gap `f(x̄^K) + g(ȳ^K) - (f(x*) + g(y*))` (with initial-step-inclusive
`rateMSharp`). -/
theorem ergodic_objective_rate {n₁ n₂ m₁ m₂ : ℕ}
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
    {K : ℕ} (hK : 1 ≤ K)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : ‖u₁Star‖ < ρ₁) (hρ₂ : ‖u₂Star‖ < ρ₂) :
    -(max (β₁ * ‖u₁Star‖) (β₂ * ‖u₂Star‖) /
        min (β₁ * (ρ₁ - ‖u₁Star‖)) (β₂ * (ρ₂ - ‖u₂Star‖))) *
      (rateMSharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ / (K : ℝ)) ≤
      (P.f (ergodicX x K)).toReal + (P.g (ergodicY y K)).toReal -
        ((P.f xStar).toReal + (P.g yStar).toReal) ∧
    (P.f (ergodicX x K)).toReal + (P.g (ergodicY y K)).toReal -
      ((P.f xStar).toReal + (P.g yStar).toReal) ≤
      rateMSharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ₁0 : 0 ≤ ρ₁ := le_trans (norm_nonneg _) hρ₁.le
  have hρ₂0 : 0 ≤ ρ₂ := le_trans (norm_nonneg _) hρ₂.le
  obtain ⟨hfx, hgy, hball⟩ := ergodic_ball_ineq P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
    x s y u₁ u₂ htraj hkkt hK hρ₁ hρ₂
  have hlow := kkt_obj_lower_bound P hβ₁.le hβ₂.le hkkt hfx hgy
  rw [← ergodicR1_def, ← ergodicR2_def] at hlow
  have hviol := ergodic_constraint_rate P hf hg hh hβ₁ hβ₂ hγ₁0 hγ₁ hγ₂0 hγ₂
    x s y u₁ u₂ htraj hkkt hK hρ₁ hρ₂
  let cMax : ℝ := max (β₁ * ‖u₁Star‖) (β₂ * ‖u₂Star‖)
  let dMin : ℝ := min (β₁ * (ρ₁ - ‖u₁Star‖)) (β₂ * (ρ₂ - ‖u₂Star‖))
  let M : ℝ := rateMSharp P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂
  have hcMax_nonneg : 0 ≤ cMax := le_max_of_le_left (by positivity)
  have hdMin_pos : 0 < dMin :=
    lt_min (mul_pos hβ₁ (sub_pos.mpr hρ₁)) (mul_pos hβ₂ (sub_pos.mpr hρ₂))
  have h1 : β₁ * ‖u₁Star‖ * ‖posPart (ergodicR1 P x y K)‖ ≤
      cMax * ‖posPart (ergodicR1 P x y K)‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h2 : β₂ * ‖u₂Star‖ * ‖ergodicR2 P x y K‖ ≤ cMax * ‖ergodicR2 P x y K‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hviol_mul : cMax * (‖posPart (ergodicR1 P x y K)‖ + ‖ergodicR2 P x y K‖) ≤
      (cMax / dMin) * (M / (K : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hviol hcMax_nonneg
    have hrearr : cMax * (M / (dMin * (K : ℝ))) = (cMax / dMin) * (M / (K : ℝ)) := by
      field_simp [hdMin_pos.ne', hK_pos.ne']
    rwa [hrearr] at hmul
  have hupper : (P.f (ergodicX x K)).toReal + (P.g (ergodicY y K)).toReal -
      ((P.f xStar).toReal + (P.g yStar).toReal) ≤ M / (K : ℝ) := by
    have hp1 : 0 ≤ β₁ * ρ₁ * ‖posPart (ergodicR1 P x y K)‖ := by positivity
    have hp2 : 0 ≤ β₂ * ρ₂ * ‖ergodicR2 P x y K‖ := by positivity
    linarith
  refine ⟨?_, hupper⟩
  change -(cMax / dMin) * (M / (K : ℝ)) ≤ _
  linarith

end ErgodicRate

/-! ### Concrete Non-Vacuity Witness on a Nonlinearly Constrained Two-Block Problem -/

section NonVacuityWitness

/-- Concrete `2 × 2` nonlinearly constrained convex optimization problem `(P)` with quadratic
objectives `f(x) = (1/2)‖x‖²`, `g(y) = (1/2)‖y‖²`, nonlinear quadratic inequality constraint
`‖x‖² - 1 ≤ y₀`, and affine coupling `x₀ + y₁ = 1`. -/
def witnessProblem : NLConstrainedConvexProblem 2 2 1 1 where
  f x := (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  g y := (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)
  h x := WithLp.toLp 2 (fun _ : Fin 1 ↦ ‖x‖ ^ 2 - 1)
  A := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.val = 0 then (1 : ℝ) else 0
  B := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.val = 0 then (1 : ℝ) else 0
  C := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j.val = 1 then (1 : ℝ) else 0
  d := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

/-- Primal `x* = (1/2, 0)` of the KKT point for `witnessProblem`. -/
def witnessXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j.val = 0 then (1 / 2 : ℝ) else 0)

/-- Primal `y* = (0, 1/2)` of the KKT point for `witnessProblem`. -/
def witnessYStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j.val = 1 then (1 / 2 : ℝ) else 0)

/-- Inequality multiplier `u₁* = (0)` of the KKT point for `witnessProblem`. -/
def witnessU₁Star : EuclideanSpace ℝ (Fin 1) := 0

/-- Equality multiplier `u₂* = (-1/2)` of the KKT point for `witnessProblem`. -/
def witnessU₂Star : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 / 2 : ℝ))

/-- Optimal slack `s* = (3/4)` of the KKT point for `witnessProblem`. -/
def witnessSStar : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 4 : ℝ))

private lemma witness_norm1_sq_eq (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_one]

private lemma witness_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [norm_sq_eq_sum, Fin.sum_univ_two]

private lemma witnessXStar_norm_sq : ‖witnessXStar‖ ^ 2 = 1 / 4 := by
  rw [witness_norm_sq_eq]
  simp [witnessXStar]
  norm_num

private lemma witnessYStar_norm_sq : ‖witnessYStar‖ ^ 2 = 1 / 4 := by
  rw [witness_norm_sq_eq]
  simp [witnessYStar]
  norm_num

private lemma half_norm_sq_convexOn (n : ℕ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖
      _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
    nlinarith [norm_nonneg (a • x + b • y)]
  have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2
        _ = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
            rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
    linarith
  nlinarith

/-- Joint non-vacuity witness: `witnessProblem` satisfies proper convexity of `f, g`, componentwise
convexity of `h`, KKT optimality at `(witnessXStar, witnessYStar, witnessU₁Star, witnessU₂Star)`
for `(β₁, β₂) = (1, 1)`, and admits a global NL-ADMM trajectory for `(γ₁, γ₂) = (1, 1)`. -/
theorem witnessProblem_nonvacuous :
    IsProperConvexEReal witnessProblem.f ∧
    IsProperConvexEReal witnessProblem.g ∧
    ComponentConvex witnessProblem.h ∧
    IsKKTPoint witnessProblem 1 1 witnessXStar witnessYStar witnessU₁Star witnessU₂Star ∧
    IsNLADMMTrajectory witnessProblem 1 1 1 1
      (fun _ ↦ witnessXStar) (fun _ ↦ witnessSStar) (fun _ ↦ witnessYStar)
      (fun _ ↦ witnessU₁Star) (fun _ ↦ witnessU₂Star) := by
  have hf : IsProperConvexEReal witnessProblem.f :=
    isProperConvexEReal_coe_of_convexOn (half_norm_sq_convexOn 2)
  have hg : IsProperConvexEReal witnessProblem.g :=
    isProperConvexEReal_coe_of_convexOn (half_norm_sq_convexOn 2)
  have hh : ComponentConvex witnessProblem.h := by
    intro j
    fin_cases j
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [witnessProblem, smul_eq_mul]
    have hconv := (half_norm_sq_convexOn 2).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hconv
    linarith
  have hkkt :
      IsKKTPoint witnessProblem 1 1 witnessXStar witnessYStar witnessU₁Star witnessU₂Star := by
    refine ⟨⟨witnessXStar, ?_, fun _ ↦ (2 : ℝ) • witnessXStar, fun j ↦ ?_, ?_⟩,
      ⟨witnessYStar, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · dsimp only [witnessProblem]
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro x'
      rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
      have hsq : 0 ≤ ‖x' - witnessXStar‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      linarith
    · fin_cases j
      dsimp only [witnessProblem]
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro x'
      rw [innerₗ_apply_apply, inner_sub_left, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hsq : 0 ≤ ‖x' - witnessXStar‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      linarith
    · ext j
      fin_cases j <;>
        simp [witnessProblem, witnessXStar, witnessU₁Star, witnessU₂Star, mulVecE_apply];
        norm_num
    · dsimp only [witnessProblem]
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro y'
      rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
      have hsq : 0 ≤ ‖y' - witnessYStar‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      linarith
    · ext j
      fin_cases j <;>
        simp [witnessProblem, witnessYStar, witnessU₁Star, witnessU₂Star, mulVecE_apply];
        norm_num
    · intro j
      fin_cases j
      simp only [witnessProblem, witnessYStar, mulVecE_apply, Fin.sum_univ_two, Matrix.of_apply]
      rw [witnessXStar_norm_sq]
      norm_num
    · ext j
      fin_cases j
      simp [witnessProblem, witnessXStar, witnessYStar, mulVecE_apply, Fin.sum_univ_two]
      norm_num
    · exact nonnegVec_zero 1
    · ext j
      fin_cases j
      simp [witnessU₁Star]
  have htraj : IsNLADMMTrajectory witnessProblem 1 1 1 1
      (fun _ ↦ witnessXStar) (fun _ ↦ witnessSStar) (fun _ ↦ witnessYStar)
      (fun _ ↦ witnessU₁Star) (fun _ ↦ witnessU₂Star) := by
    refine ⟨nonnegVec_zero 1, fun _ ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x _
      change xSubproblemObj witnessProblem 1 1 witnessYStar witnessU₁Star witnessU₂Star
          witnessXStar ≤
        xSubproblemObj witnessProblem 1 1 witnessYStar witnessU₁Star witnessU₂Star x
      rw [xSubproblemObj_def, xSubproblemObj_def]
      dsimp only [witnessProblem]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        witness_norm1_sq_eq, witness_norm1_sq_eq, witness_norm1_sq_eq, witness_norm1_sq_eq,
        witnessXStar_norm_sq, witness_norm_sq_eq]
      simp only [witnessXStar, witnessYStar, witnessU₁Star, witnessU₂Star, posPart_apply,
        mulVecE_apply, Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.zero_apply, Fin.isValue]
      have hpos_nonneg : 0 ≤ (max ((x 0) ^ 2 + (x 1) ^ 2 - 1) 0) ^ 2 := sq_nonneg _
      have hx1_nonneg : 0 ≤ (x 1) ^ 2 := sq_nonneg _
      have hx0_sq : 0 ≤ (x 0 - 1 / 2) ^ 2 := sq_nonneg _
      norm_num
      nlinarith
    · ext j
      fin_cases j
      simp only [witnessProblem, witnessYStar, witnessU₁Star, witnessSStar, posPart_apply,
        mulVecE_apply, Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.zero_apply]
      rw [witnessXStar_norm_sq]
      norm_num
    · intro y _
      change ySubproblemObj witnessProblem 1 1 witnessXStar witnessSStar witnessU₁Star witnessU₂Star
          witnessYStar ≤
        ySubproblemObj witnessProblem 1 1 witnessXStar witnessSStar witnessU₁Star witnessU₂Star y
      rw [ySubproblemObj_def, ySubproblemObj_def]
      dsimp only [witnessProblem]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        witness_norm1_sq_eq, witness_norm1_sq_eq, witness_norm1_sq_eq, witness_norm1_sq_eq,
        witnessXStar_norm_sq, witnessYStar_norm_sq, witness_norm_sq_eq]
      simp only [witnessXStar, witnessYStar, witnessSStar, witnessU₁Star, witnessU₂Star,
        mulVecE_apply, Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.zero_apply, Fin.isValue]
      have hy0_sq : 0 ≤ (y 0) ^ 2 := sq_nonneg _
      have hy0_pen : 0 ≤ (-3 / 4 + 3 / 4 - y 0 + 0) ^ 2 := sq_nonneg _
      have hy1_sq : 0 ≤ (y 1 - 1 / 2) ^ 2 := sq_nonneg _
      norm_num
      nlinarith
    · ext j
      fin_cases j
      simp only [witnessProblem, witnessSStar, witnessYStar, witnessU₁Star, mulVecE_apply,
        Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.zero_apply, smul_eq_mul]
      rw [witnessXStar_norm_sq]
      norm_num
    · ext j
      fin_cases j
      simp only [witnessProblem, witnessXStar, witnessYStar, witnessU₂Star, mulVecE_apply,
        Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      norm_num
  exact ⟨hf, hg, hh, hkkt, htraj⟩

end NonVacuityWitness

/-! ### Counterexample to Literal `c₄` / `rateM` in Theorem 3.4 -/

section LiteralRateCounterexample

private def counterProblem : NLConstrainedConvexProblem 1 1 1 1 where
  f x := ((|x 0| : ℝ) : EReal)
  g _ := (0 : EReal)
  h _ := 0
  A := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  B := (0 : Matrix (Fin 1) (Fin 1) ℝ)
  C := (-1 : Matrix (Fin 1) (Fin 1) ℝ)
  d := 0

private lemma counter_mulVecE_one (x : EuclideanSpace ℝ (Fin 1)) :
    mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ) x = x := by ext i; fin_cases i; simp [mulVecE_apply]

private lemma counter_mulVecE_neg_one (y : EuclideanSpace ℝ (Fin 1)) :
    mulVecE (-1 : Matrix (Fin 1) (Fin 1) ℝ) y = -y := by ext i; fin_cases i; simp [mulVecE_apply]

private lemma counter_norm1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  have hsq : ‖v‖ ^ 2 = |v 0| ^ 2 := by rw [witness_norm1_sq_eq, sq_abs]
  nlinarith [norm_nonneg v, abs_nonneg (v 0)]

private def shrinkUnit (a : ℝ) : ℝ := max (a - 1) 0 - max (-a - 1) 0

private lemma shrinkUnit_min (a x : ℝ) :
    |shrinkUnit a| + (1 / 2 : ℝ) * (shrinkUnit a - a) ^ 2 ≤
      |x| + (1 / 2 : ℝ) * (x - a) ^ 2 := by
  dsimp only [shrinkUnit]
  rcases le_total a 1 with ha1 | ha1
  · rcases le_total a (-1) with ha_neg1 | ha_neg1
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
        show 0 - (-a - 1) = a + 1 by ring, abs_of_nonpos (by linarith)]
      linarith [neg_le_abs x, sq_nonneg (x - (a + 1))]
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero, abs_zero]
      rcases le_total x 0 with hx | hx
      · rw [abs_of_nonpos hx]
        linarith [mul_nonneg (by linarith : 0 ≤ 1 + a) (by linarith : 0 ≤ -x), sq_nonneg x]
      · rw [abs_of_nonneg hx]
        linarith [mul_nonneg (by linarith : 0 ≤ 1 - a) hx, sq_nonneg x]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero,
      abs_of_nonneg (by linarith)]
    linarith [le_abs_self x, sq_nonneg (x - (a - 1))]

private def counterU₂ (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ 5 * (-1 / 5 : ℝ) ^ k)

private def counterY : ℕ → EuclideanSpace ℝ (Fin 1) :=
  Nat.rec 0 fun k yk ↦
    WithLp.toLp 2 (fun _ ↦ shrinkUnit (yk 0 - counterU₂ k 0) + counterU₂ k 0)

private def counterX : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => 0
  | k + 1 => WithLp.toLp 2 (fun _ ↦ shrinkUnit (counterY k 0 - counterU₂ k 0))

private lemma counter_gamma_lt : (6 / 5 : ℝ) < goldenRatioUpper := by
  rw [goldenRatioUpper_def]
  have hsq : (7 / 5 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  linarith [show (7 / 5 : ℝ) < Real.sqrt 5 by nlinarith [Real.sqrt_nonneg 5]]

private lemma counterProblem_convex :
    IsProperConvexEReal counterProblem.f ∧ IsProperConvexEReal counterProblem.g ∧
      ComponentConvex counterProblem.h := by
  refine ⟨isProperConvexEReal_coe_of_convexOn ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩,
    isProperConvexEReal_coe_of_convexOn ⟨convex_univ, fun _ _ _ _ _ _ _ _ ↦ by simp⟩,
    fun j ↦ ⟨convex_univ, fun _ _ _ _ _ _ _ _ ↦ by simp [counterProblem]⟩⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private lemma counterProblem_kkt : IsKKTPoint counterProblem 1 1 0 0 0 0 := by
  refine ⟨⟨0, ?_, fun _ ↦ 0, fun j ↦ ?_, ?_⟩, ⟨0, ?_, ?_⟩, ?_, ?_, nonnegVec_zero 1, ?_⟩
  · dsimp only [counterProblem]; rw [TauCeti.mem_subdifferential_coe_iff]; exact fun _ ↦ by simp
  · fin_cases j; dsimp only [counterProblem]
    rw [TauCeti.mem_subdifferential_coe_iff]; exact fun _ ↦ by simp
  · simp [counterProblem]
  · change 0 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun _ ↦ ((0 : ℝ) : EReal)) 0
    rw [TauCeti.mem_subdifferential_coe_iff]; exact fun _ ↦ by simp
  · simp [counterProblem]
  · intro j; fin_cases j; simp [counterProblem]
  · simp [counterProblem]
  · ext j; fin_cases j; simp [counterProblem]

private lemma counterProblem_traj :
    IsNLADMMTrajectory counterProblem 1 1 (6 / 5) (6 / 5)
      counterX (fun _ ↦ 0) counterY (fun _ ↦ 0) counterU₂ := by
  refine ⟨nonnegVec_zero 1, fun k ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x _
    change xSubproblemObj counterProblem 1 1 (counterY k) 0 (counterU₂ k) (counterX (k + 1)) ≤
      xSubproblemObj counterProblem 1 1 (counterY k) 0 (counterU₂ k) x
    rw [xSubproblemObj_def, xSubproblemObj_def]; dsimp only [counterProblem]
    simp only [mulVecE_zero_mat, sub_zero, add_zero, posPart_of_nonneg (nonnegVec_zero 1),
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
      counter_mulVecE_one, counter_mulVecE_neg_one]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      witness_norm1_sq_eq, witness_norm1_sq_eq]
    simp only [PiLp.add_apply, PiLp.neg_apply]
    have hmin := shrinkUnit_min (counterY k 0 - counterU₂ k 0) (x 0)
    have hcx : counterX (k + 1) 0 = shrinkUnit (counterY k 0 - counterU₂ k 0) := rfl
    have hsq (z : ℝ) : (z + -(counterY k 0) + counterU₂ k 0) ^ 2 =
        (z - (counterY k 0 - counterU₂ k 0)) ^ 2 := by ring
    rw [← hcx] at hmin; rw [hsq (counterX (k + 1) 0), hsq (x 0)]; linarith
  · ext j; fin_cases j; simp [counterProblem]
  · intro y _
    change ySubproblemObj counterProblem 1 1 (counterX (k + 1)) 0 0 (counterU₂ k)
        (counterY (k + 1)) ≤
      ySubproblemObj counterProblem 1 1 (counterX (k + 1)) 0 0 (counterU₂ k) y
    rw [ySubproblemObj_def, ySubproblemObj_def]; dsimp only [counterProblem]
    simp only [mulVecE_zero_mat, add_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add, counter_mulVecE_one,
      counter_mulVecE_neg_one]
    rw [EReal.coe_le_coe_iff, witness_norm1_sq_eq, witness_norm1_sq_eq]
    simp only [PiLp.add_apply, PiLp.neg_apply]
    have hcy : counterY (k + 1) 0 = counterX (k + 1) 0 + counterU₂ k 0 := rfl
    rw [hcy, show counterX (k + 1) 0 + -(counterX (k + 1) 0 + counterU₂ k 0) +
      counterU₂ k 0 = 0 by ring]
    norm_num; positivity
  · ext j; fin_cases j; simp [counterProblem]
  · ext j; obtain rfl := Fin.eq_zero j
    simp only [counterProblem, counter_mulVecE_one, counter_mulVecE_neg_one, sub_zero,
      PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show counterY (k + 1) 0 = counterX (k + 1) 0 + counterU₂ k 0 from rfl,
      show counterU₂ k 0 = 5 * (-1 / 5 : ℝ) ^ k from rfl,
      show counterU₂ (k + 1) 0 = 5 * (-1 / 5 : ℝ) ^ (k + 1) from rfl, pow_succ]
    ring

/-- Counterexample showing that the literal `c₄` / `rateM` formula in `main.tex:1309-1310,
1321, 1325` of `arXiv:2601.06977v2` (omitting `c₁ (‖u₁¹ - u₁⁰‖² + ‖u₂¹ - u₂⁰‖²)`) fails the
ergodic objective upper bound under all standing and local hypotheses of Theorem 3.4. -/
theorem rateM_literal_counterexample :
    ∃ (n₁ n₂ m₁ m₂ : ℕ) (P : NLConstrainedConvexProblem n₁ n₂ m₁ m₂)
      (β₁ β₂ γ₁ γ₂ : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin n₁)) (s : ℕ → EuclideanSpace ℝ (Fin m₁))
      (y : ℕ → EuclideanSpace ℝ (Fin n₂)) (u₁ : ℕ → EuclideanSpace ℝ (Fin m₁))
      (u₂ : ℕ → EuclideanSpace ℝ (Fin m₂))
      (xStar : EuclideanSpace ℝ (Fin n₁)) (yStar : EuclideanSpace ℝ (Fin n₂))
      (u₁Star : EuclideanSpace ℝ (Fin m₁)) (u₂Star : EuclideanSpace ℝ (Fin m₂))
      (K : ℕ) (ρ₁ ρ₂ : ℝ),
      IsProperConvexEReal P.f ∧
      IsProperConvexEReal P.g ∧
      ComponentConvex P.h ∧
      0 < β₁ ∧ 0 < β₂ ∧
      0 < γ₁ ∧ γ₁ < goldenRatioUpper ∧
      0 < γ₂ ∧ γ₂ < goldenRatioUpper ∧
      IsNLADMMTrajectory P β₁ β₂ γ₁ γ₂ x s y u₁ u₂ ∧
      IsKKTPoint P β₁ β₂ xStar yStar u₁Star u₂Star ∧
      1 ≤ K ∧ ‖u₁Star‖ < ρ₁ ∧ ‖u₂Star‖ < ρ₂ ∧
      rateM P.B P.C β₁ β₂ γ₁ γ₂ y u₁ u₂ u₁Star u₂Star yStar ρ₁ ρ₂ / (K : ℝ) <
        (P.f (ergodicX x K)).toReal + (P.g (ergodicY y K)).toReal -
          ((P.f xStar).toReal + (P.g yStar).toReal) := by
  refine ⟨1, 1, 1, 1, counterProblem, 1, 1, 6 / 5, 6 / 5,
    counterX, fun _ ↦ 0, counterY, fun _ ↦ 0, counterU₂,
    0, 0, 0, 0, 1, 1 / 1000, 1 / 1000,
    counterProblem_convex.1, counterProblem_convex.2.1, counterProblem_convex.2.2,
    by norm_num, by norm_num, by norm_num, counter_gamma_lt, by norm_num, counter_gamma_lt,
    counterProblem_traj, counterProblem_kkt, le_rfl, by norm_num, by norm_num, ?_⟩
  have hu2_0 : counterU₂ 0 0 = 5 := by simp [counterU₂]
  have hu2_1 : counterU₂ 1 0 = -1 := by simp [counterU₂]; norm_num
  have hy_1 : counterY 1 0 = 1 := by
    change shrinkUnit (0 - counterU₂ 0 0) + counterU₂ 0 0 = 1
    rw [hu2_0]; dsimp only [shrinkUnit]; norm_num
  have hx_2 : counterX 2 0 = 1 := by
    change shrinkUnit (counterY 1 0 - counterU₂ 1 0) = 1
    rw [hy_1, hu2_1]; dsimp only [shrinkUnit]; norm_num
  have hobj : (counterProblem.f (ergodicX counterX 1)).toReal +
      (counterProblem.g (ergodicY counterY 1)).toReal -
      ((counterProblem.f 0).toReal + (counterProblem.g 0).toReal) = 1 := by
    rw [ergodicX_def, ergodicY_def]; dsimp only [counterProblem]; simp [hx_2]
  have hu2_norm : ‖counterU₂ 1‖ = 1 := by rw [counter_norm1, hu2_1]; norm_num
  have hu2_step_sq : ‖counterU₂ 1 - counterU₂ 0‖ ^ 2 = 36 := by
    rw [witness_norm1_sq_eq, PiLp.sub_apply, hu2_1, hu2_0]; norm_num
  have hC1 : ‖-(mulVecE (-1 : Matrix (Fin 1) (Fin 1) ℝ) (counterY 1))‖ ^ 2 = 1 := by
    rw [counter_mulVecE_neg_one, neg_neg, witness_norm1_sq_eq, hy_1]; norm_num
  have hc1 : rateC1 1 1 (6 / 5) (6 / 5) = 1 / 72 := by rw [rateC1_def]; norm_num
  have hc2 : rateC2 1 1 (6 / 5) (6 / 5) = 19 / 72 := by rw [rateC2_def]; norm_num
  have hV1 : lyapunovV counterProblem.B counterProblem.C 1 1 (6 / 5) (6 / 5)
      counterY (fun _ ↦ 0) counterU₂ 0 0 0 1 = 11 / 12 := by
    rw [lyapunovV_def]; dsimp only [counterProblem]
    simp only [mulVecE_zero_vec, mulVecE_zero_mat, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
    rw [hu2_norm, hC1]; norm_num
  have hc3 : rateC3 counterProblem.B counterProblem.C 1 1 (6 / 5) (6 / 5)
      counterY (fun _ ↦ 0) counterU₂ 0 0 0 = 102 / 19 := by
    rw [rateC3_def, hV1, hc1, hc2, hu2_step_sq]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    norm_num
  have hc4 : rateC4 counterProblem.B counterProblem.C 1 1 (6 / 5) (6 / 5)
      counterY (fun _ ↦ 0) counterU₂ 0 0 0 = 131 / 228 := by
    rw [rateC4_def, hc1, hc3]; dsimp only [counterProblem]
    simp only [mulVecE_zero_vec, mulVecE_zero_mat, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
    rw [hC1]; norm_num
  rw [hobj, rateM_def, hc4, hu2_norm]
  simp only [norm_zero, zero_add, Nat.cast_one]
  norm_num

end LiteralRateCounterexample

end Papers.arxiv_2601_06977
