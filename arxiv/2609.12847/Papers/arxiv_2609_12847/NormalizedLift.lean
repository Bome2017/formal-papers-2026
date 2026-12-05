module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12847.Basic
public import Papers.arxiv_2609_12847.BoundaryHardy
public import Papers.arxiv_2609_12847.HardyMajorization
public import Papers.arxiv_2609_12847.OuterFactor

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Normalized Holomorphic Spinor Lift (Existence)

Construction of the normalized holomorphic spinor lift $Y \in A^\infty(\mathbb{D}; \mathbb{C}^2)$
solving $\det(Y', Y) = 1$ and $|Y|^2 / 2 = e^{-u}$ on $\overline{\mathbb{D}}$ for Jingbo Dou,
Yunyun Hu, and Keqing Peng, *Classification of solutions to the Liouville equation with a nonlinear
Robin boundary condition on the unit disk* (`arXiv:2609.12847`).

## Main declarations

- `Papers.arxiv_2609_12847.odeSeriesCoeff`, `Papers.arxiv_2609_12847.odeSeriesFun`,
  `Papers.arxiv_2609_12847.odeSeriesFun_def`, `Papers.arxiv_2609_12847.odeSeriesFun_isAInfty`,
  `Papers.arxiv_2609_12847.holo_ode_unique_expansion`,
  `Papers.arxiv_2609_12847.wronskianDet_fundamentalSystem`: power-series fundamental system,
  uniqueness, and unit-Wronskian identity for the complex linear ODE $y'' + \phi y = 0$ on
  $\mathbb{D}$ when $\phi \in A^\infty(\mathbb{D})$.
- `Papers.arxiv_2609_12847.isAInfty_matrix_mulVec`,
  `Papers.arxiv_2609_12847.deriv_matrix_mulVec`: matrix action regularity and differentiation on
  two-component spinors.
- `Papers.arxiv_2609_12847.dZ_const_mul_of_mem_ball`,
  `Papers.arxiv_2609_12847.dZ_add_of_mem_ball`,
  `Papers.arxiv_2609_12847.dZBar_add_of_mem_ball`, `Papers.arxiv_2609_12847.dZ_mul_ball`,
  `Papers.arxiv_2609_12847.dZBar_mul_ball`,
  `Papers.arxiv_2609_12847.dZBar_star_of_mem_ball`,
  `Papers.arxiv_2609_12847.dZ_star_of_mem_ball`,
  `Papers.arxiv_2609_12847.dZ_holo_eq_deriv`, `Papers.arxiv_2609_12847.dZBar_holo_eq_zero`:
  interior Wirtinger calculus rules on the open unit disk.
- `Papers.arxiv_2609_12847.exists_normalized_lift`: existence of a normalized holomorphic lift
  $Y \in A^\infty(\mathbb{D}; \mathbb{C}^2)$ satisfying $\det(Y', Y) = 1$ in $\mathbb{D}$ and
  $|Y|^2 / 2 = e^{-u}$ on $\overline{\mathbb{D}}$ for every smooth Liouville--Robin solution $u$.
- `Papers.arxiv_2609_12847.radialDeriv_vecNormSq_of_lift`,
  `Papers.arxiv_2609_12847.projCoeff_eq_neg_projPotential`: boundary Robin identity for $|Y|^2$
  and projective coefficient identity $\det(Y', Y'') = -\phi$ on $\overline{\mathbb{D}}$.

## Source correspondence

- Proposition 2.2:
  `Papers.arxiv_2609_12847.exists_normalized_lift`,
  `Papers.arxiv_2609_12847.radialDeriv_vecNormSq_of_lift`.
- Section 2.1:
  `Papers.arxiv_2609_12847.projCoeff_eq_neg_projPotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Laplacian Matrix MatrixOrder

namespace Papers.arxiv_2609_12847

private lemma closedBall_mem_nhds_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
  Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall

private lemma eqOn_closedBall_of_eqOn_ball {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℂ → E} (hf : ContinuousOn f (Metric.closedBall (0 : ℂ) 1))
    (hg : ContinuousOn g (Metric.closedBall (0 : ℂ) 1))
    (hball : Set.EqOn f g (Metric.ball (0 : ℂ) 1)) :
    Set.EqOn f g (Metric.closedBall (0 : ℂ) 1) := by
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
  exact hball.of_subset_closure hf hg Metric.ball_subset_closedBall hsub

private lemma differentiableAt_star {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ (fun w ↦ star (g w)) z :=
  Complex.conjCLE.differentiableAt.comp z hg

private lemma dZ_congr_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h : f =ᶠ[𝓝 z] g) : dZ f z = dZ g z := by
  rw [dZ_eq_wirtingerDeriv_of_mem_ball hz, h.wirtingerDeriv_eq,
    ← dZ_eq_wirtingerDeriv_of_mem_ball hz]

private lemma dZBar_congr_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (h : f =ᶠ[𝓝 z] g) : dZBar f z = dZBar g z := by
  rw [dZBar_eq_conjWirtingerDeriv_of_mem_ball hz, h.conjWirtingerDeriv_eq,
    ← dZBar_eq_conjWirtingerDeriv_of_mem_ball hz]

private lemma iteratedDeriv_two (g : ℂ → ℂ) (w : ℂ) :
    iteratedDeriv 2 g w = deriv (deriv g) w := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-! ### 1. Power-series solver for `y'' + ϕ y = 0` in `A^∞(𝔻)` -/

/-- Recursive Taylor coefficients of the power-series solution to the complex second-order ODE
`y'' + ϕ y = 0` with initial values `y(0) = c₀` and `y'(0) = c₁`. -/
def odeSeriesCoeff (ϕ : ℂ → ℂ) (c₀ c₁ : ℂ) : ℕ → ℂ
  | 0 => c₀
  | 1 => c₁
  | n + 2 => -(((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ))⁻¹ *
      ∑ k : Fin (n + 1), taylorCoeff ϕ (n - k.1) * odeSeriesCoeff ϕ c₀ c₁ k.1
termination_by n => n
decreasing_by
  omega

private lemma odeSeriesCoeff_zero (ϕ : ℂ → ℂ) (c₀ c₁ : ℂ) :
    odeSeriesCoeff ϕ c₀ c₁ 0 = c₀ := by rw [odeSeriesCoeff]

private lemma odeSeriesCoeff_one (ϕ : ℂ → ℂ) (c₀ c₁ : ℂ) :
    odeSeriesCoeff ϕ c₀ c₁ 1 = c₁ := by rw [odeSeriesCoeff]

private lemma odeSeriesCoeff_succ_succ (ϕ : ℂ → ℂ) (c₀ c₁ : ℂ) (n : ℕ) :
    odeSeriesCoeff ϕ c₀ c₁ (n + 2) =
      -(((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ))⁻¹ *
        ∑ k ∈ Finset.range (n + 1), taylorCoeff ϕ (n - k) * odeSeriesCoeff ϕ c₀ c₁ k := by
  rw [odeSeriesCoeff, Fin.sum_univ_eq_sum_range (fun k ↦ taylorCoeff ϕ (n - k) *
    odeSeriesCoeff ϕ c₀ c₁ k) (n + 1)]

private lemma summable_norm_taylorCoeff_of_isAInfty {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ) :
    Summable fun n : ℕ ↦ ‖taylorCoeff ϕ n‖ := by
  obtain ⟨C, hC⟩ := exists_pow_mul_norm_taylorCoeff_le hϕ.differentiableOn hϕ.contDiffOn 2
  rw [← summable_nat_add_iff 1]
  have hp : Summable fun m : ℕ ↦ C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hp
  set n := m + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
  calc ‖taylorCoeff ϕ n‖
      = ((n : ℝ) ^ 2 * ‖taylorCoeff ϕ n‖) * (1 / (n : ℝ) ^ 2) := by field_simp
    _ ≤ C * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (hC n) (by positivity)

private lemma odeSeriesCoeff_bounded {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ) (c₀ c₁ : ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖odeSeriesCoeff ϕ c₀ c₁ n‖ ≤ B := by
  have hsum_ϕ := summable_norm_taylorCoeff_of_isAInfty hϕ
  set M : ℝ := ∑' n : ℕ, ‖taylorCoeff ϕ n‖
  set N₀ : ℕ := Nat.ceil M
  let s : Finset ℕ := Finset.range (N₀ + 2)
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set B : ℝ := max 1 (s.sup' hs_ne fun k ↦ ‖odeSeriesCoeff ϕ c₀ c₁ k‖)
  refine ⟨B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn_lt : n < N₀ + 2
    · exact (Finset.le_sup' (fun k ↦ ‖odeSeriesCoeff ϕ c₀ c₁ k‖)
        (Finset.mem_range.mpr hn_lt)).trans (le_max_right _ _)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm_ge : N₀ ≤ m := by omega
      rw [odeSeriesCoeff_succ_succ, norm_mul, norm_neg, norm_inv, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast]
      have hsum_le :
          ‖∑ k ∈ Finset.range (m + 1), taylorCoeff ϕ (m - k) * odeSeriesCoeff ϕ c₀ c₁ k‖ ≤
            M * B := by
        calc
          ‖∑ k ∈ Finset.range (m + 1), taylorCoeff ϕ (m - k) * odeSeriesCoeff ϕ c₀ c₁ k‖
            ≤ ∑ k ∈ Finset.range (m + 1),
                ‖taylorCoeff ϕ (m - k) * odeSeriesCoeff ϕ c₀ c₁ k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range (m + 1), ‖taylorCoeff ϕ (m - k)‖ * B := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (ih k (by have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
          _ = (∑ k ∈ Finset.range (m + 1), ‖taylorCoeff ϕ (m - k)‖) * B := by rw [Finset.sum_mul]
          _ = (∑ j ∈ Finset.range (m + 1), ‖taylorCoeff ϕ j‖) * B := by
              congr 1; simpa using Finset.sum_range_reflect (fun j ↦ ‖taylorCoeff ϕ j‖) (m + 1)
          _ ≤ M * B := by
              gcongr; exact hsum_ϕ.sum_le_tsum (Finset.range (m + 1)) (fun _ _ ↦ norm_nonneg _)
      have hden_ge : M ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        have hceil : M ≤ (N₀ : ℝ) := Nat.le_ceil M
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
        have hN0 : (N₀ : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show N₀ ≤ m + 2 by omega)
        nlinarith
      have hden_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      calc
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ *
            ‖∑ k ∈ Finset.range (m + 1), taylorCoeff ϕ (m - k) * odeSeriesCoeff ϕ c₀ c₁ k‖
          ≤ (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ * (M * B) := by gcongr
        _ ≤ (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ *
              ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * B) := by gcongr
        _ = B := inv_mul_cancel_left₀ hden_pos.ne' B

private lemma odeSeriesCoeff_pow_le {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ) (c₀ c₁ : ℂ) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, (n : ℝ) ^ k * ‖odeSeriesCoeff ϕ c₀ c₁ n‖ ≤ D := by
  have hsum_ϕ := summable_norm_taylorCoeff_of_isAInfty hϕ
  set M : ℝ := ∑' n : ℕ, ‖taylorCoeff ϕ n‖
  obtain ⟨B, hB_pos, hB⟩ := odeSeriesCoeff_bounded hϕ c₀ c₁
  induction k with
  | zero => exact ⟨B, hB_pos, fun n ↦ by simpa using hB n⟩
  | succ k ih =>
    obtain ⟨Dk, hDk_pos, hDk⟩ := ih
    obtain ⟨Ck, hCk⟩ := exists_pow_mul_norm_taylorCoeff_le hϕ.differentiableOn hϕ.contDiffOn k
    set Ck' : ℝ := max Ck 1
    let stepBound : ℝ := (3 : ℝ) ^ k * ((2 : ℝ) ^ k * (Ck' * B + Dk * M))
    let D : ℝ := max (max 1 ‖odeSeriesCoeff ϕ c₀ c₁ 1‖)
      (max ((2 : ℝ) ^ (k + 1) * ‖odeSeriesCoeff ϕ c₀ c₁ 2‖) stepBound)
    have hD_pos : 0 < D :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_left _ _)
    refine ⟨D, hD_pos, fun n ↦ ?_⟩
    match n with
    | 0 => simp [hD_pos.le]
    | 1 =>
      simp only [Nat.cast_one, one_pow, one_mul]
      exact (le_max_right _ _).trans (le_max_left _ _)
    | 2 => exact (le_max_left _ _).trans (le_max_right _ _)
    | r + 3 =>
      set m : ℕ := r + 1
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (m : ℝ) ^ k * (‖taylorCoeff ϕ (m - j)‖ * ‖odeSeriesCoeff ϕ c₀ c₁ j‖) ≤
            (2 : ℝ) ^ k * (Ck' * B + Dk * M) := by
        intro j hj
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hhalf : m ≤ 2 * j
        · have hpow_le : (m : ℝ) ^ k ≤ (2 : ℝ) ^ k * (j : ℝ) ^ k := by
            rw [← mul_pow]; gcongr; exact_mod_cast hhalf
          have hϕj : ‖taylorCoeff ϕ (m - j)‖ ≤ M :=
            hsum_ϕ.le_tsum (m - j) fun _ _ ↦ norm_nonneg _
          have h1 : (m : ℝ) ^ k * ‖odeSeriesCoeff ϕ c₀ c₁ j‖ ≤ (2 : ℝ) ^ k * Dk := by
            calc (m : ℝ) ^ k * ‖odeSeriesCoeff ϕ c₀ c₁ j‖
                ≤ ((2 : ℝ) ^ k * (j : ℝ) ^ k) * ‖odeSeriesCoeff ϕ c₀ c₁ j‖ := by gcongr
              _ = (2 : ℝ) ^ k * ((j : ℝ) ^ k * ‖odeSeriesCoeff ϕ c₀ c₁ j‖) := by ring
              _ ≤ (2 : ℝ) ^ k * Dk := by gcongr; exact hDk j
          calc
            (m : ℝ) ^ k * (‖taylorCoeff ϕ (m - j)‖ * ‖odeSeriesCoeff ϕ c₀ c₁ j‖)
              = ((m : ℝ) ^ k * ‖odeSeriesCoeff ϕ c₀ c₁ j‖) * ‖taylorCoeff ϕ (m - j)‖ := by ring
            _ ≤ ((2 : ℝ) ^ k * Dk) * M := mul_le_mul h1 hϕj (norm_nonneg _) (by positivity)
            _ ≤ (2 : ℝ) ^ k * (Ck' * B + Dk * M) := by
                have : 0 ≤ (2 : ℝ) ^ k * (Ck' * B) := by positivity
                linarith
        · have hpow_le : (m : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((m - j : ℕ) : ℝ) ^ k := by
            rw [← mul_pow]; gcongr; exact_mod_cast (show m ≤ 2 * (m - j) by omega)
          have h1 : (m : ℝ) ^ k * ‖taylorCoeff ϕ (m - j)‖ ≤ (2 : ℝ) ^ k * Ck' := by
            calc (m : ℝ) ^ k * ‖taylorCoeff ϕ (m - j)‖
                ≤ ((2 : ℝ) ^ k * ((m - j : ℕ) : ℝ) ^ k) * ‖taylorCoeff ϕ (m - j)‖ := by gcongr
              _ = (2 : ℝ) ^ k * (((m - j : ℕ) : ℝ) ^ k * ‖taylorCoeff ϕ (m - j)‖) := by ring
              _ ≤ (2 : ℝ) ^ k * Ck' := by gcongr; exact (hCk (m - j)).trans (le_max_left _ _)
          calc
            (m : ℝ) ^ k * (‖taylorCoeff ϕ (m - j)‖ * ‖odeSeriesCoeff ϕ c₀ c₁ j‖)
              = ((m : ℝ) ^ k * ‖taylorCoeff ϕ (m - j)‖) * ‖odeSeriesCoeff ϕ c₀ c₁ j‖ := by ring
            _ ≤ ((2 : ℝ) ^ k * Ck') * B := mul_le_mul h1 (hB j) (norm_nonneg _) (by positivity)
            _ ≤ (2 : ℝ) ^ k * (Ck' * B + Dk * M) := by
                have : 0 ≤ (2 : ℝ) ^ k * (Dk * M) := by positivity
                linarith
      have hcoeff_bound :
          ((m + 2 : ℕ) : ℝ) * (m : ℝ) ^ k * ‖odeSeriesCoeff ϕ c₀ c₁ (m + 2)‖ ≤
            (2 : ℝ) ^ k * (Ck' * B + Dk * M) := by
        rw [odeSeriesCoeff_succ_succ, norm_mul, norm_neg, norm_inv, norm_mul,
          Complex.norm_natCast, Complex.norm_natCast]
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hsum_bound :
            (m : ℝ) ^ k *
              ‖∑ j ∈ Finset.range (m + 1), taylorCoeff ϕ (m - j) * odeSeriesCoeff ϕ c₀ c₁ j‖ ≤
              ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (Ck' * B + Dk * M)) := by
          calc
            (m : ℝ) ^ k *
                ‖∑ j ∈ Finset.range (m + 1), taylorCoeff ϕ (m - j) * odeSeriesCoeff ϕ c₀ c₁ j‖
              ≤ (m : ℝ) ^ k * ∑ j ∈ Finset.range (m + 1),
                  ‖taylorCoeff ϕ (m - j)‖ * ‖odeSeriesCoeff ϕ c₀ c₁ j‖ := by
                gcongr; refine (norm_sum_le _ _).trans_eq ?_; simp_rw [norm_mul]
            _ = ∑ j ∈ Finset.range (m + 1),
                  (m : ℝ) ^ k * (‖taylorCoeff ϕ (m - j)‖ * ‖odeSeriesCoeff ϕ c₀ c₁ j‖) := by
                rw [Finset.mul_sum]
            _ ≤ ∑ _j ∈ Finset.range (m + 1), (2 : ℝ) ^ k * (Ck' * B + Dk * M) :=
                Finset.sum_le_sum hterm
            _ = ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (Ck' * B + Dk * M)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        calc
          ((m + 2 : ℕ) : ℝ) * (m : ℝ) ^ k *
              ((((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ *
                ‖∑ j ∈ Finset.range (m + 1), taylorCoeff ϕ (m - j) * odeSeriesCoeff ϕ c₀ c₁ j‖)
            = (((m + 1 : ℕ) : ℝ))⁻¹ *
                ((m : ℝ) ^ k *
                  ‖∑ j ∈ Finset.range (m + 1), taylorCoeff ϕ (m - j) * odeSeriesCoeff ϕ c₀ c₁ j‖)
              := by field_simp [hm2_pos.ne', hm1_pos.ne']
          _ ≤ (((m + 1 : ℕ) : ℝ))⁻¹ *
                (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k * (Ck' * B + Dk * M))) := by gcongr
          _ = (2 : ℝ) ^ k * (Ck' * B + Dk * M) := inv_mul_cancel_left₀ hm1_pos.ne' _
      have hm2_le_3m : ((m + 2 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
        exact_mod_cast (show m + 2 ≤ 3 * m by omega)
      calc
        ((r + 3 : ℕ) : ℝ) ^ (k + 1) * ‖odeSeriesCoeff ϕ c₀ c₁ (r + 3)‖
          = ((m + 2 : ℕ) : ℝ) ^ k * (((m + 2 : ℕ) : ℝ) * ‖odeSeriesCoeff ϕ c₀ c₁ (m + 2)‖) := by
            rw [show r + 3 = m + 2 by omega, pow_succ']; ring
        _ ≤ (3 * (m : ℝ)) ^ k * (((m + 2 : ℕ) : ℝ) * ‖odeSeriesCoeff ϕ c₀ c₁ (m + 2)‖) := by
            gcongr
        _ = (3 : ℝ) ^ k * (((m + 2 : ℕ) : ℝ) * (m : ℝ) ^ k * ‖odeSeriesCoeff ϕ c₀ c₁ (m + 2)‖) := by
            rw [mul_pow]; ring
        _ ≤ stepBound := by dsimp only [stepBound]; gcongr
        _ ≤ D := (le_max_right _ _).trans (le_max_right _ _)

private lemma odeSeriesCoeff_rapidDecay {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ) (c₀ c₁ : ℂ) :
    RapidDecay (odeSeriesCoeff ϕ c₀ c₁) := by
  rw [rapidDecay_iff]
  intro k
  obtain ⟨D, _, hD⟩ := odeSeriesCoeff_pow_le hϕ c₀ c₁ (k + 2)
  rw [← summable_nat_add_iff 1]
  have hp : Summable fun m : ℕ ↦ D * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left D
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hp
  set n := m + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
  calc
    ‖odeSeriesCoeff ϕ c₀ c₁ n‖ * (n : ℝ) ^ k
      = ((n : ℝ) ^ (k + 2) * ‖odeSeriesCoeff ϕ c₀ c₁ n‖) * (1 / (n : ℝ) ^ 2) := by
        rw [pow_add]; field_simp
    _ ≤ D * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (hD n) (by positivity)

/-- Power-series solution `y(z) = ∑_{n=0}^∞ c_n z^n` of the second-order complex linear ODE
`y'' + ϕ y = 0` on the unit disk with initial data `y(0) = c₀` and `y'(0) = c₁`. -/
def odeSeriesFun (ϕ : ℂ → ℂ) (c₀ c₁ : ℂ) (z : ℂ) : ℂ :=
  powerSeriesSum (odeSeriesCoeff ϕ c₀ c₁) z

/-- Definitional unfolding of `odeSeriesFun` in terms of `powerSeriesSum` and `odeSeriesCoeff`. -/
theorem odeSeriesFun_def (ϕ : ℂ → ℂ) (c₀ c₁ : ℂ) (z : ℂ) :
    odeSeriesFun ϕ c₀ c₁ z = powerSeriesSum (odeSeriesCoeff ϕ c₀ c₁) z :=
  (rfl)

/-- Every power-series solution `odeSeriesFun ϕ c₀ c₁` belongs to `A^∞(\mathbb{D})` whenever
`ϕ ∈ A^∞(\mathbb{D})`. -/
theorem odeSeriesFun_isAInfty {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ) (c₀ c₁ : ℂ) :
    IsAInfty (odeSeriesFun ϕ c₀ c₁) := by
  have hcd := (odeSeriesCoeff_rapidDecay hϕ c₀ c₁).contDiffOn_powerSeriesSum
  rw [isAInfty_iff]
  exact ⟨(hcd.differentiableOn (by simp)).mono Metric.ball_subset_closedBall,
    hcd.restrict_scalars ℝ⟩

private lemma odeSeriesFun_zero (ϕ : ℂ → ℂ) (c₀ c₁ : ℂ) :
    odeSeriesFun ϕ c₀ c₁ 0 = c₀ := by
  rw [odeSeriesFun_def, powerSeriesSum_zero, odeSeriesCoeff_zero]

private lemma taylorCoeff_odeSeriesFun {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ) (c₀ c₁ : ℂ) (n : ℕ) :
    taylorCoeff (odeSeriesFun ϕ c₀ c₁) n = odeSeriesCoeff ϕ c₀ c₁ n := by
  have hsummable_b : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Summable fun k : ℕ ↦ odeSeriesCoeff ϕ c₀ c₁ k * z ^ k := fun z hz ↦ by
    obtain ⟨B, _, hB⟩ := odeSeriesCoeff_bounded hϕ c₀ c₁
    have hz1 : ‖z‖ < 1 := by simpa using hz
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left B)
      fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hB k) (pow_nonneg (norm_nonneg z) k)
  have hps : HasFPowerSeriesOnBall (odeSeriesFun ϕ c₀ c₁)
      (FormalMultilinearSeries.ofScalars ℂ (odeSeriesCoeff ϕ c₀ c₁)) 0 1 := by
    refine ⟨?_, zero_lt_one, fun {y} hy ↦ ?_⟩
    · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
      obtain ⟨r₀, hr₀_lt, hr₀_gt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
      obtain ⟨B, _, hB⟩ := odeSeriesCoeff_bounded hϕ c₀ c₁
      refine le_trans hr₀_lt.le (FormalMultilinearSeries.le_radius_of_bound _ B fun k ↦ ?_)
      rw [FormalMultilinearSeries.ofScalars_norm]
      have hr₀_le : (r₀ : ℝ) ≤ 1 := by exact_mod_cast ENNReal.coe_le_one_iff.mp hr₀_gt.le
      calc ‖odeSeriesCoeff ϕ c₀ c₁ k‖ * (r₀ : ℝ) ^ k
          ≤ B * 1 := mul_le_mul (hB k) (pow_le_one₀ r₀.coe_nonneg hr₀_le) (by positivity)
            (le_trans (norm_nonneg _) (hB k))
        _ = B := mul_one B
    · rw [zero_add]
      have hy_ball : y ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_one,
          ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hy
        exact Metric.mem_ball.mpr hy
      rw [odeSeriesFun_def, powerSeriesSum_def]
      refine (hsummable_b y hy_ball).hasSum.congr_fun fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hfact := hps.factorial_smul (1 : ℂ) n
  have happ : FormalMultilinearSeries.ofScalars ℂ (odeSeriesCoeff ϕ c₀ c₁) n (fun _ ↦ (1 : ℂ)) =
      odeSeriesCoeff ϕ c₀ c₁ n := by simp
  rw [happ, nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [taylorCoeff_def, div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero n), mul_comm]
  exact hfact.symm

private lemma deriv_odeSeriesFun_zero {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ) (c₀ c₁ : ℂ) :
    deriv (odeSeriesFun ϕ c₀ c₁) 0 = c₁ := by
  rw [← taylorCoeff_one, taylorCoeff_odeSeriesFun hϕ c₀ c₁ 1, odeSeriesCoeff_one]

private lemma taylorCoeff_iteratedDeriv_two (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff (iteratedDeriv 2 f) n =
      ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * taylorCoeff f (n + 2) := by
  have hiter : iteratedDeriv n (iteratedDeriv 2 f) 0 = iteratedDeriv (n + 2) f 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
      ← iteratedDeriv_succ', ← iteratedDeriv_succ']
  have hfact : (((n + 2).factorial : ℕ) : ℂ) =
      ((n + 2 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
    have hnat : (n + 2).factorial = (n + 2) * (n + 1) * n.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
    exact_mod_cast hnat
  have hn_ne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2_ne : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [taylorCoeff_def, taylorCoeff_def, hiter, hfact]
  field_simp

private lemma odeSeriesFun_solves_ode {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ) (c₀ c₁ : ℂ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv 2 (odeSeriesFun ϕ c₀ c₁) z + ϕ z * odeSeriesFun ϕ c₀ c₁ z = 0 := by
  set y := odeSeriesFun ϕ c₀ c₁
  have hy := odeSeriesFun_isAInfty hϕ c₀ c₁
  have hd2_holo : DifferentiableOn ℂ (iteratedDeriv 2 y) (Metric.ball (0 : ℂ) 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hy.differentiableOn.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball
  let g : ℂ → ℂ := fun w ↦ iteratedDeriv 2 y w + ϕ w * y w
  have hg_holo : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    hd2_holo.add (hϕ.differentiableOn.mul hy.differentiableOn)
  have hg_coeff : ∀ n : ℕ, taylorCoeff g n = 0 := by
    intro n
    have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
    have hd2_cd : ContDiffAt ℂ n (iteratedDeriv 2 y) 0 :=
      (hd2_holo.contDiffOn Metric.isOpen_ball).contDiffAt h0_nhds
    have hϕy_cd : ContDiffAt ℂ n (fun w ↦ ϕ w * y w) 0 :=
      ((hϕ.differentiableOn.mul hy.differentiableOn).contDiffOn Metric.isOpen_ball).contDiffAt
        h0_nhds
    have hadd : taylorCoeff g n =
        taylorCoeff (iteratedDeriv 2 y) n + taylorCoeff (fun w ↦ ϕ w * y w) n := by
      simp only [g, taylorCoeff_def]
      rw [iteratedDeriv_fun_add hd2_cd hϕy_cd, add_div]
    rw [hadd, taylorCoeff_iteratedDeriv_two y n,
      taylorCoeff_mul hϕ.differentiableOn hy.differentiableOn n]
    dsimp only [y]
    simp_rw [taylorCoeff_odeSeriesFun hϕ c₀ c₁]
    have hrefl : ∑ x ∈ Finset.range (n + 1), taylorCoeff ϕ x * odeSeriesCoeff ϕ c₀ c₁ (n - x) =
        ∑ k ∈ Finset.range (n + 1), taylorCoeff ϕ (n - k) * odeSeriesCoeff ϕ c₀ c₁ k := by
      rw [← Finset.sum_range_reflect
        (fun k ↦ taylorCoeff ϕ k * odeSeriesCoeff ϕ c₀ c₁ (n - k)) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [Nat.sub_sub_self hle]
    rw [hrefl, odeSeriesCoeff_succ_succ]
    have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2_ne : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    field_simp
    ring
  have hsum := hasSum_taylorCoeff_mul_pow hg_holo hz
  simp_rw [hg_coeff, zero_mul] at hsum
  exact hsum.unique hasSum_zero

/-- Uniqueness and fundamental-basis expansion for holomorphic solutions of `f'' + ϕ f = 0` on
the open unit disk `ball 0 1` when `ϕ ∈ A^∞(\mathbb{D})`. -/
theorem holo_ode_unique_expansion {ϕ f : ℂ → ℂ} (hϕ : IsAInfty ϕ)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hODE : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 f z + ϕ z * f z = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    f z = deriv f 0 * odeSeriesFun ϕ 0 1 z + f 0 * odeSeriesFun ϕ 1 0 z := by
  have hy1 := odeSeriesFun_isAInfty hϕ 0 1
  have hy2 := odeSeriesFun_isAInfty hϕ 1 0
  let w : ℂ → ℂ := fun ζ ↦ f ζ - (deriv f 0 * odeSeriesFun ϕ 0 1 ζ + f 0 * odeSeriesFun ϕ 1 0 ζ)
  have hw_holo : DifferentiableOn ℂ w (Metric.ball (0 : ℂ) 1) :=
    hf.sub ((hy1.differentiableOn.const_mul _).add (hy2.differentiableOn.const_mul _))
  have hw_ode : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 w ζ + ϕ ζ * w ζ = 0 := by
    intro ζ hζ
    have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 ζ := Metric.isOpen_ball.mem_nhds hζ
    have hf2 : ContDiffAt ℂ 2 f ζ := (hf.contDiffOn Metric.isOpen_ball).contDiffAt h0_nhds
    have hy1_2 : ContDiffAt ℂ 2 (odeSeriesFun ϕ 0 1) ζ :=
      (hy1.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt h0_nhds
    have hy2_2 : ContDiffAt ℂ 2 (odeSeriesFun ϕ 1 0) ζ :=
      (hy2.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt h0_nhds
    have hsub : iteratedDeriv 2 w ζ =
        iteratedDeriv 2 f ζ -
          (deriv f 0 * iteratedDeriv 2 (odeSeriesFun ϕ 0 1) ζ +
            f 0 * iteratedDeriv 2 (odeSeriesFun ϕ 1 0) ζ) := by
      dsimp only [w]
      rw [iteratedDeriv_fun_sub hf2 ((contDiffAt_const.mul hy1_2).add (contDiffAt_const.mul hy2_2)),
        iteratedDeriv_fun_add (contDiffAt_const.mul hy1_2) (contDiffAt_const.mul hy2_2),
        iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    rw [hsub]
    dsimp only [w]
    linear_combination hODE ζ hζ - deriv f 0 * odeSeriesFun_solves_ode hϕ 0 1 hζ -
      f 0 * odeSeriesFun_solves_ode hϕ 1 0 hζ
  have hw0 : w 0 = 0 := by simp [w, odeSeriesFun_zero]
  have hdw0 : deriv w 0 = 0 := by
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
    have hd : HasDerivAt w
        (deriv f 0 - (deriv f 0 * deriv (odeSeriesFun ϕ 0 1) 0 +
          f 0 * deriv (odeSeriesFun ϕ 1 0) 0)) 0 :=
      (hf.differentiableAt hnhds).hasDerivAt.sub
        (((hy1.differentiableOn.differentiableAt hnhds).hasDerivAt.const_mul _).add
          ((hy2.differentiableOn.differentiableAt hnhds).hasDerivAt.const_mul _))
    rw [hd.deriv, deriv_odeSeriesFun_zero hϕ, deriv_odeSeriesFun_zero hϕ]
    ring
  have hw_coeff : ∀ n : ℕ, taylorCoeff w n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => rw [taylorCoeff_zero, hw0]
      | 1 => rw [taylorCoeff_one, hdw0]
      | m + 2 =>
        have h0_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
          Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
        have hd2_holo : DifferentiableOn ℂ (iteratedDeriv 2 w) (Metric.ball (0 : ℂ) 1) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
          exact (hw_holo.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball
        have hd2_cd : ContDiffAt ℂ m (iteratedDeriv 2 w) 0 :=
          (hd2_holo.contDiffOn Metric.isOpen_ball).contDiffAt h0_nhds
        have hϕw_cd : ContDiffAt ℂ m (fun ζ ↦ ϕ ζ * w ζ) 0 :=
          ((hϕ.differentiableOn.mul hw_holo).contDiffOn Metric.isOpen_ball).contDiffAt h0_nhds
        have heq_zero : taylorCoeff (fun ζ ↦ iteratedDeriv 2 w ζ + ϕ ζ * w ζ) m = 0 := by
          rw [taylorCoeff_def,
            (EqOn.iteratedDeriv_of_isOpen (fun ζ hζ ↦ hw_ode ζ hζ) Metric.isOpen_ball m
              (Metric.mem_ball_self zero_lt_one))]
          simp
        rw [taylorCoeff_def, iteratedDeriv_fun_add hd2_cd hϕw_cd, add_div,
          ← taylorCoeff_def, ← taylorCoeff_def, taylorCoeff_iteratedDeriv_two w m,
          taylorCoeff_mul hϕ.differentiableOn hw_holo m] at heq_zero
        have hsum0 : ∑ k ∈ Finset.range (m + 1), taylorCoeff ϕ k * taylorCoeff w (m - k) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [ih (m - k) (by omega), mul_zero]
        rw [hsum0, add_zero] at heq_zero
        have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hm2_ne : ((m + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
        exact (mul_eq_zero.mp heq_zero).resolve_left (mul_ne_zero hm2_ne hm1_ne)
  have hsum := hasSum_taylorCoeff_mul_pow hw_holo hz
  simp_rw [hw_coeff, zero_mul] at hsum
  exact sub_eq_zero.mp (hsum.unique hasSum_zero)

/-- The canonical fundamental system `Y₀ = ![odeSeriesFun ϕ 0 1, odeSeriesFun ϕ 1 0]` has constant
unit Wronskian `det(Y₀', Y₀) = 1` on the open unit disk `ball 0 1`. -/
theorem wronskianDet_fundamentalSystem {ϕ : ℂ → ℂ} (hϕ : IsAInfty ϕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let Y₀ : ℂ → Fin 2 → ℂ := fun w ↦ ![odeSeriesFun ϕ 0 1 w, odeSeriesFun ϕ 1 0 w]
    wronskianDet (deriv Y₀ z) (Y₀ z) = 1 := by
  intro Y₀
  have hy1 := odeSeriesFun_isAInfty hϕ 0 1
  have hy2 := odeSeriesFun_isAInfty hϕ 1 0
  let W : ℂ → ℂ := fun w ↦
    deriv (odeSeriesFun ϕ 0 1) w * odeSeriesFun ϕ 1 0 w -
      deriv (odeSeriesFun ϕ 1 0) w * odeSeriesFun ϕ 0 1 w
  have hW_holo : DifferentiableOn ℂ W (Metric.ball (0 : ℂ) 1) :=
    ((hy1.differentiableOn.deriv Metric.isOpen_ball).mul hy2.differentiableOn).sub
      ((hy2.differentiableOn.deriv Metric.isOpen_ball).mul hy1.differentiableOn)
  have hW_deriv_zero :
      ∀ w ∈ Metric.ball (0 : ℂ) 1, fderivWithin ℂ W (Metric.ball (0 : ℂ) 1) w = 0 := by
    intro w hw
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
    have hd1 := (hy1.differentiableOn.differentiableAt hnhds).hasDerivAt
    have hd2 := (hy2.differentiableOn.differentiableAt hnhds).hasDerivAt
    have hdd1 := ((hy1.differentiableOn.deriv Metric.isOpen_ball).differentiableAt hnhds).hasDerivAt
    have hdd2 := ((hy2.differentiableOn.deriv Metric.isOpen_ball).differentiableAt hnhds).hasDerivAt
    have hdW := (hdd1.fun_mul hd2).fun_sub (hdd2.fun_mul hd1)
    have hval : deriv W w = 0 := by
      have h1 := odeSeriesFun_solves_ode hϕ 0 1 hw
      have h2 := odeSeriesFun_solves_ode hϕ 1 0 hw
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h1 h2
      rw [hdW.deriv]
      linear_combination h1 * odeSeriesFun ϕ 1 0 w - h2 * odeSeriesFun ϕ 0 1 w
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hdW.hasFDerivAt.fderiv, ← hdW.deriv, hval]
    ext
    simp
  have hW_const : W z = W 0 :=
    (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero hW_holo hW_deriv_zero hz
      (Metric.mem_ball_self zero_lt_one)
  have hW0 : W 0 = 1 := by simp [W, deriv_odeSeriesFun_zero hϕ, odeSeriesFun_zero]
  have hY₀_holo : DifferentiableOn ℂ Y₀ (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [differentiableWithinAt_pi]
    intro i; fin_cases i
    · exact hy1.differentiableOn w hw
    · exact hy2.differentiableOn w hw
  have hderiv_Y₀ :
      deriv Y₀ z = ![deriv (odeSeriesFun ϕ 0 1) z, deriv (odeSeriesFun ϕ 1 0) z] := by
    ext j
    rw [deriv_apply_eq_deriv_comp hY₀_holo hz j]
    fin_cases j <;> rfl
  rw [hderiv_Y₀, wronskianDet_def]
  change W z = 1
  exact hW_const.trans hW0

/-! ### 2. Matrix spinor helpers and interior Wirtinger calculus rules -/

/-- Left multiplication by a constant `2 × 2` complex matrix preserves `A^∞(\mathbb{D}; ℂ²)`. -/
theorem isAInfty_matrix_mulVec {B : Matrix (Fin 2) (Fin 2) ℂ} {Y : ℂ → Fin 2 → ℂ}
    (hY : IsAInfty Y) : IsAInfty (fun z ↦ B.mulVec (Y z)) := by
  rw [isAInfty_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [differentiableWithinAt_pi]
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((hY.eval 0).differentiableOn.const_mul (B i 0) z hz).add
      ((hY.eval 1).differentiableOn.const_mul (B i 1) z hz)
  · rw [contDiffWithinAt_pi]
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (((hY.eval 0).contDiffOn.const_smul (B i 0)) z hz).add
      (((hY.eval 1).contDiffOn.const_smul (B i 1)) z hz)

/-- Complex derivative commutes with left multiplication by a constant `2 × 2` matrix on the open
unit disk `ball 0 1`. -/
theorem deriv_matrix_mulVec {B : Matrix (Fin 2) (Fin 2) ℂ} {Y : ℂ → Fin 2 → ℂ}
    (hY : DifferentiableOn ℂ Y (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun w ↦ B.mulVec (Y w)) z = B.mulVec (deriv Y z) := by
  have hdY : DifferentiableAt ℂ Y z := hY.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  let L : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := (Matrix.mulVecLin B).toContinuousLinearMap
  have hL_apply (v : Fin 2 → ℂ) : L v = B.mulVec v := rfl
  have hcomp : HasDerivAt (fun w ↦ B.mulVec (Y w)) (B.mulVec (deriv Y z)) z := by
    simpa [Function.comp_def, hL_apply] using L.hasFDerivAt.comp_hasDerivAt z hdY.hasDerivAt
  exact hcomp.deriv

/-- Additivity of the holomorphic Wirtinger derivative `dZ` at interior points `z ∈ ball 0 1`. -/
theorem dZ_add_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZ (fun w ↦ f w + g w) z = dZ f z + dZ g z := by
  have hcb := closedBall_mem_nhds_of_mem_ball hz
  rw [dZ_def, dZ_def, dZ_def, fderivWithin_of_mem_nhds hcb, fderivWithin_of_mem_nhds hcb,
    fderivWithin_of_mem_nhds hcb]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (f + g) z 1 - Complex.I * fderiv ℝ (f + g) z Complex.I) = _
  rw [fderiv_add hf hg, add_apply, add_apply]; ring

/-- Additivity of the conjugate Wirtinger derivative `dZBar` at interior points `z ∈ ball 0 1`. -/
theorem dZBar_add_of_mem_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZBar (fun w ↦ f w + g w) z = dZBar f z + dZBar g z := by
  have hcb := closedBall_mem_nhds_of_mem_ball hz
  rw [dZBar_def, dZBar_def, dZBar_def, fderivWithin_of_mem_nhds hcb, fderivWithin_of_mem_nhds hcb,
    fderivWithin_of_mem_nhds hcb]
  change (2 : ℂ)⁻¹ * (fderiv ℝ (f + g) z 1 + Complex.I * fderiv ℝ (f + g) z Complex.I) = _
  rw [fderiv_add hf hg, add_apply, add_apply]; ring

/-- Product rule for the holomorphic Wirtinger derivative `dZ` at interior points `z ∈ ball 0 1`. -/
theorem dZ_mul_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZ (fun w ↦ f w * g w) z = f z * dZ g z + dZ f z * g z := by
  rw [dZ_eq_wirtingerDeriv_of_mem_ball hz, dZ_eq_wirtingerDeriv_of_mem_ball hz,
    dZ_eq_wirtingerDeriv_of_mem_ball hz]
  simpa only [smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply hf hg 1

/-- Scaling rule for the holomorphic Wirtinger derivative `dZ` by a complex constant at interior
points `z ∈ ball 0 1`. -/
theorem dZ_const_mul_of_mem_ball (c : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hf : DifferentiableAt ℝ f z) :
    dZ (fun w ↦ c * f w) z = c * dZ f z := by
  rw [dZ_mul_ball hz (differentiableAt_const c) hf]
  have hc : dZ (fun _ : ℂ ↦ c) z = 0 := by
    rw [dZ_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hz)]; simp
  rw [hc, zero_mul, add_zero]

/-- Product rule for the conjugate Wirtinger derivative `dZBar` at interior points
`z ∈ ball 0 1`. -/
theorem dZBar_mul_ball {f g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dZBar (fun w ↦ f w * g w) z = f z * dZBar g z + g z * dZBar f z := by
  rw [dZBar_eq_conjWirtingerDeriv_of_mem_ball hz, dZBar_eq_conjWirtingerDeriv_of_mem_ball hz,
    dZBar_eq_conjWirtingerDeriv_of_mem_ball hz, TauCeti.conjWirtingerDeriv_fun_mul hf hg]
  simp [smul_eq_mul]

/-- Complex conjugation intertwines `dZBar` with `dZ` at interior points `z ∈ ball 0 1`. -/
theorem dZBar_star_of_mem_ball {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hg : DifferentiableAt ℝ g z) :
    dZBar (fun w ↦ star (g w)) z = star (dZ g z) := by
  have hcb_nhds := closedBall_mem_nhds_of_mem_ball hz
  have hconj_fd : fderiv ℝ (fun w ↦ star (g w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z) := by
    have hc : HasFDerivAt (fun w ↦ star (g w))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z)) z := by
      simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp z hg.hasFDerivAt
    exact hc.fderiv
  rw [dZBar_def, dZ_def, fderivWithin_of_mem_nhds hcb_nhds, fderivWithin_of_mem_nhds hcb_nhds,
    hconj_fd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.star_def, map_mul, map_inv₀, map_sub,
    Complex.conj_ofNat, Complex.conj_I]
  ring

/-- Complex conjugation intertwines `dZ` with `dZBar` at interior points `z ∈ ball 0 1`. -/
theorem dZ_star_of_mem_ball {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hg : DifferentiableAt ℝ g z) :
    dZ (fun w ↦ star (g w)) z = star (dZBar g z) := by
  have h := congrArg star (dZBar_star_of_mem_ball hz (differentiableAt_star hg))
  simpa only [star_star] using h.symm

/-- For a holomorphic function on `ball 0 1`, `dZ y z` coincides with `deriv y z`. -/
theorem dZ_holo_eq_deriv {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZ y z = deriv y z := by
  rw [dZ_eq_wirtingerDeriv_of_mem_ball hz,
    (hy.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).wirtingerDeriv_eq_fderiv,
    fderiv_apply_one_eq_deriv]

/-- For a holomorphic function on `ball 0 1`, the conjugate Wirtinger derivative `dZBar y z`
vanishes. -/
theorem dZBar_holo_eq_zero {y : ℂ → ℂ} (hy : DifferentiableOn ℂ y (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dZBar y z = 0 := by
  rw [dZBar_eq_conjWirtingerDeriv_of_mem_ball hz,
    (hy.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).conjWirtingerDeriv_eq_zero,
    zero_apply]

/-! ### 3. Normalized holomorphic lift existence (Proposition 2.2) and bridge identities -/

/-- Existence of a normalized holomorphic spinor lift: for every smooth solution
`u ∈ C^∞(\overline{\mathbb{D}})` of the Liouville-Robin problem, there exists a spinor
`Y ∈ A^∞(\mathbb{D}; \mathbb{C}^2)` satisfying `\det(Y', Y) = 1` in `\mathbb{D}` and
`|Y|^2 / 2 = e^{-u}` on `\overline{\mathbb{D}}`. -/
theorem exists_normalized_lift {lam : ℝ} {u : ℂ → ℝ} (hsol : IsLiouvilleRobinSol lam u) :
    ∃ Y : ℂ → Fin 2 → ℂ, IsAInfty Y ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, vecNormSq (Y z) / 2 = Real.exp (-u z)) := by
  let ϕ : ℂ → ℂ := projPotential u
  have hϕ : IsAInfty ϕ := isAInfty_projPotential hsol
  let y₁ : ℂ → ℂ := odeSeriesFun ϕ 0 1
  let y₂ : ℂ → ℂ := odeSeriesFun ϕ 1 0
  have hy1 : IsAInfty y₁ := odeSeriesFun_isAInfty hϕ 0 1
  have hy2 : IsAInfty y₂ := odeSeriesFun_isAInfty hϕ 1 0
  let Y₀ : ℂ → Fin 2 → ℂ := fun z ↦ ![y₁ z, y₂ z]
  have hY₀ : IsAInfty Y₀ := by
    rw [isAInfty_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [differentiableWithinAt_pi]
      intro j; fin_cases j
      · exact hy1.differentiableOn z hz
      · exact hy2.differentiableOn z hz
    · rw [contDiffWithinAt_pi]
      intro j; fin_cases j
      · exact hy1.contDiffOn z hz
      · exact hy2.contDiffOn z hz
  have hdY₀ : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv Y₀ z = ![deriv y₁ z, deriv y₂ z] := by
    intro z hz; ext j; rw [deriv_apply_eq_deriv_comp hY₀.differentiableOn hz j]; fin_cases j <;> rfl
  have hW₀ : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y₀ z) (Y₀ z) = 1 :=
    fun z hz ↦ wronskianDet_fundamentalSystem hϕ hz
  have hW_val : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv y₁ z * y₂ z - deriv y₂ z * y₁ z = 1 := by
    intro z hz
    have hW := hW₀ z hz
    rw [hdY₀ z hz, wronskianDet_def] at hW
    simpa [Y₀] using hW
  let pC : ℂ → ℂ := fun z ↦ (Real.exp (-u z) : ℂ)
  have hpC_cd : ContDiffOn ℝ ∞ pC (Metric.closedBall (0 : ℂ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.contDiff_exp.comp_contDiffOn hsol.contDiffOn.neg)
  have hp_real : (fun w ↦ star (pC w)) = pC := funext fun w ↦ Complex.conj_ofReal (Real.exp (-u w))
  let M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun z ↦
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => y₁ z
      | 0, 1 => y₂ z
      | 1, 0 => deriv y₁ z
      | 1, 1 => deriv y₂ z
  have hM_det : ∀ z ∈ Metric.ball (0 : ℂ) 1, (M z).det = -1 := by
    intro z hz
    simp only [M, Matrix.det_fin_two, Matrix.of_apply]
    linear_combination -hW_val z hz
  let c : ℂ → Fin 2 → ℂ := fun z ↦ (M z)⁻¹.mulVec ![pC z, dZ pC z]
  have hc_rel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      pC z = y₁ z * c z 0 + y₂ z * c z 1 ∧
        dZ pC z = deriv y₁ z * c z 0 + deriv y₂ z * c z 1 := by
    intro z hz
    have hdet_u : IsUnit (M z).det := by rw [hM_det z hz]; exact isUnit_one.neg
    have hmul : (M z).mulVec (c z) = ![pC z, dZ pC z] := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (M z) hdet_u, Matrix.one_mulVec]
    refine ⟨?_, ?_⟩
    · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hmul 0).symm
    · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hmul 1).symm
  have hc_explicit : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      c z 0 = -(deriv y₂ z * pC z - y₂ z * dZ pC z) ∧
        c z 1 = -(-deriv y₁ z * pC z + y₁ z * dZ pC z) := by
    intro z hz
    have hinv : (M z)⁻¹ = (-1 : ℂ) •
        Matrix.of (fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => deriv y₂ z
          | 0, 1 => -y₂ z
          | 1, 0 => -deriv y₁ z
          | 1, 1 => y₁ z) := by
      rw [Matrix.inv_def, hM_det z hz, Ring.inverse_eq_inv', inv_neg, inv_one]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.adjugate_fin_two]
    dsimp only [c]
    rw [hinv]
    refine ⟨?_, ?_⟩
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdy1_cd : ContDiffOn ℝ ∞ (deriv y₁) (Metric.ball (0 : ℂ) 1) :=
    ((hy1.differentiableOn.deriv Metric.isOpen_ball).contDiffOn Metric.isOpen_ball).restrict_scalars
      ℝ
  have hdy2_cd : ContDiffOn ℝ ∞ (deriv y₂) (Metric.ball (0 : ℂ) 1) :=
    ((hy2.differentiableOn.deriv Metric.isOpen_ball).contDiffOn Metric.isOpen_ball).restrict_scalars
      ℝ
  have hdZpC_cd : ContDiffOn ℝ ∞ (dZ pC) (Metric.closedBall (0 : ℂ) 1) := contDiffOn_dZ hpC_cd
  have hc_cd : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z ↦ c z j) (Metric.ball (0 : ℂ) 1) := by
    intro j
    have hcd0 : ContDiffOn ℝ ∞ (fun z ↦ -(deriv y₂ z * pC z - y₂ z * dZ pC z))
        (Metric.ball (0 : ℂ) 1) :=
      ((hdy2_cd.mul (hpC_cd.mono Metric.ball_subset_closedBall)).sub
        ((hy2.contDiffOn.mono Metric.ball_subset_closedBall).mul
          (hdZpC_cd.mono Metric.ball_subset_closedBall))).neg
    have hcd1 : ContDiffOn ℝ ∞ (fun z ↦ -(-deriv y₁ z * pC z + y₁ z * dZ pC z))
        (Metric.ball (0 : ℂ) 1) :=
      (((hdy1_cd.neg).mul (hpC_cd.mono Metric.ball_subset_closedBall)).add
        ((hy1.contDiffOn.mono Metric.ball_subset_closedBall).mul
          (hdZpC_cd.mono Metric.ball_subset_closedBall))).neg
    fin_cases j
    · exact hcd0.congr fun z hz ↦ (hc_explicit z hz).1
    · exact hcd1.congr fun z hz ↦ (hc_explicit z hz).2
  have hc_dZ_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dZ (fun w ↦ c w 0) z = 0 ∧ dZ (fun w ↦ c w 1) z = 0 := by
    intro z hz
    have hnhds := Metric.isOpen_ball.mem_nhds hz
    have hcb_nhds := closedBall_mem_nhds_of_mem_ball hz
    have hy1_d : DifferentiableAt ℝ y₁ z :=
      (hy1.contDiffOn.contDiffAt hcb_nhds).differentiableAt (by simp)
    have hy2_d : DifferentiableAt ℝ y₂ z :=
      (hy2.contDiffOn.contDiffAt hcb_nhds).differentiableAt (by simp)
    have hdy1_d : DifferentiableAt ℝ (deriv y₁) z :=
      (hdy1_cd.contDiffAt hnhds).differentiableAt (by simp)
    have hdy2_d : DifferentiableAt ℝ (deriv y₂) z :=
      (hdy2_cd.contDiffAt hnhds).differentiableAt (by simp)
    have hc0_d : DifferentiableAt ℝ (fun w ↦ c w 0) z :=
      ((hc_cd 0).contDiffAt hnhds).differentiableAt (by simp)
    have hc1_d : DifferentiableAt ℝ (fun w ↦ c w 1) z :=
      ((hc_cd 1).contDiffAt hnhds).differentiableAt (by simp)
    have hev1 : pC =ᶠ[𝓝 z] fun w ↦ y₁ w * c w 0 + y₂ w * c w 1 := by
      filter_upwards [hnhds] with w hw; exact (hc_rel w hw).1
    have hev2 : dZ pC =ᶠ[𝓝 z] fun w ↦ deriv y₁ w * c w 0 + deriv y₂ w * c w 1 := by
      filter_upwards [hnhds] with w hw; exact (hc_rel w hw).2
    have h1 : dZ pC z = y₁ z * dZ (fun w ↦ c w 0) z + deriv y₁ z * c z 0 +
        (y₂ z * dZ (fun w ↦ c w 1) z + deriv y₂ z * c z 1) := by
      rw [dZ_congr_of_mem_ball hz hev1,
        dZ_add_of_mem_ball hz (hy1_d.fun_mul hc0_d) (hy2_d.fun_mul hc1_d),
        dZ_mul_ball hz hy1_d hc0_d, dZ_mul_ball hz hy2_d hc1_d,
        dZ_holo_eq_deriv hy1.differentiableOn hz, dZ_holo_eq_deriv hy2.differentiableOn hz]
    have h2 : dZ (dZ pC) z = deriv y₁ z * dZ (fun w ↦ c w 0) z + deriv (deriv y₁) z * c z 0 +
        (deriv y₂ z * dZ (fun w ↦ c w 1) z + deriv (deriv y₂) z * c z 1) := by
      rw [dZ_congr_of_mem_ball hz hev2,
        dZ_add_of_mem_ball hz (hdy1_d.fun_mul hc0_d) (hdy2_d.fun_mul hc1_d),
        dZ_mul_ball hz hdy1_d hc0_d, dZ_mul_ball hz hdy2_d hc1_d,
        dZ_holo_eq_deriv (hy1.differentiableOn.deriv Metric.isOpen_ball) hz,
        dZ_holo_eq_deriv (hy2.differentiableOn.deriv Metric.isOpen_ball) hz]
    have hsys1 : y₁ z * dZ (fun w ↦ c w 0) z + y₂ z * dZ (fun w ↦ c w 1) z = 0 := by
      linear_combination (hc_rel z hz).2 - h1
    have hsys2 : deriv y₁ z * dZ (fun w ↦ c w 0) z + deriv y₂ z * dZ (fun w ↦ c w 1) z = 0 := by
      have hp_ode := p_zz_add_projPotential_mul hsol hz
      have hy1_ode := odeSeriesFun_solves_ode hϕ 0 1 hz
      have hy2_ode := odeSeriesFun_solves_ode hϕ 1 0 hz
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hy1_ode hy2_ode
      linear_combination hp_ode - h2 - (hc_rel z hz).1 * ϕ z - hy1_ode * c z 0 - hy2_ode * c z 1
    refine ⟨?_, ?_⟩
    · linear_combination y₂ z * hsys2 - deriv y₂ z * hsys1 - hW_val z hz * dZ (fun w ↦ c w 0) z
    · linear_combination -y₁ z * hsys2 + deriv y₁ z * hsys1 - hW_val z hz * dZ (fun w ↦ c w 1) z
  let f : Fin 2 → ℂ → ℂ := fun j z ↦ star (c z j)
  have hf_holo : ∀ j : Fin 2, DifferentiableOn ℂ (f j) (Metric.ball (0 : ℂ) 1) := by
    intro j z hz
    have hcj_d : DifferentiableAt ℝ (fun w ↦ c w j) z :=
      ((hc_cd j).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hfj_d : DifferentiableAt ℝ (f j) z := differentiableAt_star hcj_d
    apply DifferentiableAt.differentiableWithinAt
    rw [TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hfj_d,
      ← dZBar_eq_conjWirtingerDeriv_of_mem_ball hz]
    change dZBar (fun w ↦ star (c w j)) z = 0
    rw [dZBar_star_of_mem_ball hz hcj_d]
    fin_cases j
    · simp [(hc_dZ_zero z hz).1]
    · simp [(hc_dZ_zero z hz).2]
  have hdZBar_p : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      dZBar pC w = y₁ w * star (deriv (f 0) w) + y₂ w * star (deriv (f 1) w) := by
    intro w hw
    have hnhw := Metric.isOpen_ball.mem_nhds hw
    have hcbw := closedBall_mem_nhds_of_mem_ball hw
    have hy1_dw : DifferentiableAt ℝ y₁ w :=
      (hy1.contDiffOn.contDiffAt hcbw).differentiableAt (by simp)
    have hy2_dw : DifferentiableAt ℝ y₂ w :=
      (hy2.contDiffOn.contDiffAt hcbw).differentiableAt (by simp)
    have hf0_dw : DifferentiableAt ℝ (f 0) w :=
      ((hf_holo 0).differentiableAt hnhw).restrictScalars ℝ
    have hf1_dw : DifferentiableAt ℝ (f 1) w :=
      ((hf_holo 1).differentiableAt hnhw).restrictScalars ℝ
    have hevw : pC =ᶠ[𝓝 w] fun ζ ↦ y₁ ζ * star (f 0 ζ) + y₂ ζ * star (f 1 ζ) := by
      filter_upwards [hnhw] with ζ hζ; simpa only [f, star_star] using (hc_rel ζ hζ).1
    rw [dZBar_congr_of_mem_ball hw hevw,
      dZBar_add_of_mem_ball hw (hy1_dw.fun_mul (differentiableAt_star hf0_dw))
        (hy2_dw.fun_mul (differentiableAt_star hf1_dw)),
      dZBar_mul_ball hw hy1_dw (differentiableAt_star hf0_dw),
      dZBar_mul_ball hw hy2_dw (differentiableAt_star hf1_dw),
      dZBar_holo_eq_zero hy1.differentiableOn hw, dZBar_holo_eq_zero hy2.differentiableOn hw,
      dZBar_star_of_mem_ball hw hf0_dw, dZBar_star_of_mem_ball hw hf1_dw,
      dZ_holo_eq_deriv (hf_holo 0) hw, dZ_holo_eq_deriv (hf_holo 1) hw]
    ring
  have hf_ode : ∀ (j : Fin 2) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
      iteratedDeriv 2 (f j) z + ϕ z * f j z = 0 := by
    let a : Fin 2 → ℂ → ℂ := fun j w ↦ iteratedDeriv 2 (f j) w + ϕ w * f j w
    have ha_holo : ∀ j : Fin 2, DifferentiableOn ℂ (a j) (Metric.ball (0 : ℂ) 1) := fun j ↦ by
      have hd2 : DifferentiableOn ℂ (iteratedDeriv 2 (f j)) (Metric.ball (0 : ℂ) 1) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        exact ((hf_holo j).deriv Metric.isOpen_ball).deriv Metric.isOpen_ball
      exact hd2.add (hϕ.differentiableOn.mul (hf_holo j))
    have ha_rel : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        y₁ z * star (a 0 z) + y₂ z * star (a 1 z) = 0 := by
      intro z hz
      have hnhds := Metric.isOpen_ball.mem_nhds hz
      have hcb_nhds := closedBall_mem_nhds_of_mem_ball hz
      have hy1_d : DifferentiableAt ℝ y₁ z :=
        (hy1.contDiffOn.contDiffAt hcb_nhds).differentiableAt (by simp)
      have hy2_d : DifferentiableAt ℝ y₂ z :=
        (hy2.contDiffOn.contDiffAt hcb_nhds).differentiableAt (by simp)
      have hdf0_d : DifferentiableAt ℝ (deriv (f 0)) z :=
        (((hf_holo 0).deriv Metric.isOpen_ball).differentiableAt hnhds).restrictScalars ℝ
      have hdf1_d : DifferentiableAt ℝ (deriv (f 1)) z :=
        (((hf_holo 1).deriv Metric.isOpen_ball).differentiableAt hnhds).restrictScalars ℝ
      have hev_dp : dZBar pC =ᶠ[𝓝 z]
          fun w ↦ y₁ w * star (deriv (f 0) w) + y₂ w * star (deriv (f 1) w) := by
        filter_upwards [hnhds] with w hw; exact hdZBar_p w hw
      have hd2p : dZBar (dZBar pC) z =
          y₁ z * star (iteratedDeriv 2 (f 0) z) + y₂ z * star (iteratedDeriv 2 (f 1) z) := by
        rw [dZBar_congr_of_mem_ball hz hev_dp,
          dZBar_add_of_mem_ball hz (hy1_d.fun_mul (differentiableAt_star hdf0_d))
            (hy2_d.fun_mul (differentiableAt_star hdf1_d)),
          dZBar_mul_ball hz hy1_d (differentiableAt_star hdf0_d),
          dZBar_mul_ball hz hy2_d (differentiableAt_star hdf1_d),
          dZBar_holo_eq_zero hy1.differentiableOn hz, dZBar_holo_eq_zero hy2.differentiableOn hz,
          dZBar_star_of_mem_ball hz hdf0_d, dZBar_star_of_mem_ball hz hdf1_d,
          dZ_holo_eq_deriv ((hf_holo 0).deriv Metric.isOpen_ball) hz,
          dZ_holo_eq_deriv ((hf_holo 1).deriv Metric.isOpen_ball) hz,
          iteratedDeriv_two, iteratedDeriv_two]
        ring
      have hd2p_conj : dZBar (dZBar pC) z = -star (ϕ z) * pC z := by
        have hdp_d : DifferentiableAt ℝ (dZ pC) z :=
          (hdZpC_cd.contDiffAt hcb_nhds).differentiableAt (by simp)
        have hev_star : dZBar pC =ᶠ[𝓝 z] fun w ↦ star (dZ pC w) := by
          filter_upwards [hnhds] with w hw
          have hp_dw : DifferentiableAt ℝ pC w :=
            (hpC_cd.contDiffAt (closedBall_mem_nhds_of_mem_ball hw)).differentiableAt (by simp)
          calc dZBar pC w = dZBar (fun ζ ↦ star (pC ζ)) w := by rw [hp_real]
            _ = star (dZ pC w) := dZBar_star_of_mem_ball hw hp_dw
        have hstep : dZBar (dZBar pC) z = star (dZ (dZ pC) z) := by
          rw [dZBar_congr_of_mem_ball hz hev_star, dZBar_star_of_mem_ball hz hdp_d]
        have hp_ode := p_zz_add_projPotential_mul hsol hz
        have hode_eq : dZ (dZ pC) z = -ϕ z * pC z := by linear_combination hp_ode
        rw [hstep, hode_eq, star_mul, star_neg, congrFun hp_real z]; ring
      have hp_expand : pC z = y₁ z * star (f 0 z) + y₂ z * star (f 1 z) := by
        simpa only [f, star_star] using (hc_rel z hz).1
      simp only [a, star_add, star_mul]
      linear_combination hd2p_conj - hd2p - hp_expand * star (ϕ z)
    intro j z hz
    have hnhds := Metric.isOpen_ball.mem_nhds hz
    have hcb_nhds := closedBall_mem_nhds_of_mem_ball hz
    have hy1_d : DifferentiableAt ℝ y₁ z :=
      (hy1.contDiffOn.contDiffAt hcb_nhds).differentiableAt (by simp)
    have hy2_d : DifferentiableAt ℝ y₂ z :=
      (hy2.contDiffOn.contDiffAt hcb_nhds).differentiableAt (by simp)
    have ha0_d : DifferentiableAt ℝ (a 0) z :=
      ((ha_holo 0).differentiableAt hnhds).restrictScalars ℝ
    have ha1_d : DifferentiableAt ℝ (a 1) z :=
      ((ha_holo 1).differentiableAt hnhds).restrictScalars ℝ
    have hev_a : (fun w ↦ y₁ w * star (a 0 w) + y₂ w * star (a 1 w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hnhds] with w hw; exact ha_rel w hw
    have hdZ_a_rel : deriv y₁ z * star (a 0 z) + deriv y₂ z * star (a 1 z) = 0 := by
      have h0 : dZ (fun w ↦ y₁ w * star (a 0 w) + y₂ w * star (a 1 w)) z = 0 := by
        rw [dZ_congr_of_mem_ball hz hev_a, dZ_def, fderivWithin_of_mem_nhds hcb_nhds]; simp
      rw [dZ_add_of_mem_ball hz (hy1_d.fun_mul (differentiableAt_star ha0_d))
          (hy2_d.fun_mul (differentiableAt_star ha1_d)),
        dZ_mul_ball hz hy1_d (differentiableAt_star ha0_d),
        dZ_mul_ball hz hy2_d (differentiableAt_star ha1_d),
        dZ_holo_eq_deriv hy1.differentiableOn hz, dZ_holo_eq_deriv hy2.differentiableOn hz,
        dZ_star_of_mem_ball hz ha0_d, dZ_star_of_mem_ball hz ha1_d,
        dZBar_holo_eq_zero (ha_holo 0) hz, dZBar_holo_eq_zero (ha_holo 1) hz] at h0
      simpa only [star_zero, mul_zero, zero_add] using h0
    have hrel0 := ha_rel z hz
    have hstar0 : star (a j z) = 0 := by
      fin_cases j
      · change star (a 0 z) = 0
        linear_combination y₂ z * hdZ_a_rel - deriv y₂ z * hrel0 - hW_val z hz * star (a 0 z)
      · change star (a 1 z) = 0
        linear_combination -y₁ z * hdZ_a_rel + deriv y₁ z * hrel0 - hW_val z hz * star (a 1 z)
    simpa only [star_eq_zero] using hstar0
  -- Constant Hermitian matrix `H` with `pC z = star (Y₀ z) ⬝ᵥ H.mulVec (Y₀ z)`.
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => star (deriv (f 0) 0)
      | 0, 1 => star (deriv (f 1) 0)
      | 1, 0 => star (f 0 0)
      | 1, 1 => star (f 1 0)
  have hpC_H : ∀ z ∈ Metric.ball (0 : ℂ) 1, pC z = star (Y₀ z) ⬝ᵥ H.mulVec (Y₀ z) := by
    intro z hz
    have hf0 := holo_ode_unique_expansion hϕ (hf_holo 0) (hf_ode 0) hz
    have hf1 := holo_ode_unique_expansion hϕ (hf_holo 1) (hf_ode 1) hz
    have hc0 : c z 0 = star (f 0 z) := by simp [f]
    have hc1 : c z 1 = star (f 1 z) := by simp [f]
    rw [(hc_rel z hz).1, hc0, hc1, hf0, hf1]
    simp only [Y₀, H, y₁, y₂, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_add, star_mul]
    ring
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hc0_val : c 0 0 = dZ pC 0 ∧ c 0 1 = pC 0 := by
    have hr := hc_rel 0 h0_ball
    simp only [y₁, y₂, odeSeriesFun_zero, deriv_odeSeriesFun_zero hϕ,
      one_mul, zero_mul, zero_add, add_zero] at hr
    exact ⟨hr.2.symm, hr.1.symm⟩
  have hH11 : H 1 1 = pC 0 := by
    have : star (f 1 0) = pC 0 := by simpa [f] using hc0_val.2
    simpa [H] using this
  have hH10 : H 1 0 = dZ pC 0 := by
    have : star (f 0 0) = dZ pC 0 := by simpa [f] using hc0_val.1
    simpa [H] using this
  have hH01 : H 0 1 = dZBar pC 0 := by
    have h0 := hdZBar_p 0 h0_ball
    simp only [y₁, y₂, odeSeriesFun_zero, one_mul, zero_mul, zero_add] at h0
    simpa [H] using h0.symm
  have hH00 : H 0 0 = dZBar (dZ pC) 0 := by
    have hnhds := Metric.isOpen_ball.mem_nhds h0_ball
    have hcb_nhds := closedBall_mem_nhds_of_mem_ball h0_ball
    have hy1_d : DifferentiableAt ℝ y₁ 0 :=
      (hy1.contDiffOn.contDiffAt hcb_nhds).differentiableAt (by simp)
    have hy2_d : DifferentiableAt ℝ y₂ 0 :=
      (hy2.contDiffOn.contDiffAt hcb_nhds).differentiableAt (by simp)
    have hdf0_d : DifferentiableAt ℝ (deriv (f 0)) 0 :=
      (((hf_holo 0).deriv Metric.isOpen_ball).differentiableAt hnhds).restrictScalars ℝ
    have hdf1_d : DifferentiableAt ℝ (deriv (f 1)) 0 :=
      (((hf_holo 1).deriv Metric.isOpen_ball).differentiableAt hnhds).restrictScalars ℝ
    have hev_dp : dZBar pC =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ y₁ w * star (deriv (f 0) w) + y₂ w * star (deriv (f 1) w) := by
      filter_upwards [hnhds] with w hw; exact hdZBar_p w hw
    have hcomm : dZBar (dZ pC) 0 = dZ (dZBar pC) 0 := by
      have hsymm : ContDiffAt ℝ 2 pC 0 := (hpC_cd.contDiffAt hcb_nhds).of_le (by simp)
      have hsymm' := hsymm.isSymmSndFDerivAt (by simp)
      have hdf := (hsymm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hev1 : dZ pC =ᶠ[𝓝 (0 : ℂ)]
          fun w ↦ (2 : ℂ)⁻¹ * fderiv ℝ pC w 1 +
            (-(2 : ℂ)⁻¹ * Complex.I) * fderiv ℝ pC w Complex.I := by
        filter_upwards [hnhds] with w hw
        rw [dZ_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw)]; ring
      have hev2 : dZBar pC =ᶠ[𝓝 (0 : ℂ)]
          fun w ↦ (2 : ℂ)⁻¹ * fderiv ℝ pC w 1 +
            ((2 : ℂ)⁻¹ * Complex.I) * fderiv ℝ pC w Complex.I := by
        filter_upwards [hnhds] with w hw
        rw [dZBar_def, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem_ball hw)]; ring
      have hlin (a b v : ℂ) :
          fderiv ℝ (fun w ↦ a * fderiv ℝ pC w 1 + b * fderiv ℝ pC w Complex.I) 0 v =
            a * fderiv ℝ (fderiv ℝ pC) 0 v 1 + b * fderiv ℝ (fderiv ℝ pC) 0 v Complex.I := by
        have hd (w : ℂ) : DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ pC ζ w) 0 :=
          hdf.clm_apply (differentiableAt_const w)
        have hv (w : ℂ) :
            fderiv ℝ (fun ζ ↦ fderiv ℝ pC ζ w) 0 v = fderiv ℝ (fderiv ℝ pC) 0 v w := by
          rw [fderiv_clm_apply hdf (differentiableAt_const w)]; simp
        rw [fderiv_fun_add ((hd 1).const_mul a) ((hd Complex.I).const_mul b),
          add_apply, fderiv_const_mul (hd 1), fderiv_const_mul (hd Complex.I),
          smul_apply, smul_apply, hv 1, hv Complex.I, smul_eq_mul, smul_eq_mul]
      rw [dZBar_congr_of_mem_ball h0_ball hev1, dZ_congr_of_mem_ball h0_ball hev2,
        dZBar_def, dZ_def, fderivWithin_of_mem_nhds hcb_nhds, fderivWithin_of_mem_nhds hcb_nhds,
        hlin _ _ 1, hlin _ _ Complex.I, hlin _ _ 1, hlin _ _ Complex.I, hsymm' 1 Complex.I]
      ring
    have h0 : dZ (dZBar pC) 0 =
        deriv y₁ 0 * star (deriv (f 0) 0) + deriv y₂ 0 * star (deriv (f 1) 0) := by
      rw [dZ_congr_of_mem_ball h0_ball hev_dp,
        dZ_add_of_mem_ball h0_ball (hy1_d.fun_mul (differentiableAt_star hdf0_d))
          (hy2_d.fun_mul (differentiableAt_star hdf1_d)),
        dZ_mul_ball h0_ball hy1_d (differentiableAt_star hdf0_d),
        dZ_mul_ball h0_ball hy2_d (differentiableAt_star hdf1_d),
        dZ_holo_eq_deriv hy1.differentiableOn h0_ball,
        dZ_holo_eq_deriv hy2.differentiableOn h0_ball,
        dZ_star_of_mem_ball h0_ball hdf0_d, dZ_star_of_mem_ball h0_ball hdf1_d,
        dZBar_holo_eq_zero ((hf_holo 0).deriv Metric.isOpen_ball) h0_ball,
        dZBar_holo_eq_zero ((hf_holo 1).deriv Metric.isOpen_ball) h0_ball]
      simp
    simp only [y₁, y₂, deriv_odeSeriesFun_zero hϕ, one_mul, zero_mul, add_zero] at h0
    rw [hcomm, h0]
    simp [H]
  have hH_det : H.det = 1 / 4 := by
    rw [Matrix.det_fin_two, hH00, hH11, hH01, hH10]
    have hp := p_diff_identity hsol h0_ball
    change pC 0 * dZBar (dZ pC) 0 - dZ pC 0 * dZBar pC 0 = 1 / 4 at hp
    linear_combination hp
  have hH_herm : H.IsHermitian := by
    have hp_d : DifferentiableAt ℝ pC 0 :=
      (hpC_cd.contDiffAt (closedBall_mem_nhds_of_mem_ball h0_ball)).differentiableAt (by simp)
    have hconj01 : dZBar pC 0 = star (dZ pC 0) := by
      calc dZBar pC 0 = dZBar (fun w ↦ star (pC w)) 0 := by rw [hp_real]
        _ = star (dZ pC 0) := dZBar_star_of_mem_ball h0_ball hp_d
    have hH00_real : star (H 0 0) = H 0 0 := by
      have hp_id := p_diff_identity hsol h0_ball
      change pC 0 * dZBar (dZ pC) 0 - dZ pC 0 * dZBar pC 0 = 1 / 4 at hp_id
      rw [← hH00, ← hH11, ← hH10, ← hH01] at hp_id
      have hH11_real : star (H 1 1) = H 1 1 := by rw [hH11]; exact congrFun hp_real 0
      have hH10_star : star (H 1 0) = H 0 1 := by rw [hH01, hH10, hconj01]
      have hH01_star : star (H 0 1) = H 1 0 := by rw [hH01, hH10, hconj01, star_star]
      have h4 : star (4 : ℂ) = 4 := by simp
      have hp_star := congrArg star hp_id
      simp only [star_sub, star_mul, star_div₀, star_one, h4, hH11_real, hH10_star,
        hH01_star] at hp_star
      have hne : H 1 1 ≠ 0 := by
        rw [hH11]; exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      apply mul_right_cancel₀ hne
      linear_combination hp_star - hp_id
    ext i j
    fin_cases i <;> fin_cases j
    · exact hH00_real
    · simp [Matrix.conjTranspose_apply, hH01, hH10, hconj01]
    · simp [Matrix.conjTranspose_apply, hH01, hH10, hconj01]
    · change star (H 1 1) = H 1 1; rw [hH11]; exact congrFun hp_real 0
  have h2H_det : ((2 : ℂ) • H).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hH_det]; norm_num
  have h2H_psd : ((2 : ℂ) • H).PosSemidef := by
    have h2H_herm : ((2 : ℂ) • H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH_herm.eq]; simp
    rw [h2H_herm.posSemidef_iff_trace_nonneg_and_det_nonneg]
    have h00_im : (H 0 0).im = 0 :=
      Complex.conj_eq_iff_im.mp (congrFun (congrFun hH_herm.eq 0) 0)
    have h11_im : (H 1 1).im = 0 :=
      Complex.conj_eq_iff_im.mp (congrFun (congrFun hH_herm.eq 1) 1)
    have hH11_pos : 0 < (H 1 1).re := by rw [hH11]; exact Real.exp_pos (-u 0)
    have hH00_pos : 0 < (H 0 0).re := by
      have hdet_re := congrArg Complex.re hH_det
      rw [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, Complex.mul_re] at hdet_re
      have h01_eq : H 0 1 = star (H 1 0) := by
        simpa [Matrix.conjTranspose_apply] using congrArg star (congrFun (congrFun hH_herm.eq 1) 0)
      rw [h00_im, h11_im, h01_eq] at hdet_re
      simp only [mul_zero, sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im,
        neg_mul, sub_neg_eq_add, Complex.div_ofNat_re, Complex.one_re] at hdet_re
      nlinarith [sq_nonneg (H 1 0).re, sq_nonneg (H 1 0).im]
    refine ⟨?_, by rw [h2H_det]; exact zero_le_one⟩
    rw [Complex.le_def, Matrix.trace_smul, Matrix.trace_fin_two, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, h00_im, h11_im]
    simp only [Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, add_zero, mul_zero]
    exact ⟨by linarith, trivial⟩
  let B : Matrix (Fin 2) (Fin 2) ℂ := CFC.sqrt ((2 : ℂ) • H)
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ((2 : ℂ) • H))
  have hB_herm : Bᴴ = B := hB_psd.isHermitian.eq
  have hB_sq : Bᴴ * B = (2 : ℂ) • H := by
    rw [hB_herm]
    exact CFC.sqrt_mul_sqrt_self ((2 : ℂ) • H) (Matrix.nonneg_iff_posSemidef.mpr h2H_psd)
  have hB_det : B.det = 1 := by
    obtain ⟨t, ht0, ht⟩ := RCLike.nonneg_iff_exists_ofReal.mp h2H_psd.trace_nonneg
    have hs_pos : 0 < t + 2 := by linarith
    have hdet_plus_one : (((2 : ℂ) • H) + 1).det = (t + 2 : ℂ) := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
      have htr_expand : ((2 : ℂ) • H) 0 0 + ((2 : ℂ) • H) 1 1 = (t : ℂ) := by
        rw [Matrix.trace_fin_two] at ht; exact ht.symm
      have hdet_expand : ((2 : ℂ) • H) 0 0 * ((2 : ℂ) • H) 1 1 -
          ((2 : ℂ) • H) 0 1 * ((2 : ℂ) • H) 1 0 = 1 := by
        rw [Matrix.det_fin_two] at h2H_det; exact h2H_det
      linear_combination hdet_expand + htr_expand
    rw [show B = CFC.sqrt ((2 : ℂ) • H) from rfl, h2H_psd.sqrt_fin_two, ← ht, h2H_det]
    simp only [RCLike.ofReal_re, RCLike.re_to_complex, Complex.one_re, Real.sqrt_one, mul_one,
      one_smul]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.det_smul, Fintype.card_fin, hdet_plus_one]
    have hreal : (√(t + 2))⁻¹ ^ 2 * (t + 2) = 1 := by
      rw [inv_pow, Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  let Y : ℂ → Fin 2 → ℂ := fun z ↦ B.mulVec (Y₀ z)
  refine ⟨Y, isAInfty_matrix_mulVec hY₀, ?_, ?_⟩
  · intro z hz
    dsimp only [Y]
    rw [deriv_matrix_mulVec hY₀.differentiableOn hz, wronskianDet_mulVec, hB_det, one_mul, hW₀ z hz]
  · refine eqOn_closedBall_of_eqOn_ball
      ((contDiffOn_vecNormSq_of_isAInfty (isAInfty_matrix_mulVec hY₀)).continuousOn.div_const 2)
      (Real.continuous_exp.comp_continuousOn hsol.contDiffOn.continuousOn.neg) fun z hz ↦ ?_
    apply Complex.ofReal_injective
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, ← hermInner_self]
    have hdot : hermInner (Y z) (Y z) = star (Y₀ z) ⬝ᵥ (Bᴴ * B).mulVec (Y₀ z) := by
      dsimp only [Y]
      simp only [hermInner_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul]
      ring
    rw [hdot, hB_sq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hpC_H z hz]
    dsimp only [pC]
    ring

/-- **Robin boundary condition for the squared norm of a normalized lift**: if `u` solves the
Liouville--Robin problem with parameter `lam` and `|Y|² / 2 = e^{-u}` on `\overline{\mathbb{D}}`,
then `∂_ν(|Y|²) = λ |Y|² - 2` on `S¹`. -/
theorem radialDeriv_vecNormSq_of_lift {lam : ℝ} {u : ℂ → ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hsol : IsLiouvilleRobinSol lam u)
    (hnorm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, vecNormSq (Y z) / 2 = Real.exp (-u z)) :
    ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      radialDeriv (fun w ↦ vecNormSq (Y w)) z = lam * vecNormSq (Y z) - 2 := by
  intro z hz
  have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz
  have huniq : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) := by
    refine uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ?_
    rw [interior_closedBall (0 : ℂ) one_ne_zero]
    exact Metric.nonempty_ball.mpr zero_lt_one
  have heq : Set.EqOn (fun w ↦ vecNormSq (Y w)) (fun w ↦ 2 * Real.exp (-u w))
      (Metric.closedBall (0 : ℂ) 1) := fun w hw ↦ by linarith [hnorm w hw]
  have hfd_u : HasFDerivWithinAt u (fderivWithin ℝ u (Metric.closedBall (0 : ℂ) 1) z)
      (Metric.closedBall (0 : ℂ) 1) z :=
    (hsol.contDiffOn.differentiableOn (by simp) z hz_cb).hasFDerivWithinAt
  have hfd_g : HasFDerivWithinAt (fun w ↦ 2 * Real.exp (-u w))
      ((2 : ℝ) • (Real.exp (-u z) • (-fderivWithin ℝ u (Metric.closedBall (0 : ℂ) 1) z)))
      (Metric.closedBall (0 : ℂ) 1) z :=
    (hfd_u.neg.exp).const_mul 2
  have hrad : radialDeriv (fun w ↦ vecNormSq (Y w)) z =
      -2 * Real.exp (-u z) * radialDeriv u z := by
    rw [radialDeriv_def, fderivWithin_congr heq (heq hz_cb),
      hfd_g.fderivWithin (huniq z hz_cb), smul_apply, smul_apply, neg_apply,
      smul_eq_mul, smul_eq_mul, ← radialDeriv_def]
    ring
  have hexp_cancel : Real.exp (-u z) * Real.exp (u z) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hz_eq : vecNormSq (Y z) = 2 * Real.exp (-u z) := heq hz_cb
  rw [hrad, hsol.radialDeriv_eq hz, hz_eq]
  linear_combination -2 * hexp_cancel

/-- Projective coefficient identity: for any normalized holomorphic lift
`Y ∈ A^∞(\mathbb{D}; \mathbb{C}^2)` of a smooth Liouville-Robin solution `u`, the projective ODE
coefficient `q = \det(Y', Y'')` satisfies `q = -(u_{zz} - u_z²) = -\phi` on the closed unit disk
`\overline{\mathbb{D}}`. -/
theorem projCoeff_eq_neg_projPotential {lam : ℝ} {u : ℂ → ℝ} {Y : ℂ → Fin 2 → ℂ}
    (hsol : IsLiouvilleRobinSol lam u) (hY : IsAInfty Y)
    (hW : ∀ z ∈ Metric.ball (0 : ℂ) 1, wronskianDet (deriv Y z) (Y z) = 1)
    (hnorm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, vecNormSq (Y z) / 2 = Real.exp (-u z)) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z) =
        -projPotential u z := by
  refine eqOn_closedBall_of_eqOn_ball
    (isAInfty_wronskianDet hY.holoDerivWithin hY.holoDerivWithin.holoDerivWithin).continuousOn
    (isAInfty_projPotential hsol).neg.continuousOn fun z hz ↦ ?_
  have hnhds := Metric.isOpen_ball.mem_nhds hz
  have hcb := Metric.ball_subset_closedBall hz
  let pC : ℂ → ℂ := fun w ↦ (Real.exp (-u w) : ℂ)
  have hY_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun w ↦ Y w i) z := fun i ↦
    ((hY.eval i).differentiableOn.differentiableAt hnhds).restrictScalars ℝ
  have hYd_d : ∀ i : Fin 2, DifferentiableAt ℝ (deriv (fun w ↦ Y w i)) z := fun i ↦
    (((hY.eval i).differentiableOn.deriv Metric.isOpen_ball).differentiableAt
      hnhds).restrictScalars ℝ
  have hp_val_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      pC w = (2 : ℂ)⁻¹ * (Y w 0 * star (Y w 0) + Y w 1 * star (Y w 1)) := by
    intro w hw
    have hn := congrArg (fun r : ℝ ↦ (r : ℂ)) (hnorm w (Metric.ball_subset_closedBall hw))
    simp only [vecNormSq_def, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add,
      Complex.ofReal_pow, ← Complex.mul_conj'] at hn
    simp only [pC, Complex.star_def]
    linear_combination hn.symm
  have hdZp : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      dZ pC w = (2 : ℂ)⁻¹ * (deriv (fun ζ ↦ Y ζ 0) w * star (Y w 0) +
        deriv (fun ζ ↦ Y ζ 1) w * star (Y w 1)) := by
    intro w hw
    have hnhw := Metric.isOpen_ball.mem_nhds hw
    have hY0w : DifferentiableAt ℝ (fun ζ ↦ Y ζ 0) w :=
      ((hY.eval 0).differentiableOn.differentiableAt hnhw).restrictScalars ℝ
    have hY1w : DifferentiableAt ℝ (fun ζ ↦ Y ζ 1) w :=
      ((hY.eval 1).differentiableOn.differentiableAt hnhw).restrictScalars ℝ
    have hpw : pC =ᶠ[𝓝 w] fun ζ ↦ (2 : ℂ)⁻¹ *
        (Y ζ 0 * star (Y ζ 0) + Y ζ 1 * star (Y ζ 1)) := by
      filter_upwards [hnhw] with ζ hζ; exact hp_val_ball ζ hζ
    rw [dZ_congr_of_mem_ball hw hpw,
      dZ_const_mul_of_mem_ball _ hw
        ((hY0w.fun_mul (differentiableAt_star hY0w)).fun_add
          (hY1w.fun_mul (differentiableAt_star hY1w))),
      dZ_add_of_mem_ball hw (hY0w.fun_mul (differentiableAt_star hY0w))
        (hY1w.fun_mul (differentiableAt_star hY1w)),
      dZ_mul_ball hw hY0w (differentiableAt_star hY0w),
      dZ_mul_ball hw hY1w (differentiableAt_star hY1w),
      dZ_holo_eq_deriv (hY.eval 0).differentiableOn hw,
      dZ_holo_eq_deriv (hY.eval 1).differentiableOn hw,
      dZ_star_of_mem_ball hw hY0w, dZ_star_of_mem_ball hw hY1w,
      dZBar_holo_eq_zero (hY.eval 0).differentiableOn hw,
      dZBar_holo_eq_zero (hY.eval 1).differentiableOn hw]
    simp
  have hev_dp : dZ pC =ᶠ[𝓝 z] fun w ↦ (2 : ℂ)⁻¹ *
      (deriv (fun ζ ↦ Y ζ 0) w * star (Y w 0) + deriv (fun ζ ↦ Y ζ 1) w * star (Y w 1)) := by
    filter_upwards [hnhds] with w hw; exact hdZp w hw
  have hd2p : dZ (dZ pC) z = (2 : ℂ)⁻¹ *
      (iteratedDeriv 2 (fun ζ ↦ Y ζ 0) z * star (Y z 0) +
        iteratedDeriv 2 (fun ζ ↦ Y ζ 1) z * star (Y z 1)) := by
    rw [dZ_congr_of_mem_ball hz hev_dp,
      dZ_const_mul_of_mem_ball _ hz
        (((hYd_d 0).fun_mul (differentiableAt_star (hY_d 0))).fun_add
          ((hYd_d 1).fun_mul (differentiableAt_star (hY_d 1)))),
      dZ_add_of_mem_ball hz ((hYd_d 0).fun_mul (differentiableAt_star (hY_d 0)))
        ((hYd_d 1).fun_mul (differentiableAt_star (hY_d 1))),
      dZ_mul_ball hz (hYd_d 0) (differentiableAt_star (hY_d 0)),
      dZ_mul_ball hz (hYd_d 1) (differentiableAt_star (hY_d 1)),
      dZ_holo_eq_deriv ((hY.eval 0).differentiableOn.deriv Metric.isOpen_ball) hz,
      dZ_holo_eq_deriv ((hY.eval 1).differentiableOn.deriv Metric.isOpen_ball) hz,
      dZ_star_of_mem_ball hz (hY_d 0), dZ_star_of_mem_ball hz (hY_d 1),
      dZBar_holo_eq_zero (hY.eval 0).differentiableOn hz,
      dZBar_holo_eq_zero (hY.eval 1).differentiableOn hz, iteratedDeriv_two, iteratedDeriv_two]
    simp
  have hq_def : holoDerivWithin (holoDerivWithin Y) z =
      wronskianDet (holoDerivWithin Y z) (holoDerivWithin (holoDerivWithin Y) z) • Y z :=
    holoDerivWithin_two_eq_wronskianDet_smul hY hW hcb
  have hd2_comp : ∀ i : Fin 2,
      holoDerivWithin (holoDerivWithin Y) z i = iteratedDeriv 2 (fun ζ ↦ Y ζ i) z := by
    intro i
    rw [holoDerivWithin_apply_eq hY.holoDerivWithin hcb i,
      ← holoDerivWithin_two_eq_iteratedDeriv (hY.eval i) hz,
      holoDerivWithin_eq_deriv_of_mem_ball (hY.holoDerivWithin.eval i).differentiableOn hz,
      holoDerivWithin_eq_deriv_of_mem_ball (hY.eval i).holoDerivWithin.differentiableOn hz]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hnhds] with w hw
    exact holoDerivWithin_apply_eq hY (Metric.ball_subset_closedBall hw) i
  have hc0 := congrFun hq_def 0
  have hc1 := congrFun hq_def 1
  rw [hd2_comp 0, Pi.smul_apply, smul_eq_mul] at hc0
  rw [hd2_comp 1, Pi.smul_apply, smul_eq_mul] at hc1
  have hp_ode := p_zz_add_projPotential_mul hsol hz
  have hp_val := hp_val_ball z hz
  have hp_ne : (2 : ℂ)⁻¹ * (Y z 0 * star (Y z 0) + Y z 1 * star (Y z 1)) ≠ 0 := by
    rw [← hp_val]; exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  apply mul_right_cancel₀ hp_ne
  linear_combination -(2 : ℂ)⁻¹ * (hc0 * star (Y z 0) + hc1 * star (Y z 1)) - hd2p + hp_ode -
    hp_val * projPotential u z

end Papers.arxiv_2609_12847
