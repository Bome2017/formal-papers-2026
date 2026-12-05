module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Yang, Yiran Wang, Shuai Li, Fujun
   Cao, Xuefei Yan, Junmin Liu, "From Simple to Complex: Curriculum-Guided Physics-Informed
   Neural Networks via Gaussian Mixture Models", arXiv:2605.19263 (v1),
   https://arxiv.org/abs/2605.19263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19263.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Constant-Objective Counterexample for the Uniform PL Unrolled Bound

Formal counterexample showing that when a time-varying objective is identically constant at the
reference level (`LTotal k θ = LStar`), the uniform Polyak--Łojasiewicz inequality holds vacuously
for arbitrary `μ > 0`, including `μ > L`, in which case `1 - η * μ` can be negative and both the
unrolled inequality and the geometric-series neighborhood bound fail at `k = 2`.

## Main declarations

- `Papers.arxiv_2605_19263.exists_pl_neighborhood_unrolled_counterexample`:
  concrete constant objective `LTotal k θ = 0` on `EuclideanSpace ℝ (Fin 1)` satisfying
  `IsSmoothTotalLoss 1 0`, `IsUniformPL 3 0`, `HasSummableDrift`, `HasBoundedDrift`, and
  `0 < η ≤ 1 / L`, yet violating both the unrolled inequality and the geometric-series neighborhood
  bound at iteration `k = 2` because `1 - η * μ = -2 < 0`.

## Related modules

See `Papers/arxiv_2605_19263/Convergence.lean` (`pl_le_smooth_of_exists_gt`,
`plGap_le_unrolled_of_le`, `plGap_le_unrolled_of_exists_gt`, `plGap_le_unrolled_max_zero`) for the
non-degenerate and unconditional formulations, and `Papers/arxiv_2605_19263/README.md` for
discussion.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2605_19263

/-- Counterexample to the literal unrolled and geometric-series Polyak--Łojasiewicz neighborhood
inequalities when `μ > L` on a constant objective `LTotal k θ = 0`: every standing hypothesis
(`IsSmoothTotalLoss`, `IsUniformPL`, `HasSummableDrift`, `HasBoundedDrift`, `0 < η ≤ 1 / L`)
holds, yet at `k = 2` both upper bounds evaluate to negative numbers (`-2` and `-1`) below
`plGap ... 2 = 0`. -/
theorem exists_pl_neighborhood_unrolled_counterexample :
    ∃ (L LInf μ LStar η ξBar : ℝ)
      (LTotal : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θ : ℕ → EuclideanSpace ℝ (Fin 1)) (ξ : ℕ → ℝ),
      0 < η ∧ η ≤ 1 / L ∧
      IsSmoothTotalLoss L LInf LTotal ∧
      IsUniformPL μ LStar LTotal ∧
      HasSummableDrift LTotal η θ ξ ∧
      HasBoundedDrift ξ ξBar ∧
      ¬ (plGap LTotal θ LStar 2 ≤
          (1 - η * μ) ^ 2 * plGap LTotal θ LStar 0 +
            ∑ t ∈ Finset.range 2, (1 - η * μ) ^ (2 - 1 - t) * ξ t) ∧
      ¬ (plGap LTotal θ LStar 2 ≤
          (1 - η * μ) ^ 2 * plGap LTotal θ LStar 0 +
            (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ 2)) := by
  let L : ℝ := 1
  let LInf : ℝ := 0
  let μ : ℝ := 3
  let LStar : ℝ := 0
  let η : ℝ := 1
  let ξBar : ℝ := 1
  let LTotal : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
  let θ : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let ξ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hgrad_at : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin 1), HasGradientAt (LTotal k) 0 x :=
    fun k x ↦ hasGradientAt_iff_hasFDerivAt.mpr
      ((hasFDerivAt_const (0 : ℝ) x).congr_fderiv (by ext w; simp))
  have hgrad : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin 1), gradient (LTotal k) x = 0 :=
    fun k x ↦ (hgrad_at k x).gradient
  have hsmooth : IsSmoothTotalLoss L LInf LTotal := by
    rw [isSmoothTotalLoss_iff]
    refine ⟨by norm_num, fun _ ↦ contDiff_const, fun k ↦ ?_, fun _ _ ↦ le_rfl⟩
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hgrad k x]
      exact hasGradientAt_iff_hasFDerivAt.mp (hgrad_at k x)
    · rw [hgrad k x, hgrad k y, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
  have hpl : IsUniformPL μ LStar LTotal := by
    rw [isUniformPL_iff]
    intro k
    rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨by norm_num, fun x ↦ ⟨le_rfl, ?_⟩⟩
    simp [LTotal, LStar]
  have hξ_sum : Summable ξ :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_singleton] at hk
      simp [ξ, hk]
  have hdrift : HasSummableDrift LTotal η θ ξ := by
    rw [hasSummableDrift_iff]
    refine ⟨isGDSequence_iff.mpr fun k ↦ ?_, fun k ↦ ?_, hξ_sum, fun k ↦ ?_⟩
    · simp [θ, hgrad]
    · dsimp [ξ]; split_ifs <;> norm_num
    · dsimp [LTotal, ξ]; split_ifs <;> norm_num
  have hbdd : HasBoundedDrift ξ ξBar := by
    rw [hasBoundedDrift_iff]
    refine ⟨by norm_num, fun k ↦ ?_⟩
    dsimp [ξ, ξBar]; split_ifs <;> norm_num
  have hgap2 : plGap LTotal θ LStar 2 = 0 := by simp [LTotal, LStar]
  have hgap0 : plGap LTotal θ LStar 0 = 0 := by simp [LTotal, LStar]
  have hdis1 : ¬ (plGap LTotal θ LStar 2 ≤
      (1 - η * μ) ^ 2 * plGap LTotal θ LStar 0 +
        ∑ t ∈ Finset.range 2, (1 - η * μ) ^ (2 - 1 - t) * ξ t) := by
    rw [hgap2, hgap0, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [η, μ, ξ]
  have hdis2 : ¬ (plGap LTotal θ LStar 2 ≤
      (1 - η * μ) ^ 2 * plGap LTotal θ LStar 0 +
        (ξBar / (η * μ)) * (1 - (1 - η * μ) ^ 2)) := by
    rw [hgap2, hgap0]
    norm_num [η, μ, ξBar]
  exact ⟨L, LInf, μ, LStar, η, ξBar, LTotal, θ, ξ, by norm_num, by norm_num,
    hsmooth, hpl, hdrift, hbdd, hdis1, hdis2⟩

end Papers.arxiv_2605_19263
