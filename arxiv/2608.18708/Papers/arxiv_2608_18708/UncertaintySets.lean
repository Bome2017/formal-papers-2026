module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, Francesca Giancola, Ivana
   Ljubić, Sara Mattia, "Modeling Network Congestion under Demand Uncertainty Using Wardrop
   Principles", arXiv:2608.18708, https://arxiv.org/abs/2608.18708. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2608_18708.Basic

import Mathlib.Topology.MetricSpace.Bounded


/-!
# Demand Uncertainty Sets: Budgeted, Ellipsoidal, and Symmetric Hose Models

This module formalizes the three demand uncertainty models of Section 5.3 of `arXiv:2608.18708`:
1. Budgeted ($\Gamma$-robust) uncertainty (`budgetedUncertainty`): nonemptiness, convexity,
   compactness, coordinatewise nonnegativity under `0 ≤ δ k ≤ dBar k`, and
   `HasUncertaintyAssumptions`.
2. Ellipsoidal uncertainty (`ellipsoidalUncertainty`) on `EuclideanSpace ℝ ι`: nonemptiness,
   convexity, compactness, exact nonnegativity threshold `mem_ellipsoidalUncertainty_nonneg_iff`
   (`ρ * δ k ≤ dBar k`), inclusions `budgetedUncertainty ⊆ ellipsoidalUncertainty` for `ρ = Γ` and
   `ρ = √Γ`, inscribed inclusions `ellipsoidalUncertainty ⊆ budgetedUncertainty` for
   `min 1 (Γ / √|K|)` and for `ρ = Γ / √|K|` when `0 ≤ Γ ≤ √|K|`, and counterexamples on `Fin 2`
   (`ellipsoidal_delta_le_dBar_not_nonneg`) and `Fin 4`
   (`ellipsoidal_not_subset_budgetedUncertainty_of_gt_sqrt`).
3. Symmetric hose uncertainty (`hoseUncertainty`): nonemptiness, convexity, compactness,
   coordinatewise nonnegativity, `HasUncertaintyAssumptions`, and the inclusion
   `budgetedUncertainty ⊆ hoseUncertainty` under `hoseBoundFromBudgeted`.

## Main declarations

- `Papers.arxiv_2608_18708.budgetedUncertainty`,
  `Papers.arxiv_2608_18708.budgetedUncertainty_nonempty`,
  `Papers.arxiv_2608_18708.convex_budgetedUncertainty`,
  `Papers.arxiv_2608_18708.isCompact_budgetedUncertainty`,
  `Papers.arxiv_2608_18708.budgetedUncertainty_nonneg`,
  `Papers.arxiv_2608_18708.hasUncertaintyAssumptions_budgetedUncertainty`.
- `Papers.arxiv_2608_18708.ellipsoidalUncertainty`,
  `Papers.arxiv_2608_18708.ellipsoidalUncertainty_nonempty`,
  `Papers.arxiv_2608_18708.convex_ellipsoidalUncertainty`,
  `Papers.arxiv_2608_18708.isCompact_ellipsoidalUncertainty`,
  `Papers.arxiv_2608_18708.mem_ellipsoidalUncertainty_nonneg_iff`,
  `Papers.arxiv_2608_18708.hasUncertaintyAssumptions_ellipsoidalUncertainty`,
  `Papers.arxiv_2608_18708.budgetedUncertainty_subset_ellipsoidalUncertainty`,
  `Papers.arxiv_2608_18708.budgetedUncertainty_subset_ellipsoidalUncertainty_sqrt`,
  `Papers.arxiv_2608_18708.ellipsoidalUncertainty_min_subset_budgetedUncertainty`,
  `Papers.arxiv_2608_18708.ellipsoidalUncertainty_subset_budgetedUncertainty`,
  `Papers.arxiv_2608_18708.ellipsoidal_not_subset_budgetedUncertainty_of_gt_sqrt`,
  `Papers.arxiv_2608_18708.ellipsoidal_delta_le_dBar_not_nonneg`.
- `Papers.arxiv_2608_18708.hoseUncertainty`,
  `Papers.arxiv_2608_18708.hoseUncertainty_nonempty`,
  `Papers.arxiv_2608_18708.convex_hoseUncertainty`,
  `Papers.arxiv_2608_18708.isCompact_hoseUncertainty`,
  `Papers.arxiv_2608_18708.hoseUncertainty_nonneg`,
  `Papers.arxiv_2608_18708.hasUncertaintyAssumptions_hoseUncertainty`,
  `Papers.arxiv_2608_18708.topDeviationSum`,
  `Papers.arxiv_2608_18708.hoseBoundFromBudgeted`,
  `Papers.arxiv_2608_18708.hoseBoundFromBudgeted_nonneg`,
  `Papers.arxiv_2608_18708.budgetedUncertainty_subset_hoseUncertainty`.

## Source correspondence

Corresponds to `arXiv:2608.18708` (`modeling-details.tex`):
- `\label{sec:uncertainty-set}`, `\label{eq:hose-uncertainty}`.

## Formalization Notes

- At `modeling-details.tex:332-334` (`arXiv:2608.18708`), Item `(ii)` states that for
  `ρ = Γ / √|K|` the ellipsoid is contained in `U_budget`. Because `eq:budget-uncertainty` enforces
  `z_k ∈ [-1, 1]` in addition to `∑_k |z_k| ≤ Γ`, the inclusion holds for `0 ≤ Γ ≤ √|K|` (and for
  radius `min 1 (Γ / √|K|)` across all `0 ≤ Γ`), whereas for `√|K| < Γ ≤ |K|` axis perturbations of
  length `Γ / √|K| > 1` exceed `[-1, 1]` (`ellipsoidalUncertainty_subset_budgetedUncertainty`,
  `ellipsoidal_not_subset_budgetedUncertainty_of_gt_sqrt`).
- At `modeling-details.tex:348-350` (`arXiv:2608.18708`), assuming `δ_k ≤ d̄_k` for all `k` is
  claimed to ensure `U_ellipsoid ⊆ ℝ^{|K|}_{≥ 0}` as in the budgeted case. When the ellipsoid radius
  satisfies `ρ > 1`, demands can become negative unless `ρ * δ_k ≤ d̄_k` holds for all `k`
  (`mem_ellipsoidalUncertainty_nonneg_iff`, `ellipsoidal_delta_le_dBar_not_nonneg`).
-/

public section

namespace Papers.arxiv_2608_18708

open Finset

/-! ### Demand Uncertainty Sets -/

section UncertaintySets

section Budgeted

private def perturbationAffineMap {ι : Type*} (dBar δ : ι → ℝ) : (ι → ℝ) →ᵃ[ℝ] (ι → ℝ) :=
  (LinearMap.pi fun k ↦ δ k • LinearMap.proj k).toAffineMap + AffineMap.const ℝ (ι → ℝ) dBar

private lemma perturbationAffineMap_apply {ι : Type*} (dBar δ z : ι → ℝ) (k : ι) :
    perturbationAffineMap dBar δ z k = dBar k + δ k * z k := by
  simp [perturbationAffineMap, add_comm]

private lemma perturbationAffineMap_continuous {ι : Type*} (dBar δ : ι → ℝ) :
    Continuous (perturbationAffineMap dBar δ) := by
  refine continuous_pi fun k ↦ ?_
  simp only [perturbationAffineMap_apply]
  exact continuous_const.add (continuous_const.mul (continuous_apply k))

variable {ι : Type*} [Fintype ι]

/-- Budgeted ($\Gamma$-robust) uncertainty set (`eq:budget-uncertainty`). -/
def budgetedUncertainty (dBar δ : ι → ℝ) (Γ : ℝ) : Set (ι → ℝ) :=
  {d | ∃ z : ι → ℝ, (∀ k, z k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ k, |z k| ≤ Γ) ∧
    ∀ k, d k = dBar k + δ k * z k}

/-- Definitional unfolding of `budgetedUncertainty`. -/
lemma budgetedUncertainty_def (dBar δ : ι → ℝ) (Γ : ℝ) :
    budgetedUncertainty dBar δ Γ =
      {d | ∃ z : ι → ℝ, (∀ k, z k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ k, |z k| ≤ Γ) ∧
        ∀ k, d k = dBar k + δ k * z k} := by
  rw [budgetedUncertainty]

/-- Membership characterization of `budgetedUncertainty`. -/
@[simp, grind =] lemma mem_budgetedUncertainty_iff (dBar δ : ι → ℝ) (Γ : ℝ) (d : ι → ℝ) :
    d ∈ budgetedUncertainty dBar δ Γ ↔
      ∃ z : ι → ℝ, (∀ k, z k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∑ k, |z k| ≤ Γ) ∧
        ∀ k, d k = dBar k + δ k * z k := by
  rw [budgetedUncertainty, Set.mem_ofPred_eq]

private lemma budgetedUncertainty_eq_image (dBar δ : ι → ℝ) (Γ : ℝ) :
    budgetedUncertainty dBar δ Γ =
      perturbationAffineMap dBar δ ''
        {z : ι → ℝ | (∀ k, z k ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ k, |z k| ≤ Γ} := by
  ext d
  simp only [mem_budgetedUncertainty_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz1, hz2, hd⟩
    exact ⟨z, ⟨hz1, hz2⟩, funext fun k ↦ by rw [perturbationAffineMap_apply, hd]⟩
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨z, hz1, hz2, fun k ↦ perturbationAffineMap_apply dBar δ z k⟩

/-- The nominal demand `dBar` belongs to `budgetedUncertainty dBar δ Γ` whenever `0 ≤ Γ`. -/
theorem budgetedUncertainty_nonempty (dBar δ : ι → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    (budgetedUncertainty dBar δ Γ).Nonempty := by
  refine ⟨dBar, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, fun k ↦ by simp⟩
  simpa using hΓ

/-- `budgetedUncertainty dBar δ Γ` is convex. -/
theorem convex_budgetedUncertainty (dBar δ : ι → ℝ) (Γ : ℝ) :
    Convex ℝ (budgetedUncertainty dBar δ Γ) := by
  rw [budgetedUncertainty_eq_image]
  refine Convex.affine_image (perturbationAffineMap dBar δ) ?_
  have hpi : {z : ι → ℝ | ∀ k, z k ∈ Set.Icc (-1 : ℝ) 1} =
      Set.univ.pi fun _ : ι ↦ Set.Icc (-1 : ℝ) 1 := by
    ext z; simp [Pi.le_def, forall_and]
  have h1 : Convex ℝ {z : ι → ℝ | ∀ k, z k ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [hpi]
    exact convex_pi fun (_ : ι) _ ↦ convex_Icc (-1 : ℝ) 1
  have h2 : Convex ℝ {z : ι → ℝ | ∑ k, |z k| ≤ Γ} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
    calc
      ∑ k : ι, |a * z₁ k + b * z₂ k| ≤ ∑ k : ι, (|a * z₁ k| + |b * z₂ k|) :=
        Finset.sum_le_sum fun k _ ↦ abs_add_le _ _
      _ = a * (∑ k : ι, |z₁ k|) + b * (∑ k : ι, |z₂ k|) := by
        simp_rw [Finset.sum_add_distrib, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
          ← Finset.mul_sum]
      _ ≤ a * Γ + b * Γ := by gcongr
      _ = Γ := by rw [← add_mul, hab, one_mul]
  exact h1.inter h2

/-- `budgetedUncertainty dBar δ Γ` is compact. -/
theorem isCompact_budgetedUncertainty (dBar δ : ι → ℝ) (Γ : ℝ) :
    IsCompact (budgetedUncertainty dBar δ Γ) := by
  rw [budgetedUncertainty_eq_image]
  have hpi : {z : ι → ℝ | ∀ k, z k ∈ Set.Icc (-1 : ℝ) 1} =
      Set.univ.pi fun _ : ι ↦ Set.Icc (-1 : ℝ) 1 := by
    ext z; simp [Pi.le_def, forall_and]
  have hbox : IsCompact {z : ι → ℝ | ∀ k, z k ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [hpi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {z : ι → ℝ | ∑ k, |z k| ≤ Γ} := by
    refine isClosed_le ?_ continuous_const
    exact continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).abs
  exact (hbox.inter_right hclosed).image (perturbationAffineMap_continuous dBar δ)

/-- Every realization in `budgetedUncertainty dBar δ Γ` is coordinatewise nonnegative whenever
`0 ≤ δ k ≤ dBar k` for all `k`. -/
theorem budgetedUncertainty_nonneg {dBar δ : ι → ℝ} {Γ : ℝ}
    (hδ0 : ∀ k, 0 ≤ δ k) (hδd : ∀ k, δ k ≤ dBar k)
    {d : ι → ℝ} (hd : d ∈ budgetedUncertainty dBar δ Γ) (k : ι) : 0 ≤ d k := by
  obtain ⟨z, hz, _, hdz⟩ := (mem_budgetedUncertainty_iff dBar δ Γ d).mp hd
  rw [hdz k]
  nlinarith [(hz k).1, hδ0 k, hδd k]

/-- When `N.uncertainty = budgetedUncertainty dBar δ Γ` with `0 ≤ Γ` and `0 ≤ δ k ≤ dBar k`,
`N` satisfies `HasUncertaintyAssumptions` (`as:uncertainty-set`). -/
theorem hasUncertaintyAssumptions_budgetedUncertainty {V : Type*} (N : TrafficNetwork V)
    {dBar δ : ↥N.commodities → ℝ} {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hδ0 : ∀ k, 0 ≤ δ k) (hδd : ∀ k, δ k ≤ dBar k)
    (hU : N.uncertainty = budgetedUncertainty dBar δ Γ) :
    HasUncertaintyAssumptions N := by
  rw [hasUncertaintyAssumptions_iff, hU]
  exact ⟨budgetedUncertainty_nonempty dBar δ hΓ, convex_budgetedUncertainty dBar δ Γ,
    isCompact_budgetedUncertainty dBar δ Γ, fun _ hd k ↦ budgetedUncertainty_nonneg hδ0 hδd hd k⟩

end Budgeted

section Ellipsoidal
variable {ι : Type*} [Fintype ι]

/-- Ellipsoidal uncertainty set (`eq:ellipsoid-uncertainty`) using the Euclidean `L²` norm
on `EuclideanSpace ℝ ι`. -/
def ellipsoidalUncertainty (dBar δ : ι → ℝ) (ρ : ℝ) : Set (ι → ℝ) :=
  {d | ∃ z : ι → ℝ, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ≤ ρ ∧
    ∀ k, d k = dBar k + δ k * z k}

/-- Definitional unfolding of `ellipsoidalUncertainty`. -/
lemma ellipsoidalUncertainty_def (dBar δ : ι → ℝ) (ρ : ℝ) :
    ellipsoidalUncertainty dBar δ ρ =
      {d | ∃ z : ι → ℝ, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ≤ ρ ∧
        ∀ k, d k = dBar k + δ k * z k} := by
  rw [ellipsoidalUncertainty]

/-- Membership characterization of `ellipsoidalUncertainty`. -/
@[simp, grind =] lemma mem_ellipsoidalUncertainty_iff (dBar δ : ι → ℝ) (ρ : ℝ) (d : ι → ℝ) :
    d ∈ ellipsoidalUncertainty dBar δ ρ ↔
      ∃ z : ι → ℝ, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ≤ ρ ∧
        ∀ k, d k = dBar k + δ k * z k := by
  rw [ellipsoidalUncertainty, Set.mem_ofPred_eq]

private noncomputable def ellipAffineMap (dBar δ : ι → ℝ) :
    EuclideanSpace ℝ ι →ᵃ[ℝ] (ι → ℝ) :=
  (perturbationAffineMap dBar δ).comp (EuclideanSpace.equiv ι ℝ).toLinearMap.toAffineMap

private lemma ellipAffineMap_apply (dBar δ : ι → ℝ) (w : EuclideanSpace ℝ ι) (k : ι) :
    ellipAffineMap dBar δ w k = dBar k + δ k * w k := by
  simp [ellipAffineMap, perturbationAffineMap_apply]

private lemma ellipsoidalUncertainty_eq_image (dBar δ : ι → ℝ) (ρ : ℝ) :
    ellipsoidalUncertainty dBar δ ρ =
      ellipAffineMap dBar δ '' Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ := by
  ext d
  simp only [mem_ellipsoidalUncertainty_iff, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, hd⟩
    refine ⟨WithLp.toLp 2 z, hz, funext fun k ↦ ?_⟩
    rw [ellipAffineMap_apply, hd]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.ofLp, by simpa using hw, fun k ↦ ?_⟩
    rw [ellipAffineMap_apply]

/-- The nominal demand `dBar` belongs to `ellipsoidalUncertainty dBar δ ρ` whenever `0 ≤ ρ`. -/
theorem ellipsoidalUncertainty_nonempty (dBar δ : ι → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (ellipsoidalUncertainty dBar δ ρ).Nonempty := by
  refine ⟨dBar, 0, ?_, fun k ↦ by simp⟩
  simpa using hρ

/-- `ellipsoidalUncertainty dBar δ ρ` is convex. -/
theorem convex_ellipsoidalUncertainty (dBar δ : ι → ℝ) (ρ : ℝ) :
    Convex ℝ (ellipsoidalUncertainty dBar δ ρ) := by
  rw [ellipsoidalUncertainty_eq_image]
  exact (convex_closedBall (0 : EuclideanSpace ℝ ι) ρ).affine_image (ellipAffineMap dBar δ)

/-- `ellipsoidalUncertainty dBar δ ρ` is compact. -/
theorem isCompact_ellipsoidalUncertainty (dBar δ : ι → ℝ) (ρ : ℝ) :
    IsCompact (ellipsoidalUncertainty dBar δ ρ) := by
  rw [ellipsoidalUncertainty_eq_image]
  have hcont : Continuous (ellipAffineMap dBar δ) :=
    (perturbationAffineMap_continuous dBar δ).comp (EuclideanSpace.equiv ι ℝ).continuous
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ ι) ρ).image hcont

/-- Exact nonnegativity characterization for `ellipsoidalUncertainty`: when `0 ≤ ρ` and
`0 ≤ δ k`, all demands in `ellipsoidalUncertainty dBar δ ρ` are nonnegative if and only if
`ρ * δ k ≤ dBar k` for every `k`. -/
theorem mem_ellipsoidalUncertainty_nonneg_iff {dBar δ : ι → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hδ : ∀ k, 0 ≤ δ k) :
    (∀ d ∈ ellipsoidalUncertainty dBar δ ρ, ∀ k, 0 ≤ d k) ↔ ∀ k, ρ * δ k ≤ dBar k := by
  classical
  constructor
  · intro hall k
    let w : EuclideanSpace ℝ ι := EuclideanSpace.single k (-ρ)
    let z : ι → ℝ := w.ofLp
    have hwnorm : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ≤ ρ := by
      have hsq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ^ 2 ≤ ρ ^ 2 := by
        have hw : (WithLp.toLp 2 z : EuclideanSpace ℝ ι) = w := rfl
        rw [hw, EuclideanSpace.real_norm_sq_eq]
        have hsum : (∑ j : ι, (w j) ^ 2) = (-ρ) ^ 2 := by
          rw [Finset.sum_eq_single k]
          · simp [w]
          · intro j _ hj; simp [w, hj]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        rw [hsum, neg_sq]
      exact (sq_le_sq₀ (norm_nonneg _) hρ).mp hsq
    have hmem : (fun j ↦ dBar j + δ j * z j) ∈ ellipsoidalUncertainty dBar δ ρ :=
      (mem_ellipsoidalUncertainty_iff dBar δ ρ _).mpr ⟨z, hwnorm, fun _ ↦ rfl⟩
    have hk := hall _ hmem k
    have hzk : z k = -ρ := by simp [z, w]
    rw [hzk] at hk
    linarith
  · intro hbound d hd k
    obtain ⟨z, hz, hdz⟩ := (mem_ellipsoidalUncertainty_iff dBar δ ρ d).mp hd
    have hzk : |z k| ≤ ρ := by
      have hle := PiLp.norm_apply_le (WithLp.toLp 2 z : EuclideanSpace ℝ ι) k
      exact le_trans (by simpa using hle) hz
    rw [hdz k]
    have hneg : -ρ ≤ z k := (abs_le.mp hzk).1
    nlinarith [hδ k, hbound k]

/-- When `N.uncertainty = ellipsoidalUncertainty dBar δ ρ` with `0 ≤ ρ`, `0 ≤ δ k`, and
`ρ * δ k ≤ dBar k`, `N` satisfies `HasUncertaintyAssumptions` (`as:uncertainty-set`). -/
theorem hasUncertaintyAssumptions_ellipsoidalUncertainty {V : Type*} (N : TrafficNetwork V)
    {dBar δ : ↥N.commodities → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hδ : ∀ k, 0 ≤ δ k) (hbound : ∀ k, ρ * δ k ≤ dBar k)
    (hU : N.uncertainty = ellipsoidalUncertainty dBar δ ρ) :
    HasUncertaintyAssumptions N := by
  rw [hasUncertaintyAssumptions_iff, hU]
  exact ⟨ellipsoidalUncertainty_nonempty dBar δ hρ, convex_ellipsoidalUncertainty dBar δ ρ,
    isCompact_ellipsoidalUncertainty dBar δ ρ,
    (mem_ellipsoidalUncertainty_nonneg_iff hρ hδ).mpr hbound⟩

/-- Inclusion of `budgetedUncertainty` into `ellipsoidalUncertainty` for `ρ = Γ`
(`modeling-details.tex:330-331`). -/
theorem budgetedUncertainty_subset_ellipsoidalUncertainty (dBar δ : ι → ℝ) (Γ : ℝ) :
    budgetedUncertainty dBar δ Γ ⊆ ellipsoidalUncertainty dBar δ Γ := by
  classical
  intro d hd
  obtain ⟨z, _, hsum, hdz⟩ := (mem_budgetedUncertainty_iff dBar δ Γ d).mp hd
  refine (mem_ellipsoidalUncertainty_iff dBar δ Γ d).mpr ⟨z, ?_, hdz⟩
  have hΓ : 0 ≤ Γ :=
    le_trans (Finset.sum_nonneg fun k _ ↦ abs_nonneg (z k)) hsum
  have hsq_sum : ∀ s : Finset ι, (∑ k ∈ s, (z k) ^ 2) ≤ (∑ k ∈ s, |z k|) ^ 2 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : 0 ≤ |z a| := abs_nonneg _
      have h2 : 0 ≤ ∑ k ∈ s, |z k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have ha2 : (z a) ^ 2 = |z a| ^ 2 := (sq_abs (z a)).symm
      nlinarith
  have hsq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ^ 2 ≤ Γ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine le_trans (hsq_sum Finset.univ) ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum 2
  exact (sq_le_sq₀ (norm_nonneg _) hΓ).mp hsq

/-- Inclusion of `budgetedUncertainty` into `ellipsoidalUncertainty` for `ρ = √Γ` (`0 ≤ Γ`)
(`modeling-details.tex:336-337`). -/
theorem budgetedUncertainty_subset_ellipsoidalUncertainty_sqrt (dBar δ : ι → ℝ) {Γ : ℝ}
    (hΓ : 0 ≤ Γ) :
    budgetedUncertainty dBar δ Γ ⊆ ellipsoidalUncertainty dBar δ (Real.sqrt Γ) := by
  intro d hd
  obtain ⟨z, hz, hsum, hdz⟩ := (mem_budgetedUncertainty_iff dBar δ Γ d).mp hd
  refine (mem_ellipsoidalUncertainty_iff dBar δ (Real.sqrt Γ) d).mpr ⟨z, ?_, hdz⟩
  have hsq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ^ 2 ≤ (Real.sqrt Γ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt hΓ]
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) hsum
    have habs : |z k| ≤ 1 := abs_le.mpr (hz k)
    calc
      ((WithLp.toLp 2 z : EuclideanSpace ℝ ι) k) ^ 2 = |z k| * |z k| := by
        simp [sq]
      _ ≤ 1 * |z k| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |z k| := one_mul _
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg Γ)).mp hsq

private lemma sq_sum_abs_le_card_mul_sum_sq (z : ι → ℝ) :
    (∑ k : ι, |z k|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ k : ι, (z k) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (|z i| - |z j|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner : ∀ i : ι, (∑ j : ι, (|z i| - |z j|) ^ 2) =
      (Fintype.card ι : ℝ) * (z i) ^ 2 -
        2 * |z i| * (∑ j : ι, |z j|) + ∑ j : ι, (z j) ^ 2 := fun i ↦ by
    have hcongr : ∀ j : ι, (|z i| - |z j|) ^ 2 =
        ((z i) ^ 2 - 2 * |z i| * |z j|) + (z j) ^ 2 := fun j ↦ by
      have hi : |z i| ^ 2 = (z i) ^ 2 := sq_abs (z i)
      have hj : |z j| ^ 2 = (z j) ^ 2 := sq_abs (z j)
      linarith [show (|z i| - |z j|) ^ 2 = |z i| ^ 2 - 2 * |z i| * |z j| + |z j| ^ 2 by ring]
    simp_rw [hcongr]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hnonneg
  rw [← Finset.mul_sum] at hnonneg
  nlinarith

/-- Inclusion of `ellipsoidalUncertainty` into `budgetedUncertainty` for the inscribed radius
`min 1 (Γ / √|K|)` across all `0 ≤ Γ` (`modeling-details.tex:332-334`). -/
theorem ellipsoidalUncertainty_min_subset_budgetedUncertainty [Nonempty ι]
    (dBar δ : ι → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    ellipsoidalUncertainty dBar δ (min 1 (Γ / Real.sqrt (Fintype.card ι))) ⊆
      budgetedUncertainty dBar δ Γ := by
  intro d hd
  obtain ⟨z, hz, hdz⟩ :=
    (mem_ellipsoidalUncertainty_iff dBar δ (min 1 (Γ / Real.sqrt (Fintype.card ι))) d).mp hd
  refine (mem_budgetedUncertainty_iff dBar δ Γ d).mpr ⟨z, fun k ↦ ?_, ?_, hdz⟩
  · have hzk : |z k| ≤ 1 := by
      have hle := PiLp.norm_apply_le (WithLp.toLp 2 z : EuclideanSpace ℝ ι) k
      exact le_trans (by simpa using hle) (le_trans hz (min_le_left _ _))
    exact abs_le.mp hzk
  · have hc_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr hc_pos
    have hz_div : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ≤ Γ / Real.sqrt (Fintype.card ι) :=
      le_trans hz (min_le_right _ _)
    have hnorm_sq : ∑ k : ι, (z k) ^ 2 ≤ (Γ / Real.sqrt (Fintype.card ι)) ^ 2 := by
      have hsq : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ ι)‖ ^ 2 ≤
          (Γ / Real.sqrt (Fintype.card ι)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz_div 2
      simpa [EuclideanSpace.real_norm_sq_eq] using hsq
    have hcs : (∑ k : ι, |z k|) ^ 2 ≤ Γ ^ 2 := by
      calc
        (∑ k : ι, |z k|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ k : ι, (z k) ^ 2 :=
          sq_sum_abs_le_card_mul_sum_sq z
        _ ≤ (Fintype.card ι : ℝ) * (Γ / Real.sqrt (Fintype.card ι)) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sq hc_pos.le
        _ = Γ ^ 2 := by
          rw [div_pow, Real.sq_sqrt hc_pos.le, mul_div_cancel₀ _ hc_pos.ne']
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hΓ).mp hcs

/-- Inclusion of `ellipsoidalUncertainty` into `budgetedUncertainty` for `ρ = Γ / √|K|` when
`0 ≤ Γ ≤ √|K|` (`modeling-details.tex:332-334`). -/
theorem ellipsoidalUncertainty_subset_budgetedUncertainty [Nonempty ι]
    (dBar δ : ι → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) (hΓ_le : Γ ≤ Real.sqrt (Fintype.card ι)) :
    ellipsoidalUncertainty dBar δ (Γ / Real.sqrt (Fintype.card ι)) ⊆
      budgetedUncertainty dBar δ Γ := by
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hmin : min 1 (Γ / Real.sqrt (Fintype.card ι)) = Γ / Real.sqrt (Fintype.card ι) :=
    min_eq_right ((div_le_one hsqrt_pos).mpr hΓ_le)
  simpa only [hmin] using ellipsoidalUncertainty_min_subset_budgetedUncertainty dBar δ hΓ

/-- Counterexample on `Fin 4` at budget `Γ = 3` (`√|K| = 2 < 3 ≤ 4 = |K|`) disproving the
unrestricted inclusion `U_ellipsoid(Γ / √|K|) ⊆ U_budget(Γ)` of `modeling-details.tex:332-334`
under all standing uncertainty-set assumptions. -/
theorem ellipsoidal_not_subset_budgetedUncertainty_of_gt_sqrt :
    let dBar : Fin 4 → ℝ := fun _ ↦ 2
    let δ : Fin 4 → ℝ := fun _ ↦ 1
    let Γ : ℝ := 3
    let ρ : ℝ := Γ / Real.sqrt (Fintype.card (Fin 4))
    0 ≤ Γ ∧ Γ ≤ Fintype.card (Fin 4) ∧ 0 < ρ ∧
      (∀ k, 0 < δ k ∧ δ k ≤ dBar k ∧ ρ * δ k ≤ dBar k) ∧
      ∃ d ∈ ellipsoidalUncertainty dBar δ ρ, d ∉ budgetedUncertainty dBar δ Γ := by
  dsimp only
  have hsqrt4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
    rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨by norm_num, by rw [Fintype.card_fin]; norm_num, by rw [hsqrt4]; norm_num,
    fun _ ↦ ⟨by norm_num, by norm_num, by rw [hsqrt4]; norm_num⟩,
    fun k ↦ if k = 0 then 7 / 2 else 2, ?_, ?_⟩
  · refine (mem_ellipsoidalUncertainty_iff _ _ _ _).mpr
      ⟨fun k ↦ if k = 0 then 3 / 2 else 0, ?_, fun k ↦ by
        by_cases hk : k = 0
        · simp [hk]; norm_num
        · simp [hk]⟩
    rw [hsqrt4]
    have hsq : ‖(WithLp.toLp 2 (fun k : Fin 4 ↦ if k = 0 then (3 / 2 : ℝ) else 0) :
        EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single (0 : Fin 4)]
      · norm_num
      · intro k _ hk
        change (if k = 0 then (3 / 2 : ℝ) else 0) ^ 2 = 0
        simp [hk]
      · intro h0
        exact False.elim (h0 (Finset.mem_univ 0))
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  · intro hmem
    obtain ⟨z, hz, _, hdz⟩ := (mem_budgetedUncertainty_iff _ _ _ _).mp hmem
    have hz0 := hdz 0
    simp only [↓reduceIte] at hz0
    linarith [(hz 0).2]

/-- Counterexample on `Fin 2` disproving the claim at `modeling-details.tex:348-350` that
`δ_k ≤ d̄_k` ensures `U_ellipsoid ⊆ ℝ^{|K|}_{≥ 0}` when `ρ > 1`. -/
theorem ellipsoidal_delta_le_dBar_not_nonneg :
    let dBar : Fin 2 → ℝ := ![1, 1]
    let δ : Fin 2 → ℝ := ![1, 1]
    let ρ : ℝ := 2
    (∀ k, 0 ≤ dBar k) ∧ (∀ k, 0 ≤ δ k) ∧ (∀ k, δ k ≤ dBar k) ∧ 0 < ρ ∧
      ∃ d ∈ ellipsoidalUncertainty dBar δ ρ, ∃ k, d k < 0 := by
  refine ⟨fun k ↦ by fin_cases k <;> norm_num, fun k ↦ by fin_cases k <;> norm_num,
    fun k ↦ by fin_cases k <;> norm_num, by norm_num, ![-1, 1], ?_, 0, by norm_num⟩
  refine (mem_ellipsoidalUncertainty_iff ![1, 1] ![1, 1] 2 ![-1, 1]).mpr ⟨![-2, 0], ?_, ?_⟩
  · have hsq : ‖(WithLp.toLp 2 (![-2, 0] : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
        (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  · intro k; fin_cases k <;> norm_num

end Ellipsoidal

section Hose
variable {V : Type*} [DecidableEq V]

/-- Symmetric hose uncertainty set (`eq:hose-uncertainty`). -/
def hoseUncertainty (commodities : Finset (V × V)) (b : V → ℝ) : Set (↥commodities → ℝ) :=
  {d | (∀ k, 0 ≤ d k) ∧
    ∀ v : V, (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d k else 0) ≤ b v}

/-- Definitional unfolding of `hoseUncertainty`. -/
lemma hoseUncertainty_def (commodities : Finset (V × V)) (b : V → ℝ) :
    hoseUncertainty commodities b =
      {d | (∀ k, 0 ≤ d k) ∧
        ∀ v : V, (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d k else 0) ≤ b v} := by
  rw [hoseUncertainty]

/-- Membership characterization of `hoseUncertainty`. -/
@[simp, grind =] lemma mem_hoseUncertainty_iff (commodities : Finset (V × V)) (b : V → ℝ)
    (d : ↥commodities → ℝ) :
    d ∈ hoseUncertainty commodities b ↔
      (∀ k, 0 ≤ d k) ∧
        ∀ v : V, (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d k else 0) ≤ b v := by
  rw [hoseUncertainty, Set.mem_ofPred_eq]

/-- The zero demand vector belongs to `hoseUncertainty commodities b` whenever `0 ≤ b v` for all
`v`. -/
theorem hoseUncertainty_nonempty (commodities : Finset (V × V)) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) : (hoseUncertainty commodities b).Nonempty := by
  refine ⟨0, fun _ ↦ le_rfl, fun v ↦ ?_⟩
  simpa using hb v

/-- `hoseUncertainty commodities b` is convex. -/
theorem convex_hoseUncertainty (commodities : Finset (V × V)) (b : V → ℝ) :
    Convex ℝ (hoseUncertainty commodities b) := by
  intro d₁ hd₁ d₂ hd₂ x y hx hy hxy
  rw [mem_hoseUncertainty_iff] at hd₁ hd₂ ⊢
  refine ⟨fun k ↦ add_nonneg (mul_nonneg hx (hd₁.1 k)) (mul_nonneg hy (hd₂.1 k)), fun v ↦ ?_⟩
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then x * d₁ k + y * d₂ k else 0) =
      x * (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d₁ k else 0) +
        y * (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d₂ k else 0) := by
    have hterm : ∀ k : ↥commodities,
        (if k.1.1 = v ∨ k.1.2 = v then x * d₁ k + y * d₂ k else 0) =
          x * (if k.1.1 = v ∨ k.1.2 = v then d₁ k else 0) +
            y * (if k.1.1 = v ∨ k.1.2 = v then d₂ k else 0) := fun k ↦ by
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  calc
    x * (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d₁ k else 0) +
        y * (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d₂ k else 0) ≤
        x * b v + y * b v := by
      gcongr
      · exact hd₁.2 v
      · exact hd₂.2 v
    _ = b v := by rw [← add_mul, hxy, one_mul]

/-- `hoseUncertainty commodities b` is compact. -/
theorem isCompact_hoseUncertainty (commodities : Finset (V × V)) (b : V → ℝ) :
    IsCompact (hoseUncertainty commodities b) := by
  have hbox : IsCompact (Set.pi Set.univ fun k : ↥commodities ↦ Set.Icc (0 : ℝ) (b k.1.1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : hoseUncertainty commodities b ⊆
      Set.pi Set.univ fun k : ↥commodities ↦ Set.Icc (0 : ℝ) (b k.1.1) := by
    intro d hd k _
    rw [mem_hoseUncertainty_iff] at hd
    refine ⟨hd.1 k, ?_⟩
    have hle : d k ≤ ∑ j : ↥commodities, if j.1.1 = k.1.1 ∨ j.1.2 = k.1.1 then d j else 0 := by
      have hterm : (if k.1.1 = k.1.1 ∨ k.1.2 = k.1.1 then d k else 0) = d k :=
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun j : ↥commodities ↦ if j.1.1 = k.1.1 ∨ j.1.2 = k.1.1 then d j else 0)
        (fun j _ ↦ by split_ifs <;> [exact hd.1 j; exact le_rfl]) (Finset.mem_univ k)
    exact hle.trans (hd.2 k.1.1)
  have hclosed : IsClosed (hoseUncertainty commodities b) := by
    have heq : hoseUncertainty commodities b =
        (⋂ k : ↥commodities, {d : ↥commodities → ℝ | 0 ≤ d k}) ∩
          (⋂ v : V, {d : ↥commodities → ℝ |
            (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d k else 0) ≤ b v}) := by
      ext d
      simp [mem_hoseUncertainty_iff]
    rw [heq]
    refine (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_iInter fun v ↦ isClosed_le ?_ continuous_const)
    exact continuous_finsetSum Finset.univ fun k _ ↦ by
      split_ifs <;> [exact continuous_apply k; exact continuous_const]
  exact hbox.of_isClosed_subset hclosed hsub

/-- Every demand in `hoseUncertainty commodities b` is coordinatewise nonnegative. -/
theorem hoseUncertainty_nonneg {commodities : Finset (V × V)} {b : V → ℝ}
    {d : ↥commodities → ℝ} (hd : d ∈ hoseUncertainty commodities b) (k : ↥commodities) :
    0 ≤ d k :=
  ((mem_hoseUncertainty_iff commodities b d).mp hd).1 k

/-- When `N.uncertainty = hoseUncertainty N.commodities b` with `∀ v, 0 ≤ b v`, `N` satisfies
`HasUncertaintyAssumptions` (`as:uncertainty-set`). -/
theorem hasUncertaintyAssumptions_hoseUncertainty (N : TrafficNetwork V) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (hU : N.uncertainty = hoseUncertainty N.commodities b) :
    HasUncertaintyAssumptions N := by
  rw [hasUncertaintyAssumptions_iff, hU]
  exact ⟨hoseUncertainty_nonempty N.commodities hb, convex_hoseUncertainty N.commodities b,
    isCompact_hoseUncertainty N.commodities b, fun _ hd k ↦ hoseUncertainty_nonneg hd k⟩

/-- Sum of the `min Γ S.card` largest values of `δ` over `k ∈ S`, obtained by sorting the
multiset `S.1.map δ` in non-increasing order (`modeling-details.tex:380-386`). -/
noncomputable def topDeviationSum {ι : Type*} (S : Finset ι) (δ : ι → ℝ) (Γ : ℕ) : ℝ :=
  (((S.1.map δ).sort (· ≥ ·)).take Γ).sum

/-- Definitional unfolding of `topDeviationSum`. -/
lemma topDeviationSum_def {ι : Type*} (S : Finset ι) (δ : ι → ℝ) (Γ : ℕ) :
    topDeviationSum S δ Γ = (((S.1.map δ).sort (· ≥ ·)).take Γ).sum := by
  rw [topDeviationSum]

private lemma sum_mul_le_topDeviationSum {ι : Type*} (S : Finset ι) (δ w : ι → ℝ) (Γ : ℕ)
    (hδ : ∀ k ∈ S, 0 ≤ δ k) (hw0 : ∀ k ∈ S, 0 ≤ w k) (hw1 : ∀ k ∈ S, w k ≤ 1)
    (hwsum : ∑ k ∈ S, w k ≤ (Γ : ℝ)) :
    ∑ k ∈ S, δ k * w k ≤ topDeviationSum S δ Γ := by
  classical
  let L : List ℝ := (S.1.map δ).sort (· ≥ ·)
  have hLperm : (L : Multiset ℝ) = S.1.map δ := Multiset.sort_eq _ _
  have hLlen : L.length = S.card := by
    rw [Multiset.length_sort, Multiset.card_map]; rfl
  rcases le_or_gt S.card Γ with hle | hlt
  · have htake : L.take Γ = L := List.take_of_length_le (hLlen ▸ hle)
    have hLsum : topDeviationSum S δ Γ = ∑ k ∈ S, δ k := by
      rw [topDeviationSum_def, htake, ← Multiset.sum_coe, hLperm]
      rfl
    rw [hLsum]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_of_le_one_right (hδ k hk) (hw1 k hk)
  · have hΓlt : Γ < L.length := hLlen ▸ hlt
    let t : ℝ := L[Γ]
    have ht_mem : t ∈ L := List.getElem_mem hΓlt
    have ht_nonneg : 0 ≤ t := by
      have ht_ms : t ∈ S.1.map δ := by
        rw [← hLperm]; exact Multiset.mem_coe.mpr ht_mem
      obtain ⟨k, hk, hkt⟩ := Multiset.mem_map.mp ht_ms
      exact hkt ▸ hδ k hk
    have hpair : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    have htake_ge : ∀ x ∈ L.take Γ, t ≤ x := by
      intro x hx
      obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
      have hilt : i < Γ := lt_of_lt_of_le hi (List.length_take_le _ _)
      rw [← hix, List.getElem_take]
      exact (List.pairwise_iff_getElem.mp hpair) i Γ (hilt.trans hΓlt) hΓlt hilt
    have hdrop_le : ∀ x ∈ L.drop Γ, x ≤ t := by
      intro x hx
      obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
      rw [← hjx, List.getElem_drop]
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [t]
      · have hjlt : Γ + j < L.length := by rw [List.length_drop] at hj; omega
        exact (List.pairwise_iff_getElem.mp hpair) Γ (Γ + j) hΓlt hjlt
          (Nat.lt_add_of_pos_right hjpos)
    have hpoint : ∑ k ∈ S, δ k * w k ≤
        t * (∑ k ∈ S, w k) + ∑ k ∈ S, max (δ k - t) 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rcases le_or_gt (δ k) t with hdt | hdt
      · rw [max_eq_right (sub_nonpos.mpr hdt), add_zero]
        exact mul_le_mul_of_nonneg_right hdt (hw0 k hk)
      · rw [max_eq_left (sub_nonneg.mpr hdt.le)]
        have hmul : (δ k - t) * w k ≤ δ k - t :=
          mul_le_of_le_one_right (sub_nonneg.mpr hdt.le) (hw1 k hk)
        linarith
    have hsum_excess : ∑ k ∈ S, max (δ k - t) 0 =
        ((L.take Γ).map fun x ↦ max (x - t) 0).sum +
          ((L.drop Γ).map fun x ↦ max (x - t) 0).sum := by
      have hlist : (S.1.map fun k ↦ max (δ k - t) 0) =
          ↑(L.map fun x ↦ max (x - t) 0) := by
        rw [← Multiset.map_coe, hLperm, Multiset.map_map]
        rfl
      change (S.1.map fun k ↦ max (δ k - t) 0).sum = _
      rw [hlist, Multiset.sum_coe]
      conv_lhs => rw [← List.take_append_drop Γ L, List.map_append, List.sum_append]
    have hdrop_zero : ((L.drop Γ).map fun x ↦ max (x - t) 0).sum = 0 :=
      List.sum_eq_zero fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact max_eq_right (sub_nonpos.mpr (hdrop_le x hx))
    have htake_sum : ((L.take Γ).map fun x ↦ max (x - t) 0).sum =
        (L.take Γ).sum - (Γ : ℝ) * t := by
      have hmap : (L.take Γ).map (fun x ↦ max (x - t) 0) = (L.take Γ).map (fun x ↦ x - t) :=
        List.map_congr_left fun x hx ↦ max_eq_left (sub_nonneg.mpr (htake_ge x hx))
      rw [hmap]
      have hlen : (L.take Γ).length = Γ := List.length_take_of_le hΓlt.le
      have hsub : ∀ l : List ℝ, (l.map (· - t)).sum = l.sum - (l.length : ℝ) * t := by
        intro l
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          rw [ih]
          ring
      rw [hsub, hlen]
    have htw : t * (∑ k ∈ S, w k) ≤ t * (Γ : ℝ) := mul_le_mul_of_nonneg_left hwsum ht_nonneg
    rw [hsum_excess, hdrop_zero, add_zero, htake_sum] at hpoint
    rw [topDeviationSum_def]
    linarith

/-- Symmetric hose node bounds `b_v` constructed from nominal demands `dBar`, maximum deviations
`δ`, and budget `Γ` (`modeling-details.tex:380-386`). -/
noncomputable def hoseBoundFromBudgeted (commodities : Finset (V × V))
    (dBar δ : ↥commodities → ℝ) (Γ : ℕ) (v : V) : ℝ :=
  let Kv : Finset ↥commodities := Finset.univ.filter fun k ↦ k.1.1 = v ∨ k.1.2 = v
  (∑ k ∈ Kv, dBar k) + topDeviationSum Kv δ Γ

/-- Definitional unfolding of `hoseBoundFromBudgeted`. -/
lemma hoseBoundFromBudgeted_def (commodities : Finset (V × V)) (dBar δ : ↥commodities → ℝ)
    (Γ : ℕ) (v : V) :
    hoseBoundFromBudgeted commodities dBar δ Γ v =
      (∑ k ∈ Finset.univ.filter (fun k : ↥commodities ↦ k.1.1 = v ∨ k.1.2 = v), dBar k) +
        topDeviationSum (Finset.univ.filter fun k : ↥commodities ↦ k.1.1 = v ∨ k.1.2 = v) δ
          Γ := by
  rw [hoseBoundFromBudgeted]

/-- Nonnegativity of `hoseBoundFromBudgeted` when `0 ≤ δ k ≤ dBar k`. -/
theorem hoseBoundFromBudgeted_nonneg (commodities : Finset (V × V))
    {dBar δ : ↥commodities → ℝ} (Γ : ℕ)
    (hδ0 : ∀ k, 0 ≤ δ k) (hδd : ∀ k, δ k ≤ dBar k) (v : V) :
    0 ≤ hoseBoundFromBudgeted commodities dBar δ Γ v := by
  rw [hoseBoundFromBudgeted_def]
  have hd0 : ∀ k, 0 ≤ dBar k := fun k ↦ (hδ0 k).trans (hδd k)
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ hd0 k) ?_
  rw [topDeviationSum_def]
  refine List.sum_nonneg fun y hy ↦ ?_
  have hy' : y ∈ (Finset.univ.filter fun k : ↥commodities ↦ k.1.1 = v ∨ k.1.2 = v).1.map δ :=
    (Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_take hy)
  obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hy'
  exact hδ0 k

/-- Inclusion `U_budget ⊆ U_hose` under the node bounds `hoseBoundFromBudgeted`
(`modeling-details.tex:389-391`). -/
theorem budgetedUncertainty_subset_hoseUncertainty (commodities : Finset (V × V))
    {dBar δ : ↥commodities → ℝ} (Γ : ℕ)
    (hδ0 : ∀ k, 0 ≤ δ k) (hδd : ∀ k, δ k ≤ dBar k) :
    budgetedUncertainty dBar δ (Γ : ℝ) ⊆
      hoseUncertainty commodities (hoseBoundFromBudgeted commodities dBar δ Γ) := by
  intro d hd
  rw [mem_hoseUncertainty_iff]
  refine ⟨fun k ↦ budgetedUncertainty_nonneg hδ0 hδd hd k, fun v ↦ ?_⟩
  obtain ⟨z, hz, hsum, hdz⟩ := (mem_budgetedUncertainty_iff dBar δ (Γ : ℝ) d).mp hd
  let Kv : Finset ↥commodities := Finset.univ.filter fun k ↦ k.1.1 = v ∨ k.1.2 = v
  have hfilter : (∑ k : ↥commodities, if k.1.1 = v ∨ k.1.2 = v then d k else 0) =
      ∑ k ∈ Kv, (dBar k + δ k * z k) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ hdz k
  rw [hfilter, Finset.sum_add_distrib, hoseBoundFromBudgeted_def]
  have hmul : ∑ k ∈ Kv, δ k * z k ≤ ∑ k ∈ Kv, δ k * |z k| :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (le_abs_self (z k)) (hδ0 k)
  have hwsum : ∑ k ∈ Kv, |z k| ≤ (Γ : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ abs_nonneg _).trans hsum
  have htop := sum_mul_le_topDeviationSum Kv δ (fun k ↦ |z k|) Γ (fun k _ ↦ hδ0 k)
    (fun k _ ↦ abs_nonneg _) (fun k _ ↦ abs_le.mpr (hz k)) hwsum
  gcongr
  exact hmul.trans htop

end Hose
end UncertaintySets

end Papers.arxiv_2608_18708
