

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishan Kumar, Ishan Bajaj, "A Cubic
   Underestimator for Deterministic Global Optimization", arXiv:2610.33836,
   https://arxiv.org/abs/2610.33836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33836.CubicUnderestimator

/-!
# Pointwise and Hausdorff Convergence Analysis (`arxiv-2610.33836`)

Formalization of Section 4 of Krishan Kumar and Ishan Bajaj,
*A Cubic Underestimator for Deterministic Global Optimization* (`arXiv:2610.33836`):

1. **Pointwise convergence order and local cubic error**:
   `Optimization.HasPointwiseConvergenceOrder` and the pointwise two-sided and asymptotic
   `O(‖y - x‖ ^ 3)` error bounds (`Optimization.cubic_pointwise_error_bounds`,
   `Optimization.cubicUnderestimator_isBigO_cube`, `Optimization.cubicOverestimator_isBigO_cube`,
   `Optimization.cubic_lemma_two`).
2. **Sub-box pointwise error bounds and midpoint refinement**: supremum error bounds on arbitrary
   sub-boxes (`Optimization.cubic_subbox_sup_error_le`), the midpoint factor improvement from
   `(L + Θ) / 6` to `(L + Θ) / 48` (`Optimization.cubic_subbox_midpoint_sup_error_le`), uniform
   order-3 pointwise convergence (`Optimization.cubic_scheme_pointwise_order_three_uniform`,
   `Optimization.cubic_scheme_pointwise_order_three`), and the midpoint pointwise convergence
   theorem (`Optimization.cubic_scheme_midpoint_pointwise_order_three`).
3. **Range, interval enclosure, and Hausdorff metric**: `Optimization.exactRange`,
   `Optimization.enclosureInterval`, nonemptiness, compactness, subset enclosure, the explicit
   Hausdorff distance identity on nonempty compact real sets
   (`Optimization.hausdorffDist_eq_max_sup_inf`), the nested-interval formula
   (`Optimization.hausdorffDist_Icc_eq`), and `Optimization.HasHausdorffConvergenceOrder`.
4. **Sub-box Hausdorff convergence and maximum separation**: Hausdorff order-3 bounds on arbitrary
   sub-boxes and midpoints (`Optimization.cubic_subbox_hausdorff_dist_le`,
   `Optimization.cubic_subbox_midpoint_hausdorff_dist_le`,
   `Optimization.cubic_scheme_hausdorff_order_three_uniform`,
   `Optimization.cubic_scheme_hausdorff_order_three`,
   `Optimization.cubic_scheme_midpoint_hausdorff_order_three`), together with the maximum-separation
   estimate on `P` (`Optimization.cubicUnderestimator_max_separation_le` and
   `Optimization.cubicUnderestimator_max_separation_le_sqrt`).
5. **Specialization `Θ = L` without edge-concavity**: order-3 pointwise and Hausdorff convergence
   with constants `L / 3` and midpoint `L / 24`
   (`Optimization.cubic_scheme_pointwise_order_three_of_eq_L`,
   `Optimization.cubic_scheme_hausdorff_order_three_of_eq_L`), illustrated on the counterexample
   quadratic-cubic box where edge-concavity fails
   (`Optimization.cubic_eq_L_witness_non_edgeConcave`).

## Main declarations

- Pointwise convergence and local cubic bounds: `Optimization.HasPointwiseConvergenceOrder`,
  `Optimization.hasPointwiseConvergenceOrder_def`,
  `Optimization.hasPointwiseConvergenceOrder_iff`,
  `Optimization.hasPointwiseConvergenceOrder_iff_forall`,
  `Optimization.cubic_pointwise_error_bounds`, `Optimization.cubicUnderestimator_isBigO_cube`,
  `Optimization.cubicOverestimator_isBigO_cube`, `Optimization.cubic_lemma_two`.
- Sub-box pointwise error and order-3 convergence: `Optimization.cubic_subbox_sup_error_le`,
  `Optimization.cubic_subbox_midpoint_sup_error_le`,
  `Optimization.cubic_scheme_pointwise_order_three_uniform`,
  `Optimization.cubic_scheme_pointwise_order_three_uniform_of_pos`,
  `Optimization.cubic_scheme_pointwise_order_three`,
  `Optimization.cubic_scheme_midpoint_pointwise_order_three`,
  `Optimization.cubic_scheme_midpoint_pointwise_order_three_of_pos`.
- Range, enclosure, and Hausdorff metric: `Optimization.exactRange`,
  `Optimization.exactRange_def`, `Optimization.enclosureInterval`,
  `Optimization.enclosureInterval_def`, `Optimization.nonempty_exactRange`,
  `Optimization.nonempty_enclosureInterval`, `Optimization.exactRange_subset_enclosureInterval`,
  `Optimization.isCompact_exactRange`, `Optimization.isCompact_enclosureInterval`,
  `Optimization.hausdorffDist_eq_max_sup_inf`, `Optimization.hausdorffDist_Icc_eq`,
  `Optimization.HasHausdorffConvergenceOrder`, `Optimization.hasHausdorffConvergenceOrder_def`,
  `Optimization.hasHausdorffConvergenceOrder_iff`.
- Hausdorff convergence and maximum separation: `Optimization.cubic_subbox_hausdorff_dist_le`,
  `Optimization.cubic_subbox_midpoint_hausdorff_dist_le`,
  `Optimization.cubic_scheme_hausdorff_order_three_uniform`,
  `Optimization.cubic_scheme_hausdorff_order_three`,
  `Optimization.cubic_scheme_midpoint_hausdorff_order_three`,
  `Optimization.cubicUnderestimator_max_separation_le`,
  `Optimization.cubicUnderestimator_max_separation_le_sqrt`.
- Specialization `Θ = L` and separation witness: `Optimization.cubic_subbox_sup_error_le_of_eq_L`,
  `Optimization.cubic_subbox_midpoint_sup_error_le_of_eq_L`,
  `Optimization.cubic_scheme_pointwise_order_three_of_eq_L`,
  `Optimization.cubic_subbox_hausdorff_dist_le_of_eq_L`,
  `Optimization.cubic_subbox_midpoint_hausdorff_dist_le_of_eq_L`,
  `Optimization.cubic_scheme_hausdorff_order_three_of_eq_L`,
  `Optimization.cubic_eq_L_witness_non_edgeConcave`.

## Source correspondence

From `Main_format.tex`:
- `\label{eq:schemes}`, `\label{ptcgs}`: `Optimization.HasPointwiseConvergenceOrder`.
- `\label{thm:pointwise}`, `\label{eq:MXbound}`:
  `Optimization.cubic_pointwise_error_bounds`, `Optimization.cubicUnderestimator_isBigO_cube`,
  `Optimization.cubicOverestimator_isBigO_cube`, `Optimization.cubic_lemma_two`.
- `\label{thmptcgs}`,
  `\label{eq:mxMxboundcgs1}`: `Optimization.cubic_subbox_sup_error_le`,
  `Optimization.cubic_scheme_pointwise_order_three_uniform`,
  `Optimization.cubic_scheme_pointwise_order_three`.
- `\label{rem:midpoint}`, `\label{eq:rmrkptcgs}`:
  `Optimization.cubic_subbox_midpoint_sup_error_le`,
  `Optimization.cubic_scheme_midpoint_pointwise_order_three`.
- `\label{hauscgsdef}`: `Optimization.exactRange`, `Optimization.enclosureInterval`,
  `Optimization.hausdorffDist_eq_max_sup_inf`, `Optimization.hausdorffDist_Icc_eq` (with
  `Metric.hausdorffDist_Icc`).
- `\label{hauscgs}`: `Optimization.HasHausdorffConvergenceOrder`.
- `\label{thm:hausdorff}`, `\label{eq:MxboundHsdrf}`:
  `Optimization.cubic_subbox_hausdorff_dist_le`,
  `Optimization.cubic_scheme_hausdorff_order_three_uniform`,
  `Optimization.cubic_scheme_hausdorff_order_three`.
- `\label{rem:hausdorff_midpoint}`: `Optimization.cubic_subbox_midpoint_hausdorff_dist_le`,
  `Optimization.cubic_scheme_midpoint_hausdorff_order_three`.
- `\label{prop:max_separation_cubic}`, `\label{eq:propdist}`:
  `Optimization.cubicUnderestimator_max_separation_le`,
  `Optimization.cubicUnderestimator_max_separation_le_sqrt`.
- Remark 4 (`Θ = L` without edge-concavity):
  `Optimization.cubic_scheme_pointwise_order_three_of_eq_L`,
  `Optimization.cubic_scheme_hausdorff_order_three_of_eq_L`,
  `Optimization.cubic_eq_L_witness_non_edgeConcave`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Optimization

/-! ### Pointwise Convergence Order and Local Cubic Error Bounds -/

section PointwiseConvergence

/-- An estimator scheme `(m, M)` over sub-boxes of `P` has pointwise convergence of order `γ` on
`P` if there exists `τ > 0` such that on every sub-box `Y ⊆ P`, both error functions `|f - m Y|`
and `|M Y - f|` are bounded above on `Y` with suprema at most `τ * Metric.diam (Y : Set _) ^ γ`. -/
def HasPointwiseConvergenceOrder {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (m M : Hyperbox n → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) : Prop :=
  ∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
    BddAbove ((fun y ↦ |f y - m Y y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    sSup ((fun y ↦ |f y - m Y y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ ∧
    BddAbove ((fun y ↦ |M Y y - f y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    sSup ((fun y ↦ |M Y y - f y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ

/-- Definitional unfolding of `Optimization.HasPointwiseConvergenceOrder`. -/
theorem hasPointwiseConvergenceOrder_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (m M : Hyperbox n → EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) :
    HasPointwiseConvergenceOrder f P m M γ =
      (∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
        BddAbove ((fun y ↦ |f y - m Y y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        sSup ((fun y ↦ |f y - m Y y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ ∧
        BddAbove ((fun y ↦ |M Y y - f y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        sSup ((fun y ↦ |M Y y - f y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ) := rfl

@[simp, grind =]
theorem hasPointwiseConvergenceOrder_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Hyperbox n} {m M : Hyperbox n → EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ} :
    HasPointwiseConvergenceOrder f P m M γ ↔
      ∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
        BddAbove ((fun y ↦ |f y - m Y y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        sSup ((fun y ↦ |f y - m Y y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ ∧
        BddAbove ((fun y ↦ |M Y y - f y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        sSup ((fun y ↦ |M Y y - f y|) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ := Iff.rfl

/-- Pointwise universal-quantifier equivalence for `Optimization.HasPointwiseConvergenceOrder`. -/
theorem hasPointwiseConvergenceOrder_iff_forall {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Hyperbox n} {m M : Hyperbox n → EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ} :
    HasPointwiseConvergenceOrder f P m M γ ↔
      ∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
        ∀ y ∈ Y,
          |f y - m Y y| ≤ τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ ∧
            |M Y y - f y| ≤ τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ := by
  rw [hasPointwiseConvergenceOrder_iff]
  constructor
  · rintro ⟨τ, hτ, hbound⟩
    refine ⟨τ, hτ, fun Y hYP y hy ↦ ?_⟩
    obtain ⟨hm_bdd, hm_sup, hM_bdd, hM_sup⟩ := hbound Y hYP
    exact ⟨(le_csSup hm_bdd ⟨y, hy, rfl⟩).trans hm_sup,
      (le_csSup hM_bdd ⟨y, hy, rfl⟩).trans hM_sup⟩
  · rintro ⟨τ, hτ, hpt⟩
    refine ⟨τ, hτ, fun Y hYP ↦ ?_⟩
    refine ⟨⟨τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ, ?_⟩,
      csSup_le (Y.nonempty.image _) ?_,
      ⟨τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ γ, ?_⟩,
      csSup_le (Y.nonempty.image _) ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact (hpt Y hYP y hy).1
    · rintro _ ⟨y, hy, rfl⟩; exact (hpt Y hYP y hy).1
    · rintro _ ⟨y, hy, rfl⟩; exact (hpt Y hYP y hy).2
    · rintro _ ⟨y, hy, rfl⟩; exact (hpt Y hYP y hy).2

/-- Two-sided pointwise cubic error bounds on a strict hyperbox `P` for both the cubic
underestimator and the cubic overestimator when `L ≤ Θ`. -/
theorem cubic_pointwise_error_bounds {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    (0 ≤ f y - cubicUnderestimator f P Θ x y ∧
        f y - cubicUnderestimator f P Θ x y ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3) ∧
      (0 ≤ cubicOverestimator f P Θ x y - f y ∧
        cubicOverestimator f P Θ x y - f y ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3) :=
  ⟨f_sub_cubicUnderestimator_bounds hP hLip hΘ hx hy,
    cubicOverestimator_sub_f_bounds hP hLip hΘ hx hy⟩

/-- Asymptotic `O(‖y - x‖ ^ 3)` error bound within `P` for `cubicUnderestimator`. -/
theorem cubicUnderestimator_isBigO_cube {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) :
    (fun y ↦ f y - cubicUnderestimator f P Θ x y)
      =O[𝓝[(P : Set (EuclideanSpace ℝ (Fin n)))] x] fun y ↦ ‖y - x‖ ^ 3 := by
  refine Asymptotics.IsBigO.of_bound ((L + Θ) / 6) ?_
  refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  exact abs_f_sub_cubicUnderestimator_le hP hLip hΘ hx hy

/-- Asymptotic `O(‖y - x‖ ^ 3)` error bound within `P` for `cubicOverestimator`. -/
theorem cubicOverestimator_isBigO_cube {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) :
    (fun y ↦ cubicOverestimator f P Θ x y - f y)
      =O[𝓝[(P : Set (EuclideanSpace ℝ (Fin n)))] x] fun y ↦ ‖y - x‖ ^ 3 := by
  refine Asymptotics.IsBigO.of_bound ((L + Θ) / 6) ?_
  refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  exact abs_cubicOverestimator_sub_f_le hP hLip hΘ hx hy

/-- Combined local cubic error characterization: pointwise two-sided cubic inequalities on `P`
and `O(‖y - x‖ ^ 3)` asymptotics within `P` for both cubic estimators. -/
theorem cubic_lemma_two {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) :
    (∀ y ∈ P,
        (0 ≤ f y - cubicUnderestimator f P Θ x y ∧
            f y - cubicUnderestimator f P Θ x y ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3) ∧
          (0 ≤ cubicOverestimator f P Θ x y - f y ∧
            cubicOverestimator f P Θ x y - f y ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3)) ∧
      ((fun y ↦ f y - cubicUnderestimator f P Θ x y)
        =O[𝓝[(P : Set (EuclideanSpace ℝ (Fin n)))] x] fun y ↦ ‖y - x‖ ^ 3) ∧
      ((fun y ↦ cubicOverestimator f P Θ x y - f y)
        =O[𝓝[(P : Set (EuclideanSpace ℝ (Fin n)))] x] fun y ↦ ‖y - x‖ ^ 3) :=
  ⟨fun _ hy ↦ cubic_pointwise_error_bounds hP hLip hΘ hx hy,
    cubicUnderestimator_isBigO_cube hP hLip hΘ hx,
    cubicOverestimator_isBigO_cube hP hLip hΘ hx⟩

end PointwiseConvergence

/-! ### Sub-Box Pointwise Error Bounds and Order-3 Convergence -/

section SubboxPointwise

private lemma subbox_abs_errors_le_of_dist_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P)
    {xY : EuclideanSpace ℝ (Fin n)} (hxY : xY ∈ Y) {r c : ℝ}
    (hr : ∀ y ∈ Y, ‖y - xY‖ ≤ r) (hc : c = ((L + Θ) / 6) * r ^ 3) :
    ∀ y ∈ Y,
      |f y - cubicUnderestimator f P Θ xY y| ≤ c ∧
        |cubicOverestimator f P Θ xY y - f y| ≤ c := by
  intro y hy
  have hLΘ : 0 ≤ (L + Θ) / 6 := by linarith [hLip.nonneg, hΘ]
  have hcube : ‖y - xY‖ ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (hr y hy) 3
  have hmul : ((L + Θ) / 6) * ‖y - xY‖ ^ 3 ≤ c := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left hcube hLΘ
  exact ⟨(abs_f_sub_cubicUnderestimator_le hP hLip hΘ (hYP hxY) (hYP hy)).trans hmul,
    (abs_cubicOverestimator_sub_f_le hP hLip hΘ (hYP hxY) (hYP hy)).trans hmul⟩

private lemma subbox_sup_errors_le_of_dist_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P)
    {xY : EuclideanSpace ℝ (Fin n)} (hxY : xY ∈ Y) {r c : ℝ}
    (hr : ∀ y ∈ Y, ‖y - xY‖ ≤ r) (hc : c = ((L + Θ) / 6) * r ^ 3) :
    sSup ((fun y ↦ |f y - cubicUnderestimator f P Θ xY y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤ c ∧
      sSup ((fun y ↦ |cubicOverestimator f P Θ xY y - f y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤ c := by
  have hpt := subbox_abs_errors_le_of_dist_le hP hLip hΘ hYP hxY hr hc
  exact ⟨csSup_le (Y.nonempty.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ (hpt y hy).1,
    csSup_le (Y.nonempty.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ (hpt y hy).2⟩

private lemma norm_sub_midpoint_le_half_diam_box {n : ℕ} (Y : Hyperbox n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    ‖y - Y.midpoint‖ ≤ Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) / 2 := by
  have hy' : y ∈ closedBox Y.lower Y.upper := by
    rwa [← Y.coe_eq_closedBox]
  have h := norm_sub_midpoint_le_half_diam Y.lower_le hy'
  rwa [← Y.midpoint_def, ← Y.coe_eq_closedBox] at h

/-- Supremum cubic error bound `((L + Θ) / 6) * Metric.diam (Y : Set _) ^ 3` on an arbitrary
sub-box `Y ⊆ P` with any expansion point `xY ∈ Y`. -/
theorem cubic_subbox_sup_error_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P)
    {xY : EuclideanSpace ℝ (Fin n)} (hxY : xY ∈ Y) :
    sSup ((fun y ↦ |f y - cubicUnderestimator f P Θ xY y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ((L + Θ) / 6) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 ∧
    sSup ((fun y ↦ |cubicOverestimator f P Θ xY y - f y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ((L + Θ) / 6) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
  subbox_sup_errors_le_of_dist_le hP hLip hΘ hYP hxY
    (fun y hy ↦ by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem Y.isBounded hy hxY)
    rfl

/-- Improved midpoint supremum cubic error bound `((L + Θ) / 48) * Metric.diam (Y : Set _) ^ 3` on
an arbitrary sub-box `Y ⊆ P`. -/
theorem cubic_subbox_midpoint_sup_error_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P) :
    sSup ((fun y ↦ |f y - cubicUnderestimator f P Θ Y.midpoint y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ((L + Θ) / 48) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 ∧
    sSup ((fun y ↦ |cubicOverestimator f P Θ Y.midpoint y - f y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ((L + Θ) / 48) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
  subbox_sup_errors_le_of_dist_le hP hLip hΘ hYP Y.midpoint_mem
    (fun _ hy ↦ norm_sub_midpoint_le_half_diam_box Y hy)
    (by ring)

/-- Uniform pointwise convergence of order three for cubic estimators over all sub-boxes `Y ⊆ P`
and all expansion points `xY ∈ Y`. -/
theorem cubic_scheme_pointwise_order_three_uniform {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) :
    ∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
      ∀ xY ∈ Y,
        sSup ((fun y ↦ |f y - cubicUnderestimator f P Θ xY y|) ''
            (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 ∧
        sSup ((fun y ↦ |cubicOverestimator f P Θ xY y - f y|) ''
            (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by
  let τ : ℝ := if 0 < L + Θ then (L + Θ) / 6 else 1
  have hτ_pos : 0 < τ := by dsimp [τ]; split_ifs with h <;> positivity
  have hτ_ge : (L + Θ) / 6 ≤ τ := by
    dsimp [τ]; split_ifs with h <;> linarith [hLip.nonneg, hΘ]
  refine ⟨τ, hτ_pos, fun Y hYP xY hxY ↦ ?_⟩
  have hsup := cubic_subbox_sup_error_le hP hLip hΘ hYP hxY
  have hd_nn : 0 ≤ Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
    pow_nonneg Metric.diam_nonneg 3
  exact ⟨hsup.1.trans (mul_le_mul_of_nonneg_right hτ_ge hd_nn),
    hsup.2.trans (mul_le_mul_of_nonneg_right hτ_ge hd_nn)⟩

/-- Uniform pointwise convergence of order three with explicit constant `(L + Θ) / 6` when
`0 < L + Θ`. -/
theorem cubic_scheme_pointwise_order_three_uniform_of_pos {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) (hpos : 0 < L + Θ) :
    0 < (L + Θ) / 6 ∧
      ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
        ∀ xY ∈ Y,
          sSup ((fun y ↦ |f y - cubicUnderestimator f P Θ xY y|) ''
              (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
            ((L + Θ) / 6) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 ∧
          sSup ((fun y ↦ |cubicOverestimator f P Θ xY y - f y|) ''
              (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
            ((L + Θ) / 6) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
  ⟨by positivity, fun _ hYP _ hxY ↦ cubic_subbox_sup_error_le hP hLip hΘ hYP hxY⟩

/-- For any expansion-point map `xOf` with `xOf Y ∈ Y` on sub-boxes `Y ⊆ P`, the resulting scheme
of cubic estimators has pointwise convergence of order `3` on `P`. -/
theorem cubic_scheme_pointwise_order_three {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) (xOf : Hyperbox n → EuclideanSpace ℝ (Fin n))
    (hxOf : ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P → xOf Y ∈ Y) :
    HasPointwiseConvergenceOrder f P
      (fun Y y ↦ cubicUnderestimator f P Θ (xOf Y) y)
      (fun Y y ↦ cubicOverestimator f P Θ (xOf Y) y) 3 := by
  rw [hasPointwiseConvergenceOrder_iff_forall]
  let τ : ℝ := if 0 < L + Θ then (L + Θ) / 6 else 1
  have hτ_pos : 0 < τ := by dsimp [τ]; split_ifs with h <;> positivity
  have hτ_ge : (L + Θ) / 6 ≤ τ := by
    dsimp [τ]; split_ifs with h <;> linarith [hLip.nonneg, hΘ]
  refine ⟨τ, hτ_pos, fun Y hYP y hy ↦ ?_⟩
  have hpt := subbox_abs_errors_le_of_dist_le hP hLip hΘ hYP (hxOf Y hYP)
    (fun z hz ↦ by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem Y.isBounded hz (hxOf Y hYP))
    rfl y hy
  have hd_nn : 0 ≤ Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
    pow_nonneg Metric.diam_nonneg 3
  have hrpow : Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ (3 : ℝ) =
      Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow]
  exact ⟨hpt.1.trans (mul_le_mul_of_nonneg_right hτ_ge hd_nn),
    hpt.2.trans (mul_le_mul_of_nonneg_right hτ_ge hd_nn)⟩

/-- Midpoint scheme pointwise convergence of order `3` on `P`. -/
theorem cubic_scheme_midpoint_pointwise_order_three {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) :
    HasPointwiseConvergenceOrder f P
      (fun Y y ↦ cubicUnderestimator f P Θ Y.midpoint y)
      (fun Y y ↦ cubicOverestimator f P Θ Y.midpoint y) 3 :=
  cubic_scheme_pointwise_order_three hP hLip hΘ Hyperbox.midpoint fun Y _ ↦ Y.midpoint_mem

/-- Midpoint scheme pointwise convergence of order `3` with explicit constant `(L + Θ) / 48` when
`0 < L + Θ`. -/
theorem cubic_scheme_midpoint_pointwise_order_three_of_pos {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) (hpos : 0 < L + Θ) :
    0 < (L + Θ) / 48 ∧
      ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
        sSup ((fun y ↦ |f y - cubicUnderestimator f P Θ Y.midpoint y|) ''
            (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          ((L + Θ) / 48) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 ∧
        sSup ((fun y ↦ |cubicOverestimator f P Θ Y.midpoint y - f y|) ''
            (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          ((L + Θ) / 48) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
  ⟨by positivity, fun _ hYP ↦ cubic_subbox_midpoint_sup_error_le hP hLip hΘ hYP⟩

end SubboxPointwise

/-! ### Exact Range, Enclosure Interval, and Hausdorff Metric -/

section HausdorffMetric

/-- Exact range interval `[sInf (f '' s), sSup (f '' s)]` of `f` over `s`. -/
def exactRange {α : Type*} (f : α → ℝ) (s : Set α) : Set ℝ :=
  Set.Icc (sInf (f '' s)) (sSup (f '' s))

/-- Definitional unfolding of `Optimization.exactRange`. -/
theorem exactRange_def {α : Type*} (f : α → ℝ) (s : Set α) :
    exactRange f s = Set.Icc (sInf (f '' s)) (sSup (f '' s)) := rfl

/-- Interval enclosure `[sInf (m '' s), sSup (M '' s)]` produced by `(m, M)` over `s`. -/
def enclosureInterval {α : Type*} (m M : α → ℝ) (s : Set α) : Set ℝ :=
  Set.Icc (sInf (m '' s)) (sSup (M '' s))

/-- Definitional unfolding of `Optimization.enclosureInterval`. -/
theorem enclosureInterval_def {α : Type*} (m M : α → ℝ) (s : Set α) :
    enclosureInterval m M s = Set.Icc (sInf (m '' s)) (sSup (M '' s)) := rfl

/-- Nonemptiness of `Optimization.exactRange f s` when `s` is nonempty and `f '' s` is bounded. -/
theorem nonempty_exactRange {α : Type*} {f : α → ℝ} {s : Set α}
    (hs : s.Nonempty) (hbb : BddBelow (f '' s)) (hba : BddAbove (f '' s)) :
    (exactRange f s).Nonempty := by
  rw [exactRange_def]
  exact Set.nonempty_Icc.mpr (csInf_le_csSup (hs.image f) hbb hba)

/-- Nonemptiness of `Optimization.enclosureInterval m M s` when `m ≤ M` on nonempty `s` and the
respective lower and upper images are bounded. -/
theorem nonempty_enclosureInterval {α : Type*} {m M : α → ℝ} {s : Set α}
    (hs : s.Nonempty) (hbb : BddBelow (m '' s)) (hba : BddAbove (M '' s))
    (hmM : ∀ y ∈ s, m y ≤ M y) :
    (enclosureInterval m M s).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hs
  rw [enclosureInterval_def]
  exact Set.nonempty_Icc.mpr
    ((csInf_le hbb ⟨y₀, hy₀, rfl⟩).trans ((hmM y₀ hy₀).trans (le_csSup hba ⟨y₀, hy₀, rfl⟩)))

/-- Whenever `m ≤ f ≤ M` on nonempty `s`, `m '' s` is bounded below, and `M '' s` is bounded
above, `exactRange f s` is contained in `enclosureInterval m M s`. -/
theorem exactRange_subset_enclosureInterval {α : Type*} {f m M : α → ℝ} {s : Set α}
    (hs : s.Nonempty) (hbb : BddBelow (m '' s)) (hba : BddAbove (M '' s))
    (hm : ∀ y ∈ s, m y ≤ f y) (hM : ∀ y ∈ s, f y ≤ M y) :
    exactRange f s ⊆ enclosureInterval m M s := by
  rw [exactRange_def, enclosureInterval_def]
  exact Set.Icc_subset_Icc
    (le_csInf (hs.image f) fun _ ⟨y, hy, hy_eq⟩ ↦
      hy_eq ▸ (csInf_le hbb ⟨y, hy, rfl⟩).trans (hm y hy))
    (csSup_le (hs.image f) fun _ ⟨y, hy, hy_eq⟩ ↦
      hy_eq ▸ (hM y hy).trans (le_csSup hba ⟨y, hy, rfl⟩))

/-- Compactness of `Optimization.exactRange f s`. -/
theorem isCompact_exactRange {α : Type*} (f : α → ℝ) (s : Set α) :
    IsCompact (exactRange f s) := by
  rw [exactRange_def]
  exact isCompact_Icc

/-- Compactness of `Optimization.enclosureInterval m M s`. -/
theorem isCompact_enclosureInterval {α : Type*} (m M : α → ℝ) (s : Set α) :
    IsCompact (enclosureInterval m M s) := by
  rw [enclosureInterval_def]
  exact isCompact_Icc

/-- Equivalence between `Metric.hausdorffDist A B` and the symmetric `max`-`sup`-`inf` absolute
distance formula on nonempty compact subsets `A, B ⊆ ℝ`. -/
theorem hausdorffDist_eq_max_sup_inf {A B : Set ℝ}
    (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) :
    Metric.hausdorffDist A B =
      max (sSup ((fun a ↦ sInf ((fun b ↦ |a - b|) '' B)) '' A))
        (sSup ((fun b ↦ sInf ((fun a ↦ |a - b|) '' A)) '' B)) := by
  have hinf_B : ∀ a : ℝ, sInf ((fun b ↦ |a - b|) '' B) = Metric.infDist a B := fun a ↦ by
    have hEq : (fun b ↦ |a - b|) '' B = (dist a ·) '' B := by
      ext r; simp only [mem_image, Real.dist_eq]
    rw [hEq]
    exact (Metric.isGLB_infDist hBne).csInf_eq (hBne.image _)
  have hinf_A : ∀ b : ℝ, sInf ((fun a ↦ |a - b|) '' A) = Metric.infDist b A := fun b ↦ by
    have hEq : (fun a ↦ |a - b|) '' A = (dist b ·) '' A := by
      ext r; simp only [mem_image, Real.dist_eq, abs_sub_comm]
    rw [hEq]
    exact (Metric.isGLB_infDist hAne).csInf_eq (hAne.image _)
  have hS1_eq : (fun a ↦ sInf ((fun b ↦ |a - b|) '' B)) '' A =
      (fun a ↦ Metric.infDist a B) '' A :=
    Set.image_congr fun a _ ↦ hinf_B a
  have hS2_eq : (fun b ↦ sInf ((fun a ↦ |a - b|) '' A)) '' B =
      (fun b ↦ Metric.infDist b A) '' B :=
    Set.image_congr fun b _ ↦ hinf_A b
  rw [hS1_eq, hS2_eq]
  have hbdd1 : BddAbove ((fun a ↦ Metric.infDist a B) '' A) :=
    (hA.image (Metric.continuous_infDist_pt B)).bddAbove
  have hbdd2 : BddAbove ((fun b ↦ Metric.infDist b A) '' B) :=
    (hB.image (Metric.continuous_infDist_pt A)).bddAbove
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hA.isBounded hB.isBounded
  refine le_antisymm ?_ ?_
  · obtain ⟨a₀, ha₀⟩ := hAne
    have h0 : 0 ≤ max (sSup ((fun a ↦ Metric.infDist a B) '' A))
        (sSup ((fun b ↦ Metric.infDist b A) '' B)) :=
      le_max_of_le_left (Metric.infDist_nonneg.trans (le_csSup hbdd1 ⟨a₀, ha₀, rfl⟩))
    refine Metric.hausdorffDist_le_of_infDist h0 ?_ ?_
    · exact fun a ha ↦ le_max_of_le_left (le_csSup hbdd1 ⟨a, ha, rfl⟩)
    · exact fun b hb ↦ le_max_of_le_right (le_csSup hbdd2 ⟨b, hb, rfl⟩)
  · refine max_le ?_ ?_
    · refine csSup_le (hAne.image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      exact Metric.infDist_le_hausdorffDist_of_mem ha hfin
    · refine csSup_le (hBne.image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      rw [Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hb (by rwa [Metric.hausdorffEDist_comm])

/-- Exact endpoint-difference formula for the Hausdorff distance between `exactRange f s` and
`enclosureInterval m M s` when `m ≤ f ≤ M` on nonempty `s`. -/
theorem hausdorffDist_Icc_eq {α : Type*} {f m M : α → ℝ} {s : Set α}
    (hs : s.Nonempty) (hbbf : BddBelow (f '' s)) (hbaf : BddAbove (f '' s))
    (hbbm : BddBelow (m '' s)) (hbaM : BddAbove (M '' s))
    (hm : ∀ y ∈ s, m y ≤ f y) (hM : ∀ y ∈ s, f y ≤ M y) :
    Metric.hausdorffDist (exactRange f s) (enclosureInterval m M s) =
      max (sInf (f '' s) - sInf (m '' s)) (sSup (M '' s) - sSup (f '' s)) := by
  have ha : sInf (f '' s) ≤ sSup (f '' s) := csInf_le_csSup (hs.image f) hbbf hbaf
  have hba : sInf (m '' s) ≤ sInf (f '' s) :=
    le_csInf (hs.image f) fun _ ⟨y, hy, hy_eq⟩ ↦
      hy_eq ▸ (csInf_le hbbm ⟨y, hy, rfl⟩).trans (hm y hy)
  have hab : sSup (f '' s) ≤ sSup (M '' s) :=
    csSup_le (hs.image f) fun _ ⟨y, hy, hy_eq⟩ ↦
      hy_eq ▸ (hM y hy).trans (le_csSup hbaM ⟨y, hy, rfl⟩)
  rw [exactRange_def, enclosureInterval_def]
  exact Metric.hausdorffDist_Icc_of_subset ha hba hab

/-- An estimator scheme `(m, M)` over sub-boxes of `P` has Hausdorff convergence of order `β > 0`
on `P` if `0 < β` and there exists `τ > 0` such that on every sub-box `Y ⊆ P`, the range and
enclosure intervals are non-degenerate and satisfy
`Metric.hausdorffDist (exactRange f Y) (enclosureInterval (m Y) (M Y) Y) ≤ τ * Metric.diam Y ^ β`.
-/
def HasHausdorffConvergenceOrder {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (m M : Hyperbox n → EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ ∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
    BddBelow (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    BddAbove (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    BddBelow ((m Y) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    BddAbove ((M Y) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (enclosureInterval (m Y) (M Y) (Y : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
    Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
        (enclosureInterval (m Y) (M Y) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ β

/-- Definitional unfolding of `Optimization.HasHausdorffConvergenceOrder`. -/
theorem hasHausdorffConvergenceOrder_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Hyperbox n) (m M : Hyperbox n → EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) :
    HasHausdorffConvergenceOrder f P m M β =
      (0 < β ∧ ∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
        BddBelow (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        BddAbove (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        BddBelow ((m Y) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        BddAbove ((M Y) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (enclosureInterval (m Y) (M Y) (Y : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
        Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
            (enclosureInterval (m Y) (M Y) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ β) := rfl

@[simp, grind =]
theorem hasHausdorffConvergenceOrder_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : Hyperbox n} {m M : Hyperbox n → EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ} :
    HasHausdorffConvergenceOrder f P m M β ↔
      0 < β ∧ ∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
        BddBelow (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        BddAbove (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        BddBelow ((m Y) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        BddAbove ((M Y) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (enclosureInterval (m Y) (M Y) (Y : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
        Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
            (enclosureInterval (m Y) (M Y) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ β := Iff.rfl

end HausdorffMetric

/-! ### Hausdorff Convergence of Order Three and Maximum Separation -/

section HausdorffConvergence

private lemma subbox_cubic_hausdorff_aux {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P)
    {xY : EuclideanSpace ℝ (Fin n)} (hxY : xY ∈ Y) {r c : ℝ}
    (hr : ∀ y ∈ Y, ‖y - xY‖ ≤ r) (hc : c = ((L + Θ) / 6) * r ^ 3) :
    BddBelow (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    BddAbove (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    BddBelow ((cubicUnderestimator f P Θ xY) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    BddAbove ((cubicOverestimator f P Θ xY) '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ∧
    (enclosureInterval (cubicUnderestimator f P Θ xY)
      (cubicOverestimator f P Θ xY) (Y : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
    Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
        (enclosureInterval (cubicUnderestimator f P Θ xY)
          (cubicOverestimator f P Θ xY) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤ c := by
  let m := cubicUnderestimator f P Θ xY
  let M := cubicOverestimator f P Θ xY
  have hf_comp : IsCompact (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) :=
    Y.isCompact.image_of_continuousOn (hLip.contDiffOn.continuousOn.mono hYP)
  have hm_comp : IsCompact (m '' (Y : Set (EuclideanSpace ℝ (Fin n)))) :=
    Y.isCompact.image_of_continuousOn (continuous_cubicUnderestimator f P Θ xY).continuousOn
  have hM_comp : IsCompact (M '' (Y : Set (EuclideanSpace ℝ (Fin n)))) :=
    Y.isCompact.image_of_continuousOn (continuous_cubicOverestimator f P Θ xY).continuousOn
  have hbbf := hf_comp.bddBelow
  have hbaf := hf_comp.bddAbove
  have hbbm := hm_comp.bddBelow
  have hbaM := hM_comp.bddAbove
  have hm_le : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin n))), m y ≤ f y := fun _ hy ↦
    cubicUnderestimator_le hP hLip hΘ (hYP hxY) (hYP hy)
  have hM_ge : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin n))), f y ≤ M y := fun _ hy ↦
    le_cubicOverestimator hP hLip hΘ (hYP hxY) (hYP hy)
  have hmM : ∀ y ∈ (Y : Set (EuclideanSpace ℝ (Fin n))), m y ≤ M y := fun y hy ↦
    (hm_le y hy).trans (hM_ge y hy)
  have hpt := subbox_abs_errors_le_of_dist_le hP hLip hΘ hYP hxY hr hc
  have hne_enc := nonempty_enclosureInterval Y.nonempty hbbm hbaM hmM
  refine ⟨hbbf, hbaf, hbbm, hbaM, hne_enc, ?_⟩
  rw [hausdorffDist_Icc_eq Y.nonempty hbbf hbaf hbbm hbaM hm_le hM_ge]
  obtain ⟨y₁, hy₁, hy₁_min⟩ := Y.isCompact.exists_isMinOn Y.nonempty
    (continuous_cubicUnderestimator f P Θ xY).continuousOn
  obtain ⟨y₂, hy₂, hy₂_max⟩ := Y.isCompact.exists_isMaxOn Y.nonempty
    (continuous_cubicOverestimator f P Θ xY).continuousOn
  have hsInf_m : sInf (m '' (Y : Set (EuclideanSpace ℝ (Fin n)))) = m y₁ := by
    refine le_antisymm (csInf_le hbbm ⟨y₁, hy₁, rfl⟩) (le_csInf (Y.nonempty.image m) ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hy₁_min hy
  have hsSup_M : sSup (M '' (Y : Set (EuclideanSpace ℝ (Fin n)))) = M y₂ := by
    refine le_antisymm (csSup_le (Y.nonempty.image M) ?_) (le_csSup hbaM ⟨y₂, hy₂, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact hy₂_max hy
  have hlow : sInf (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) -
      sInf (m '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤ c := by
    rw [hsInf_m]
    have hinf_le : sInf (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤ f y₁ :=
      csInf_le hbbf ⟨y₁, hy₁, rfl⟩
    have herr : f y₁ - m y₁ ≤ c := (le_abs_self _).trans (hpt y₁ hy₁).1
    linarith
  have hhigh : sSup (M '' (Y : Set (EuclideanSpace ℝ (Fin n)))) -
      sSup (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤ c := by
    rw [hsSup_M]
    have hle_sup : f y₂ ≤ sSup (f '' (Y : Set (EuclideanSpace ℝ (Fin n)))) :=
      le_csSup hbaf ⟨y₂, hy₂, rfl⟩
    have herr : M y₂ - f y₂ ≤ c := (le_abs_self _).trans (hpt y₂ hy₂).2
    linarith
  exact max_le hlow hhigh

/-- Hausdorff distance bound `((L + Θ) / 6) * Metric.diam (Y : Set _) ^ 3` between
`exactRange f Y` and the cubic enclosure interval on an arbitrary sub-box `Y ⊆ P` with `xY ∈ Y`.
-/
theorem cubic_subbox_hausdorff_dist_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P)
    {xY : EuclideanSpace ℝ (Fin n)} (hxY : xY ∈ Y) :
    Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
        (enclosureInterval (cubicUnderestimator f P Θ xY)
          (cubicOverestimator f P Θ xY) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ((L + Θ) / 6) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
  (subbox_cubic_hausdorff_aux hP hLip hΘ hYP hxY
    (fun y hy ↦ by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem Y.isBounded hy hxY)
    rfl).2.2.2.2.2

/-- Improved midpoint Hausdorff distance bound `((L + Θ) / 48) * Metric.diam (Y : Set _) ^ 3`
between `exactRange f Y` and the cubic enclosure interval on an arbitrary sub-box `Y ⊆ P`. -/
theorem cubic_subbox_midpoint_hausdorff_dist_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P) :
    Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
        (enclosureInterval (cubicUnderestimator f P Θ Y.midpoint)
          (cubicOverestimator f P Θ Y.midpoint) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ((L + Θ) / 48) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 :=
  (subbox_cubic_hausdorff_aux hP hLip hΘ hYP Y.midpoint_mem
    (fun _ hy ↦ norm_sub_midpoint_le_half_diam_box Y hy) (by ring)).2.2.2.2.2

/-- Uniform Hausdorff convergence of order three for cubic estimators over all sub-boxes `Y ⊆ P`
and all expansion points `xY ∈ Y`. -/
theorem cubic_scheme_hausdorff_order_three_uniform {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) :
    ∃ τ > 0, ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P →
      ∀ xY ∈ Y,
        Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
            (enclosureInterval (cubicUnderestimator f P Θ xY)
              (cubicOverestimator f P Θ xY) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
          τ * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by
  let τ : ℝ := if 0 < L + Θ then (L + Θ) / 6 else 1
  have hτ_pos : 0 < τ := by dsimp [τ]; split_ifs with h <;> positivity
  have hτ_ge : (L + Θ) / 6 ≤ τ := by
    dsimp [τ]; split_ifs with h <;> linarith [hLip.nonneg, hΘ]
  refine ⟨τ, hτ_pos, fun Y hYP xY hxY ↦ ?_⟩
  have hhd := cubic_subbox_hausdorff_dist_le hP hLip hΘ hYP hxY
  exact hhd.trans (mul_le_mul_of_nonneg_right hτ_ge (pow_nonneg Metric.diam_nonneg 3))

/-- For any expansion-point map `xOf` with `xOf Y ∈ Y` on sub-boxes `Y ⊆ P`, the resulting scheme
of cubic estimators has Hausdorff convergence of order `3` on `P`. -/
theorem cubic_scheme_hausdorff_order_three {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) (xOf : Hyperbox n → EuclideanSpace ℝ (Fin n))
    (hxOf : ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P → xOf Y ∈ Y) :
    HasHausdorffConvergenceOrder f P
      (fun Y y ↦ cubicUnderestimator f P Θ (xOf Y) y)
      (fun Y y ↦ cubicOverestimator f P Θ (xOf Y) y) 3 := by
  rw [hasHausdorffConvergenceOrder_iff]
  let τ : ℝ := if 0 < L + Θ then (L + Θ) / 6 else 1
  have hτ_pos : 0 < τ := by dsimp [τ]; split_ifs with h <;> positivity
  have hτ_ge : (L + Θ) / 6 ≤ τ := by
    dsimp [τ]; split_ifs with h <;> linarith [hLip.nonneg, hΘ]
  refine ⟨by norm_num, τ, hτ_pos, fun Y hYP ↦ ?_⟩
  have haux := subbox_cubic_hausdorff_aux hP hLip hΘ hYP (hxOf Y hYP)
    (fun y hy ↦ by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem Y.isBounded hy (hxOf Y hYP))
    rfl
  refine ⟨haux.1, haux.2.1, haux.2.2.1, haux.2.2.2.1, haux.2.2.2.2.1, ?_⟩
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact haux.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hτ_ge (pow_nonneg Metric.diam_nonneg 3))

/-- Midpoint scheme Hausdorff convergence of order `3` on `P`. -/
theorem cubic_scheme_midpoint_hausdorff_order_three {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) :
    HasHausdorffConvergenceOrder f P
      (fun Y y ↦ cubicUnderestimator f P Θ Y.midpoint y)
      (fun Y y ↦ cubicOverestimator f P Θ Y.midpoint y) 3 :=
  cubic_scheme_hausdorff_order_three hP hLip hΘ Hyperbox.midpoint fun Y _ ↦ Y.midpoint_mem

/-- Square-root coordinate bound on the maximum separation between `f` and its midpoint cubic
underestimator over `P`. -/
theorem cubicUnderestimator_max_separation_le_sqrt {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) :
    sSup ((fun y ↦ f y - cubicUnderestimator f P Θ P.midpoint y) ''
        (P : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ((L + Θ) / 48) * (Real.sqrt (∑ i : Fin n, (P.upper i - P.lower i) ^ 2)) ^ 3 := by
  have hsup_norm :
      sSup ((fun y ↦ ‖y - P.midpoint‖) '' (P : Set (EuclideanSpace ℝ (Fin n)))) =
        (1 / 2) * Real.sqrt (∑ i : Fin n, (P.upper i - P.lower i) ^ 2) := by
    rw [P.coe_eq_closedBox, P.midpoint_def]
    exact sSup_norm_sub_midpoint_eq_sqrt P.lower_le
  have hbdd_norm :
      BddAbove ((fun y ↦ ‖y - P.midpoint‖) '' (P : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine ⟨Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))) / 2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact norm_sub_midpoint_le_half_diam_box P hy
  have hLΘ : 0 ≤ (L + Θ) / 6 := by linarith [hLip.nonneg, hΘ]
  refine csSup_le (P.nonempty.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hnorm_le : ‖y - P.midpoint‖ ≤
      (1 / 2) * Real.sqrt (∑ i : Fin n, (P.upper i - P.lower i) ^ 2) :=
    hsup_norm ▸ le_csSup hbdd_norm ⟨y, hy, rfl⟩
  have hcube : ‖y - P.midpoint‖ ^ 3 ≤
      ((1 / 2) * Real.sqrt (∑ i : Fin n, (P.upper i - P.lower i) ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 3
  have hsep := (f_sub_cubicUnderestimator_bounds hP hLip hΘ P.midpoint_mem hy).2
  refine hsep.trans ((mul_le_mul_of_nonneg_left hcube hLΘ).trans_eq ?_)
  ring

/-- Maximum-separation bound between `f` and its midpoint cubic underestimator over `P` in terms
of the `(3 / 2)`-power of the squared coordinate width sum. -/
theorem cubicUnderestimator_max_separation_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) :
    sSup ((fun y ↦ f y - cubicUnderestimator f P Θ P.midpoint y) ''
        (P : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ((L + Θ) / 48) * (∑ i : Fin n, (P.upper i - P.lower i) ^ 2) ^ (3 / 2 : ℝ) := by
  let S : ℝ := ∑ i : Fin n, (P.upper i - P.lower i) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpow : (Real.sqrt S) ^ 3 = S ^ (3 / 2 : ℝ) := by
    calc (Real.sqrt S) ^ 3
        = (S ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by rw [Real.sqrt_eq_rpow]
      _ = (S ^ (1 / 2 : ℝ)) ^ ((3 : ℕ) : ℝ) := by rw [← Real.rpow_natCast]
      _ = S ^ ((1 / 2 : ℝ) * ((3 : ℕ) : ℝ)) := by rw [← Real.rpow_mul hS]
      _ = S ^ (3 / 2 : ℝ) := by norm_num
  exact (cubicUnderestimator_max_separation_le_sqrt hP hLip hΘ).trans_eq (by rw [hpow])

end HausdorffConvergence

/-! ### Specialization `Θ = L` Without Edge-Concavity -/

section SpecializationThetaEqL

/-- Sub-box supremum error bound `(L / 3) * Metric.diam (Y : Set _) ^ 3` when `Θ = L`, without any
diagonal Hessian or edge-concavity hypothesis. -/
theorem cubic_subbox_sup_error_le_of_eq_L {n : ℕ} {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P)
    {xY : EuclideanSpace ℝ (Fin n)} (hxY : xY ∈ Y) :
    sSup ((fun y ↦ |f y - cubicUnderestimator f P L xY y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      (L / 3) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 ∧
    sSup ((fun y ↦ |cubicOverestimator f P L xY y - f y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      (L / 3) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by
  have h := cubic_subbox_sup_error_le hP hLip le_rfl hYP hxY
  rwa [show (L + L) / 6 = L / 3 by ring] at h

/-- Sub-box midpoint supremum error bound `(L / 24) * Metric.diam (Y : Set _) ^ 3` when `Θ = L`,
without any diagonal Hessian or edge-concavity hypothesis. -/
theorem cubic_subbox_midpoint_sup_error_le_of_eq_L {n : ℕ} {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P) :
    sSup ((fun y ↦ |f y - cubicUnderestimator f P L Y.midpoint y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      (L / 24) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 ∧
    sSup ((fun y ↦ |cubicOverestimator f P L Y.midpoint y - f y|) ''
        (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      (L / 24) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by
  have h := cubic_subbox_midpoint_sup_error_le hP hLip le_rfl hYP
  rwa [show (L + L) / 48 = L / 24 by ring] at h

/-- Setting `Θ = L` yields pointwise convergence of order `3` on `P` (with constants `L / 3` and
midpoint `L / 24`) without requiring edge-concavity of `cubicUnderestimator`. -/
theorem cubic_scheme_pointwise_order_three_of_eq_L {n : ℕ} {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (xOf : Hyperbox n → EuclideanSpace ℝ (Fin n))
    (hxOf : ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P → xOf Y ∈ Y) :
    HasPointwiseConvergenceOrder f P
      (fun Y y ↦ cubicUnderestimator f P L (xOf Y) y)
      (fun Y y ↦ cubicOverestimator f P L (xOf Y) y) 3 :=
  cubic_scheme_pointwise_order_three hP hLip le_rfl xOf hxOf

/-- Sub-box Hausdorff distance bound `(L / 3) * Metric.diam (Y : Set _) ^ 3` when `Θ = L`, without
any diagonal Hessian or edge-concavity hypothesis. -/
theorem cubic_subbox_hausdorff_dist_le_of_eq_L {n : ℕ} {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P)
    {xY : EuclideanSpace ℝ (Fin n)} (hxY : xY ∈ Y) :
    Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
        (enclosureInterval (cubicUnderestimator f P L xY)
          (cubicOverestimator f P L xY) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      (L / 3) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by
  have h := cubic_subbox_hausdorff_dist_le hP hLip le_rfl hYP hxY
  rwa [show (L + L) / 6 = L / 3 by ring] at h

/-- Sub-box midpoint Hausdorff distance bound `(L / 24) * Metric.diam (Y : Set _) ^ 3` when
`Θ = L`, without any diagonal Hessian or edge-concavity hypothesis. -/
theorem cubic_subbox_midpoint_hausdorff_dist_le_of_eq_L {n : ℕ} {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    {Y : Hyperbox n} (hYP : (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P) :
    Metric.hausdorffDist (exactRange f (Y : Set (EuclideanSpace ℝ (Fin n))))
        (enclosureInterval (cubicUnderestimator f P L Y.midpoint)
          (cubicOverestimator f P L Y.midpoint) (Y : Set (EuclideanSpace ℝ (Fin n)))) ≤
      (L / 24) * Metric.diam (Y : Set (EuclideanSpace ℝ (Fin n))) ^ 3 := by
  have h := cubic_subbox_midpoint_hausdorff_dist_le hP hLip le_rfl hYP
  rwa [show (L + L) / 48 = L / 24 by ring] at h

/-- Setting `Θ = L` yields Hausdorff convergence of order `3` on `P` (with constants `L / 3` and
midpoint `L / 24`) without requiring edge-concavity of `cubicUnderestimator`. -/
theorem cubic_scheme_hausdorff_order_three_of_eq_L {n : ℕ} {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (xOf : Hyperbox n → EuclideanSpace ℝ (Fin n))
    (hxOf : ∀ Y : Hyperbox n, (Y : Set (EuclideanSpace ℝ (Fin n))) ⊆ P → xOf Y ∈ Y) :
    HasHausdorffConvergenceOrder f P
      (fun Y y ↦ cubicUnderestimator f P L (xOf Y) y)
      (fun Y y ↦ cubicOverestimator f P L (xOf Y) y) 3 :=
  cubic_scheme_hausdorff_order_three hP hLip le_rfl xOf hxOf

/-- Intended-domain witness separating order-3 convergence from edge-concavity: on `P = [-1, 1]^2`
with `f(y) = y_0 ^ 2 + y_0 ^ 3 / 6` and `Θ = L = 1`, `cubicUnderestimator f P 1 P.midpoint` fails
edge-concavity on `P`, yet the midpoint scheme achieves pointwise and Hausdorff convergence of order
`3` and maximum separation at most `(1 / 24) * 8 ^ (3 / 2 : ℝ)`. -/
theorem cubic_eq_L_witness_non_edgeConcave :
    let P : Hyperbox 2 :=
      ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2 + (y 0) ^ 3 / 6
    ¬ IsEdgeConcaveOn P.lower P.upper (cubicUnderestimator f P 1 P.midpoint) ∧
      HasPointwiseConvergenceOrder f P
        (fun Y y ↦ cubicUnderestimator f P 1 Y.midpoint y)
        (fun Y y ↦ cubicOverestimator f P 1 Y.midpoint y) 3 ∧
      HasHausdorffConvergenceOrder f P
        (fun Y y ↦ cubicUnderestimator f P 1 Y.midpoint y)
        (fun Y y ↦ cubicOverestimator f P 1 Y.midpoint y) 3 ∧
      sSup ((fun y ↦ f y - cubicUnderestimator f P 1 P.midpoint y) ''
          (P : Set (EuclideanSpace ℝ (Fin 2)))) ≤
        (1 / 24 : ℝ) * (8 : ℝ) ^ (3 / 2 : ℝ) := by
  let P : Hyperbox 2 :=
    ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2 + (y 0) ^ 3 / 6
  obtain ⟨hP, _, _, hLip, _, hmid, hthresh, hfail⟩ := not_thm_edgeconcavity_counterexample
  have hnec : ¬ IsEdgeConcaveOn P.lower P.upper (cubicUnderestimator f P 1 P.midpoint) := by
    rw [hmid]
    exact hfail 1 (by linarith [hthresh])
  have hsep : sSup ((fun y ↦ f y - cubicUnderestimator f P 1 P.midpoint y) ''
      (P : Set (EuclideanSpace ℝ (Fin 2)))) ≤ (1 / 24 : ℝ) * (8 : ℝ) ^ (3 / 2 : ℝ) := by
    have h := cubicUnderestimator_max_separation_le hP hLip le_rfl
    have hsum : ∑ i : Fin 2, (P.upper i - P.lower i) ^ 2 = (8 : ℝ) := by
      simp [P]; norm_num
    rw [hsum] at h
    linarith
  exact ⟨hnec,
    cubic_scheme_pointwise_order_three_of_eq_L hP hLip Hyperbox.midpoint
      fun Y _ ↦ Y.midpoint_mem,
    cubic_scheme_hausdorff_order_three_of_eq_L hP hLip Hyperbox.midpoint
      fun Y _ ↦ Y.midpoint_mem,
    hsep⟩

end SpecializationThetaEqL

end Optimization

end
