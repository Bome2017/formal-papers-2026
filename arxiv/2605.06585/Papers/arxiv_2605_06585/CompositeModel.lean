module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalStepLipschitz
public import Papers.arxiv_2605_06585.Core

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Composite First-Order Schedule Model, Boundedness, and Lifted Perturbation Bounds

Formalizes Assumption 2 (`\label{assumption:compact-theta}`), indicator-projection step-size
invariance, and the composite gradient–proximal algorithm model and Lemma 4 boundedness and
Lipschitz perturbation theorems (`\label{lem:algo-map-lipschitz}`) of Ranjan, Park, and Stellato
(*Learning Distributionally Robust First-Order Methods for Convex Optimization*,
`arXiv:2605.06585v2`):

- **Compact parameter bounds & indicator projection**: `isCompact_iff_isClosed_and_isBounded`,
  `exists_pos_Icc_of_isCompact`, `exists_pos_Icc_fin_of_isCompact`,
  `norm_sub_proximalOp_le_mul_of_mem_Icc`, `proximalOp_indicator_const_step`,
  `norm_proximalOp_indicator_sub_le`, `stackCols_col_inner`.
- **Composite and mixed gradient–proximal schedules**: `CompositeInstance`,
  `CompositeInstance.toProblemInstance`, `StepRule`, `StepRule.IsRegularOn`, `iterSeq`,
  `subgradSeq`, `compValVec`, `algoLifted`, `IsBoundedComposite`,
  `exists_lip_lifted_of_composite`, `exists_bound_algoLifted`, `isBounded_iUnion_algoLifted`,
  `algo_map_lipschitz`.

## Source correspondence

- `arXiv:2605.06585v2`, Section 2 Assumption 2 (`assumption:compact-theta`):
  `isCompact_iff_isClosed_and_isBounded`, `exists_pos_Icc_of_isCompact`,
  `exists_pos_Icc_fin_of_isCompact`.
- `arXiv:2605.06585v2`, Appendix B.1 Lemma 3 (`lem:algo-map-lipschitz`,
  `main.tex:1575–1922`): `proximalOp_indicator_const_step`, `norm_proximalOp_indicator_sub_le`,
  `exists_bound_algoLifted`, `isBounded_iUnion_algoLifted`, `algo_map_lipschitz`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_06585

open Bornology Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Gradient

/-! ### 1. Compact parameter bounds and indicator projection invariance -/

section CompactAndIndicator

/-- On a proper metric space, compactness of `Θ` is equivalent to being closed and bounded. -/
theorem isCompact_iff_isClosed_and_isBounded {E_Θ : Type*} [MetricSpace E_Θ] [ProperSpace E_Θ]
    {Θ : Set E_Θ} : IsCompact Θ ↔ IsClosed Θ ∧ IsBounded Θ :=
  Metric.isCompact_iff_isClosed_bounded

private lemma exists_abs_le_of_isCompact {E_Θ : Type*} [PseudoMetricSpace E_Θ] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) {c : E_Θ → ℝ} (hc : ContinuousOn c Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Θ, |c θ| ≤ C := by
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨θ₀, _, hmax⟩ := hΘ.exists_isMaxOn hne (continuous_abs.comp_continuousOn hc)
    exact ⟨|c θ₀|, abs_nonneg _, fun θ hθ ↦ isMaxOn_iff.mp hmax θ hθ⟩

/-- On a nonempty compact parameter set `Θ`, any continuous positive step-size map `τ : E_Θ → ℝ≥0`
lies in `[τ_min, τ_max]` for some `0 < τ_min ≤ τ_max`. -/
theorem exists_pos_Icc_of_isCompact {E_Θ : Type*} [TopologicalSpace E_Θ] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) {τ : E_Θ → ℝ≥0} (hcont : ContinuousOn τ Θ)
    (hpos : ∀ θ ∈ Θ, 0 < τ θ) :
    ∃ τ_min τ_max : ℝ≥0, 0 < τ_min ∧ τ_min ≤ τ_max ∧ ∀ θ ∈ Θ, τ θ ∈ Set.Icc τ_min τ_max := by
  obtain ⟨θ₁, hθ₁, hmin⟩ := hΘ.exists_isMinOn hne hcont
  obtain ⟨θ₂, hθ₂, hmax⟩ := hΘ.exists_isMaxOn hne hcont
  exact ⟨τ θ₁, τ θ₂, hpos θ₁ hθ₁, isMinOn_iff.mp hmin θ₂ hθ₂,
    fun θ hθ ↦ ⟨isMinOn_iff.mp hmin θ hθ, isMaxOn_iff.mp hmax θ hθ⟩⟩

/-- For a finite family of continuous positive step-size maps `τ : Fin K → E_Θ → ℝ≥0` on a
nonempty compact set `Θ`, there exist `0 < τ_min ≤ τ_max` bounding all `τ k θ` uniformly. -/
theorem exists_pos_Icc_fin_of_isCompact {E_Θ : Type*} [TopologicalSpace E_Θ] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) {K : ℕ} {τ : Fin K → E_Θ → ℝ≥0}
    (hcont : ∀ k, ContinuousOn (τ k) Θ) (hpos : ∀ k, ∀ θ ∈ Θ, 0 < τ k θ) :
    ∃ τ_min τ_max : ℝ≥0, 0 < τ_min ∧ τ_min ≤ τ_max ∧
      ∀ k : Fin K, ∀ θ ∈ Θ, τ k θ ∈ Set.Icc τ_min τ_max := by
  induction K with
  | zero => exact ⟨1, 1, zero_lt_one, le_rfl, fun k ↦ Fin.elim0 k⟩
  | succ K ih =>
    obtain ⟨a₁, b₁, ha₁, hab₁, h₁⟩ := exists_pos_Icc_of_isCompact hΘ hne (hcont 0) (hpos 0)
    obtain ⟨a₂, b₂, ha₂, _, h₂⟩ := ih (fun j ↦ hcont j.succ) (fun j ↦ hpos j.succ)
    refine ⟨min a₁ a₂, max b₁ b₂, lt_min ha₁ ha₂,
      (min_le_left _ _).trans (hab₁.trans (le_max_left _ _)), fun k θ hθ ↦ ?_⟩
    exact Fin.cases
      ⟨(min_le_left _ _).trans (h₁ θ hθ).1, (h₁ θ hθ).2.trans (le_max_left _ _)⟩
      (fun j ↦ ⟨(min_le_right _ _).trans (h₂ j θ hθ).1, (h₂ j θ hθ).2.trans (le_max_right _ _)⟩) k

/-- Reference-step rescaling on `[τ_min, τ_max]`: if `‖xStar - proximalOp g η xStar‖ ≤ M_g` for
`η > 0`, then `‖xStar - proximalOp g τ xStar‖ ≤ max 1 (τ_max / η) * M_g` for all
`τ ∈ Set.Icc τ_min τ_max` (`0 < τ_min`). -/
theorem norm_sub_proximalOp_le_mul_of_mem_Icc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal}
    (hg : VariationalAnalysis.IsProperPotential g)
    (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2}) (hlsc : LowerSemicontinuous g)
    {η τ_min τ_max τ : ℝ≥0} (hη : 0 < η) (hmin : 0 < τ_min) (hmem : τ ∈ Set.Icc τ_min τ_max)
    {xStar : H} {M_g : ℝ} (hMg : ‖xStar - VariationalAnalysis.proximalOp g η xStar‖ ≤ M_g) :
    ‖xStar - VariationalAnalysis.proximalOp g τ xStar‖ ≤
      max 1 ((τ_max : ℝ) / (η : ℝ)) * M_g := by
  have h1 := VariationalAnalysis.norm_sub_proximalOp_le_of_pos_of_pos hg hconv hlsc hη
    (hmin.trans_le hmem.1) xStar
  have hmax : max 1 ((τ : ℝ) / (η : ℝ)) ≤ max 1 ((τ_max : ℝ) / (η : ℝ)) :=
    max_le_max_left 1
      (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hmem.2) (NNReal.coe_pos.2 hη).le)
  exact h1.trans ((mul_le_mul_of_nonneg_right hmax (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hMg (by positivity)))

/-- For the indicator potential `VariationalAnalysis.charIndicator C` of a nonempty, closed,
convex set `C ⊆ ℝᵈ`, `proximalOp` reduces to metric projection and is independent of `τ > 0`. -/
theorem proximalOp_indicator_const_step {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : EuclideanSpace ℝ (Fin d)) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) τ₁ x =
      VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) τ₂ x :=
  VariationalAnalysis.proximalOp_charIndicator_eq hC_ne hC_closed hC_conv hτ₁ hτ₂ x

/-- Nonexpansiveness across distinct positive step sizes for indicator projection proximal steps
on a nonempty, closed, convex set `C ⊆ ℝᵈ`. -/
theorem norm_proximalOp_indicator_sub_le {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) τ₁ x₁ -
      VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) τ₂ x₂‖ ≤
        ‖x₁ - x₂‖ :=
  VariationalAnalysis.norm_proximalOp_charIndicator_sub_le hC_ne hC_closed hC_conv hτ₁ hτ₂ x₁ x₂

end CompactAndIndicator

/-! ### 2. Smooth gradient, Gram-matrix, and lifted-space perturbation helpers -/

section PerturbationHelpers

private lemma abs_apply_sub_le_of_hasGradientAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {grad_f : H → H} {L : ℝ≥0}
    (hf : ∀ x, HasGradientAt f (grad_f x) x) (hLip : LipschitzWith L grad_f)
    (xStar x₁ x₂ : H) :
    |f x₁ - f x₂| ≤ (‖grad_f xStar‖ + (L : ℝ) * max ‖x₁ - xStar‖ ‖x₂ - xStar‖) * ‖x₁ - x₂‖ := by
  set R := max ‖x₁ - xStar‖ ‖x₂ - xStar‖
  set C := ‖grad_f xStar‖ + (L : ℝ) * R
  have hfderiv : ∀ x ∈ segment ℝ x₂ x₁,
      HasFDerivWithinAt f (InnerProductSpace.toDual ℝ H (grad_f x)) (segment ℝ x₂ x₁) x :=
    fun x _ ↦ (hf x).hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ x ∈ segment ℝ x₂ x₁, ‖InnerProductSpace.toDual ℝ H (grad_f x)‖ ≤ C := by
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    rw [LinearIsometryEquiv.norm_map]
    have hx_sub : (a • x₂ + b • x₁) - xStar = a • (x₂ - xStar) + b • (x₁ - xStar) :=
      calc (a • x₂ + b • x₁) - xStar = (a • x₂ + b • x₁) - (a + b) • xStar := by rw [hab, one_smul]
        _ = a • (x₂ - xStar) + b • (x₁ - xStar) := by module
    have hxR : ‖(a • x₂ + b • x₁) - xStar‖ ≤ R := by
      calc ‖(a • x₂ + b • x₁) - xStar‖ = ‖a • (x₂ - xStar) + b • (x₁ - xStar)‖ := by rw [hx_sub]
        _ ≤ a * ‖x₂ - xStar‖ + b * ‖x₁ - xStar‖ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
        _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
        _ = R := by rw [← add_mul, hab, one_mul]
    have hd := hLip.dist_le_mul (a • x₂ + b • x₁) xStar
    rw [dist_eq_norm, dist_eq_norm] at hd
    have hglip := hd.trans (mul_le_mul_of_nonneg_left hxR L.coe_nonneg)
    have htri := norm_add_le (grad_f (a • x₂ + b • x₁) - grad_f xStar) (grad_f xStar)
    rw [sub_add_cancel] at htri
    dsimp only [C]; linarith
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hfderiv hbound
    (convex_segment x₂ x₁) (left_mem_segment ℝ x₂ x₁) (right_mem_segment ℝ x₂ x₁)

/-- Entry `(i, j)` of `gramMatrix (stackCols v0 g)` equals the inner product of columns `i` and
`j` of `[v0 | g 0 | ... | g K]`. -/
theorem stackCols_col_inner {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) :
    let u : Fin (K + 2) → EuclideanSpace ℝ (Fin d) := Fin.cases v0 g
    ∀ i j : Fin (K + 2), (gramMatrix (stackCols v0 g)).toMatrix i j = ⟪u i, u j⟫_ℝ := by
  intro u i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simpa [u, real_inner_self_eq_norm_sq] using toMatrix_gramMatrix_stackCols_zero_zero v0 g
  · simpa [u] using toMatrix_gramMatrix_stackCols_zero_succ v0 g j'
  · simpa [u] using toMatrix_gramMatrix_stackCols_succ_zero v0 g i'
  · simpa [u] using toMatrix_gramMatrix_stackCols_succ_succ v0 g i' j'

private lemma norm_gramMatrix_stackCols_le {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) {B : ℝ} (hB0 : 0 ≤ B)
    (hv0 : ‖v0‖ ≤ B) (hg : ∀ k, ‖g k‖ ≤ B) :
    ‖gramMatrix (stackCols v0 g)‖ ≤ (K + 2 : ℝ) * B ^ 2 := by
  let u : Fin (K + 2) → EuclideanSpace ℝ (Fin d) := Fin.cases v0 g
  have hu : ∀ i : Fin (K + 2), ‖u i‖ ≤ B := Fin.cases hv0 hg
  have hsq : ‖gramMatrix (stackCols v0 g)‖ ^ 2 ≤ ((K + 2 : ℝ) * B ^ 2) ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    have hentry : ∀ i j : Fin (K + 2),
        ((gramMatrix (stackCols v0 g)).toMatrix i j) ^ 2 ≤ (B ^ 2) ^ 2 := fun i j ↦ by
      rw [stackCols_col_inner v0 g i j]
      have hcs : |⟪u i, u j⟫_ℝ| ≤ B ^ 2 := (abs_real_inner_le_norm _ _).trans
        (by nlinarith [hu i, hu j, norm_nonneg (u i), norm_nonneg (u j)])
      nlinarith [sq_abs ⟪u i, u j⟫_ℝ, abs_nonneg ⟪u i, u j⟫_ℝ]
    calc ∑ i : Fin (K + 2), ∑ j : Fin (K + 2), ((gramMatrix (stackCols v0 g)).toMatrix i j) ^ 2
        ≤ ∑ _i : Fin (K + 2), ∑ _j : Fin (K + 2), (B ^ 2) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ((K + 2 : ℝ) * B ^ 2) ^ 2 := by simp [Finset.sum_const]; ring
  nlinarith [norm_nonneg (gramMatrix (stackCols v0 g)), show 0 ≤ (K + 2 : ℝ) * B ^ 2 by positivity]

private lemma norm_gramMatrix_stackCols_sub_le {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g₁ g₂ : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) {B Δ : ℝ} (hB0 : 0 ≤ B) (hΔ0 : 0 ≤ Δ)
    (hv0 : ‖v0‖ ≤ B) (hg₁ : ∀ k, ‖g₁ k‖ ≤ B) (hg₂ : ∀ k, ‖g₂ k‖ ≤ B)
    (hdiff : ∀ k, ‖g₁ k - g₂ k‖ ≤ Δ) :
    ‖gramMatrix (stackCols v0 g₁) - gramMatrix (stackCols v0 g₂)‖ ≤ 2 * (K + 2 : ℝ) * B * Δ := by
  let u₁ : Fin (K + 2) → EuclideanSpace ℝ (Fin d) := Fin.cases v0 g₁
  let u₂ : Fin (K + 2) → EuclideanSpace ℝ (Fin d) := Fin.cases v0 g₂
  have hu₁ : ∀ i, ‖u₁ i‖ ≤ B := Fin.cases hv0 hg₁
  have hu₂ : ∀ i, ‖u₂ i‖ ≤ B := Fin.cases hv0 hg₂
  have hdu : ∀ i, ‖u₁ i - u₂ i‖ ≤ Δ := Fin.cases (by simp [u₁, u₂, hΔ0]) hdiff
  have hsq : ‖gramMatrix (stackCols v0 g₁) - gramMatrix (stackCols v0 g₂)‖ ^ 2 ≤
      (2 * (K + 2 : ℝ) * B * Δ) ^ 2 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    have hentry : ∀ i j : Fin (K + 2),
        ((gramMatrix (stackCols v0 g₁) - gramMatrix (stackCols v0 g₂)).toMatrix i j) ^ 2 ≤
          (2 * B * Δ) ^ 2 := fun i j ↦ by
      rw [map_sub, Matrix.sub_apply, stackCols_col_inner v0 g₁ i j, stackCols_col_inner v0 g₂ i j]
      have hid : ⟪u₁ i, u₁ j⟫_ℝ - ⟪u₂ i, u₂ j⟫_ℝ =
          ⟪u₁ i - u₂ i, u₁ j⟫_ℝ + ⟪u₂ i, u₁ j - u₂ j⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]; ring
      have habs : |⟪u₁ i, u₁ j⟫_ℝ - ⟪u₂ i, u₂ j⟫_ℝ| ≤ 2 * B * Δ := by
        rw [hid]
        have h1 : |⟪u₁ i - u₂ i, u₁ j⟫_ℝ| ≤ Δ * B := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hdu i) (hu₁ j) (norm_nonneg _) hΔ0)
        have h2 : |⟪u₂ i, u₁ j - u₂ j⟫_ℝ| ≤ B * Δ := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hu₂ i) (hdu j) (norm_nonneg _) hB0)
        linarith [abs_add_le ⟪u₁ i - u₂ i, u₁ j⟫_ℝ ⟪u₂ i, u₁ j - u₂ j⟫_ℝ]
      nlinarith [sq_abs (⟪u₁ i, u₁ j⟫_ℝ - ⟪u₂ i, u₂ j⟫_ℝ),
        abs_nonneg (⟪u₁ i, u₁ j⟫_ℝ - ⟪u₂ i, u₂ j⟫_ℝ), mul_nonneg hB0 hΔ0]
    calc ∑ i : Fin (K + 2), ∑ j : Fin (K + 2),
          ((gramMatrix (stackCols v0 g₁) - gramMatrix (stackCols v0 g₂)).toMatrix i j) ^ 2
        ≤ ∑ _i : Fin (K + 2), ∑ _j : Fin (K + 2), (2 * B * Δ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (2 * (K + 2 : ℝ) * B * Δ) ^ 2 := by simp [Finset.sum_const]; ring
  nlinarith [norm_nonneg (gramMatrix (stackCols v0 g₁) - gramMatrix (stackCols v0 g₂)),
    show 0 ≤ 2 * (K + 2 : ℝ) * B * Δ by positivity]

private lemma norm_euclidean_le_of_forall_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i : Fin n, |v.ofLp i| ≤ C) : ‖v‖ ≤ (n : ℝ) * C := by
  have hsq : ‖v‖ ^ 2 ≤ ((n : ℝ) * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖v.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; nlinarith [hv i, abs_nonneg (v.ofLp i)]
      _ = (n : ℝ) * C ^ 2 := by simp [Finset.sum_const]
      _ ≤ ((n : ℝ) * C) ^ 2 := by
        have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases n with _ | m
          · simp
          · have hm : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
            push_cast; nlinarith
        nlinarith [sq_nonneg C]
  nlinarith [norm_nonneg v, show 0 ≤ (n : ℝ) * C by positivity]

private lemma liftedSpace_norm_le_add {K : ℕ} (ξ : LiftedSpace K) :
    ‖ξ‖ ≤ ‖ξ.fst‖ + ‖ξ.snd‖ := by
  have hsq : ‖ξ‖ ^ 2 ≤ (‖ξ.fst‖ + ‖ξ.snd‖) ^ 2 := by
    rw [liftedSpace_norm_sq_eq]; nlinarith [norm_nonneg ξ.fst, norm_nonneg ξ.snd]
  nlinarith [norm_nonneg ξ, norm_nonneg ξ.fst, norm_nonneg ξ.snd]

private lemma liftedPair_sub_norm_le {d K : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (g₁ g₂ : Fin (K + 1) → EuclideanSpace ℝ (Fin d)) (F₁ F₂ : EuclideanSpace ℝ (Fin (K + 1)))
    {B_col Δ_g Δ_f : ℝ} (hB0 : 0 ≤ B_col) (hΔg : 0 ≤ Δ_g) (hΔf : 0 ≤ Δ_f)
    (hv0 : ‖v0‖ ≤ B_col) (hg₁ : ∀ k, ‖g₁ k‖ ≤ B_col) (hg₂ : ∀ k, ‖g₂ k‖ ≤ B_col)
    (hdg : ∀ k, ‖g₁ k - g₂ k‖ ≤ Δ_g) (hdf : ∀ k, |F₁.ofLp k - F₂.ofLp k| ≤ Δ_f) :
    ‖(WithLp.toLp 2 (gramMatrix (stackCols v0 g₁), F₁) : LiftedSpace K) -
      WithLp.toLp 2 (gramMatrix (stackCols v0 g₂), F₂)‖ ≤
      2 * (K + 2 : ℝ) * B_col * Δ_g + (K + 1 : ℝ) * Δ_f :=
  (liftedSpace_norm_le_add _).trans (add_le_add
    (norm_gramMatrix_stackCols_sub_le v0 g₁ g₂ hB0 hΔg hv0 hg₁ hg₂ hdg)
    (by simpa [Nat.cast_add, Nat.cast_one] using
      norm_euclidean_le_of_forall_le (F₁ - F₂) hΔf hdf))

private lemma norm_inv_smul_sub_inv_smul_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {τ₁ τ₂ τ_min M_sub : ℝ} (hmin : 0 < τ_min)
    (h1 : τ_min ≤ τ₁) (h2 : τ_min ≤ τ₂) (d₁ : H) {d₂ : H}
    (hd₂ : ‖τ₂⁻¹ • d₂‖ ≤ M_sub) :
    ‖τ₁⁻¹ • d₁ - τ₂⁻¹ • d₂‖ ≤ τ_min⁻¹ * (‖d₁ - d₂‖ + M_sub * |τ₁ - τ₂|) := by
  have hτ₁ : 0 < τ₁ := hmin.trans_le h1
  have hτ₂ : 0 < τ₂ := hmin.trans_le h2
  have hid : τ₁⁻¹ • d₁ - τ₂⁻¹ • d₂ =
      τ₁⁻¹ • (d₁ - d₂) + ((τ₂ - τ₁) / τ₁) • (τ₂⁻¹ • d₂) := by
    rw [smul_sub, smul_smul]
    have hsc : ((τ₂ - τ₁) / τ₁) * τ₂⁻¹ = τ₁⁻¹ - τ₂⁻¹ := by field_simp [hτ₁.ne', hτ₂.ne']
    rw [hsc, sub_smul]; abel
  rw [hid]
  have hinv_le : τ₁⁻¹ ≤ τ_min⁻¹ := inv_anti₀ hmin h1
  calc ‖τ₁⁻¹ • (d₁ - d₂) + ((τ₂ - τ₁) / τ₁) • (τ₂⁻¹ • d₂)‖
      ≤ τ₁⁻¹ * ‖d₁ - d₂‖ + (|τ₁ - τ₂| / τ₁) * ‖τ₂⁻¹ • d₂‖ := (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ₁.le), Real.norm_eq_abs,
          abs_div, abs_of_pos hτ₁, abs_sub_comm])
    _ ≤ τ_min⁻¹ * ‖d₁ - d₂‖ + (τ_min⁻¹ * |τ₁ - τ₂|) * M_sub := by
      refine add_le_add (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)) ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)) hd₂ (norm_nonneg _)
        (by positivity)
    _ = τ_min⁻¹ * (‖d₁ - d₂‖ + M_sub * |τ₁ - τ₂|) := by ring

end PerturbationHelpers

/-! ### 3. Composite and mixed gradient–proximal schedule (`Lemma 4`) -/

section CompositeSchedule

/-- A composite convex optimization problem `min_x f(x) + g(x)` on `ℝᵈ` with differentiable
convex smooth part `f` (gradient `grad_f`), proper convex lower-semicontinuous nonsmooth part `g`,
initial point `x0`, and global composite minimizer `xStar`. -/
@[ext]
structure CompositeInstance (d : ℕ) where
  /-- Smooth real-valued objective component $f : \mathbb{R}^d \to \mathbb{R}$. -/
  f : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Gradient map $\nabla f : \mathbb{R}^d \to \mathbb{R}^d$. -/
  grad_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Nonsmooth extended-real objective component $g : \mathbb{R}^d \to \overline{\mathbb{R}}$. -/
  g : EuclideanSpace ℝ (Fin d) → EReal
  /-- Initial iterate $x^0 \in \mathbb{R}^d$. -/
  x0 : EuclideanSpace ℝ (Fin d)
  /-- Global composite minimizer $x^\star \in \mathbb{R}^d$. -/
  xStar : EuclideanSpace ℝ (Fin d)
  /-- Pointwise gradient property for `f` and `grad_f`. -/
  hasGrad_f : ∀ x, HasGradientAt f (grad_f x) x
  /-- Convexity of `f` on `ℝᵈ`. -/
  convex_f : ConvexOn ℝ Set.univ f
  /-- Properness of `g`. -/
  isProper_g : VariationalAnalysis.IsProperPotential g
  /-- Convexity of the real epigraph of `g`. -/
  convexEpi_g : Convex ℝ {q : EuclideanSpace ℝ (Fin d) × ℝ | g q.1 ≤ q.2}
  /-- Lower semicontinuity of `g`. -/
  lsc_g : LowerSemicontinuous g
  /-- Global optimality of `xStar` for `f + g`. -/
  isMin : IsMinOn (fun x ↦ (f x : EReal) + g x) Set.univ xStar

namespace CompositeInstance

/-- Canonical `ProblemInstance d` with objective `x ↦ (w.f x : EReal) + w.g x`. -/
noncomputable def toProblemInstance {d : ℕ} (w : CompositeInstance d) : ProblemInstance d where
  obj x := (w.f x : EReal) + w.g x
  x0 := w.x0
  xStar := w.xStar
  isProper := ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, w.isProper_g.ne_bot x⟩,
    let ⟨z₀, hz₀⟩ := w.isProper_g.exists_ne_top
    ⟨z₀, EReal.add_ne_top (EReal.coe_ne_top _) hz₀⟩⟩
  convexEpi := by
    rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at h₁ h₂ ⊢
    have hsub : ∀ (x : EuclideanSpace ℝ (Fin d)) (r : ℝ),
        (w.f x : EReal) + w.g x ≤ (r : EReal) → w.g x ≤ ((r - w.f x : ℝ) : EReal) := by
      intro x r h
      cases hg : w.g x with
      | bot => exact bot_le
      | top => rw [hg, EReal.coe_add_top] at h; exact absurd (top_le_iff.mp h) (EReal.coe_ne_top _)
      | coe s =>
        rw [hg, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        rw [EReal.coe_le_coe_iff]; linarith
    have hgc : w.g (a • x₁ + b • x₂) ≤
        ((a * (r₁ - w.f x₁) + b * (r₂ - w.f x₂) : ℝ) : EReal) :=
      w.convexEpi_g (x := (x₁, r₁ - w.f x₁)) (hsub x₁ r₁ h₁)
        (y := (x₂, r₂ - w.f x₂)) (hsub x₂ r₂ h₂) ha hb hab
    have hfc : w.f (a • x₁ + b • x₂) ≤ a * w.f x₁ + b * w.f x₂ := by
      simpa only [smul_eq_mul] using w.convex_f.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    refine (add_le_add (EReal.coe_le_coe_iff.mpr hfc) hgc).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  lsc := by
    have hcont_f : Continuous fun x ↦ (w.f x : EReal) :=
      continuous_coe_real_ereal.comp (continuous_iff_continuousAt.mpr fun x ↦
        (w.hasGrad_f x).continuousAt)
    exact hcont_f.lowerSemicontinuous.add' w.lsc_g fun x ↦
      EReal.continuousAt_add (.inr (w.isProper_g.ne_bot x)) (.inl (EReal.coe_ne_bot _))
  isMin := w.isMin

@[simp, grind =]
theorem toProblemInstance_obj {d : ℕ} (w : CompositeInstance d) (x : EuclideanSpace ℝ (Fin d)) :
    w.toProblemInstance.obj x = (w.f x : EReal) + w.g x := by rfl

@[simp, grind =]
theorem toProblemInstance_x0 {d : ℕ} (w : CompositeInstance d) :
    w.toProblemInstance.x0 = w.x0 := by rfl

@[simp, grind =]
theorem toProblemInstance_xStar {d : ℕ} (w : CompositeInstance d) :
    w.toProblemInstance.xStar = w.xStar := by rfl

/-- At the composite minimizer `w.xStar`, `w.g w.xStar` is finite (`≠ ⊤`). -/
theorem g_xStar_ne_top {d : ℕ} (w : CompositeInstance d) : w.g w.xStar ≠ ⊤ := by
  intro htop
  have h := w.toProblemInstance.obj_xStar_ne_top
  rw [toProblemInstance_obj, toProblemInstance_xStar, htop, EReal.coe_add_top] at h
  exact h rfl

end CompositeInstance

/-- Single-iteration update rule at step `k`: either a parameterized linear combination of past
smooth gradients `∇f(x⁰), ..., ∇f(xᵏ)` or a parameterized proximal step on `g`. -/
inductive StepRule (E_Θ : Type*) (k : ℕ) where
  /-- Multi-step smooth gradient update $x^{k+1} = x^k + \sum_{i=0}^k c_i(\theta) \nabla f(x^i)$.
  -/
  | grad (coeff : E_Θ → Fin (k + 1) → ℝ)
  /-- Proximal update $x^{k+1} = \mathrm{prox}_{\tau(\theta) g}(x^k)$. -/
  | prox (τ : E_Θ → ℝ≥0)

/-- Lipschitz and strict-positivity regularity of a `StepRule` over a parameter set `Θ`. -/
def StepRule.IsRegularOn {E_Θ : Type*} [PseudoMetricSpace E_Θ] {k : ℕ}
    (L_θ : ℝ≥0) (Θ : Set E_Θ) : StepRule E_Θ k → Prop
  | .grad coeff => ∀ i : Fin (k + 1), LipschitzOnWith L_θ (fun θ ↦ coeff θ i) Θ
  | .prox τ => LipschitzOnWith L_θ τ Θ ∧ ∀ θ ∈ Θ, 0 < τ θ

theorem StepRule.isRegularOn_def {E_Θ : Type*} [PseudoMetricSpace E_Θ] {k : ℕ}
    (L_θ : ℝ≥0) (Θ : Set E_Θ) (r : StepRule E_Θ k) :
    r.IsRegularOn L_θ Θ =
      match r with
      | .grad coeff => ∀ i : Fin (k + 1), LipschitzOnWith L_θ (fun θ ↦ coeff θ i) Θ
      | .prox τ => LipschitzOnWith L_θ τ Θ ∧ ∀ θ ∈ Θ, 0 < τ θ := by
  cases r <;> rfl

@[simp, grind =]
theorem StepRule.isRegularOn_grad_iff {E_Θ : Type*} [PseudoMetricSpace E_Θ] {k : ℕ}
    {L_θ : ℝ≥0} {Θ : Set E_Θ} {coeff : E_Θ → Fin (k + 1) → ℝ} :
    (StepRule.grad coeff).IsRegularOn L_θ Θ ↔
      ∀ i : Fin (k + 1), LipschitzOnWith L_θ (fun θ ↦ coeff θ i) Θ := by rfl

@[simp, grind =]
theorem StepRule.isRegularOn_prox_iff {E_Θ : Type*} [PseudoMetricSpace E_Θ] {k : ℕ}
    {L_θ : ℝ≥0} {Θ : Set E_Θ} {τ : E_Θ → ℝ≥0} :
    (StepRule.prox (k := k) τ).IsRegularOn L_θ Θ ↔
      LipschitzOnWith L_θ τ Θ ∧ ∀ θ ∈ Θ, 0 < τ θ := by rfl

/-- Iterate sequence `xᵏ(θ)` generated by a parameterized `StepRule` schedule on a
`CompositeInstance d`. -/
noncomputable def iterSeq {E_Θ : Type*} {d : ℕ}
    (rules : (k : ℕ) → StepRule E_Θ k) (θ : E_Θ) (w : CompositeInstance d) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w.x0
  | k + 1 =>
      match rules k with
      | .grad coeff =>
          iterSeq rules θ w k +
            ∑ i : Fin (k + 1), coeff θ i • w.grad_f (iterSeq rules θ w i.1)
      | .prox τ =>
          VariationalAnalysis.proximalOp w.g (τ θ) (iterSeq rules θ w k)
termination_by n => n
decreasing_by all_goals omega

theorem iterSeq_def {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (θ : E_Θ)
    (w : CompositeInstance d) (k : ℕ) :
    iterSeq rules θ w k =
      match k with
      | 0 => w.x0
      | m + 1 =>
          match rules m with
          | .grad coeff =>
              iterSeq rules θ w m +
                ∑ i : Fin (m + 1), coeff θ i • w.grad_f (iterSeq rules θ w i.1)
          | .prox τ =>
              VariationalAnalysis.proximalOp w.g (τ θ) (iterSeq rules θ w m) := by
  cases k with
  | zero => rw [iterSeq]
  | succ m =>
    conv_lhs => rw [iterSeq]
    dsimp only
    cases rules m <;> rfl

@[simp, grind =]
theorem iterSeq_zero {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (θ : E_Θ)
    (w : CompositeInstance d) : iterSeq rules θ w 0 = w.x0 := by
  rw [iterSeq]

@[simp, grind =]
theorem iterSeq_succ {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (θ : E_Θ)
    (w : CompositeInstance d) (k : ℕ) :
    iterSeq rules θ w (k + 1) =
      match rules k with
      | .grad coeff =>
          iterSeq rules θ w k +
            ∑ i : Fin (k + 1), coeff θ i • w.grad_f (iterSeq rules θ w i.1)
      | .prox τ =>
          VariationalAnalysis.proximalOp w.g (τ θ) (iterSeq rules θ w k) := by
  conv_lhs => rw [iterSeq]
  cases rules k <;> rfl

/-- First-order gradient/proximal-subgradient tuple `g⁰(θ), ..., gᴷ(θ)` for `K` steps. -/
noncomputable def subgradSeq {E_Θ : Type*} {d : ℕ}
    (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ) (θ : E_Θ) (w : CompositeInstance d) :
    Fin (K + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.cases (w.grad_f w.x0) fun j ↦
    match rules j.1 with
    | .grad _ => w.grad_f (iterSeq rules θ w (j.1 + 1))
    | .prox τ => (τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - iterSeq rules θ w (j.1 + 1))

theorem subgradSeq_def {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) :
    subgradSeq rules K θ w =
      Fin.cases (w.grad_f w.x0) fun j ↦
        match rules j.1 with
        | .grad _ => w.grad_f (iterSeq rules θ w (j.1 + 1))
        | .prox τ => (τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - iterSeq rules θ w (j.1 + 1)) := by rfl

@[simp, grind =]
theorem subgradSeq_zero {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) : subgradSeq rules K θ w 0 = w.grad_f w.x0 := by rfl

@[simp, grind =]
theorem subgradSeq_succ {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) (j : Fin K) :
    subgradSeq rules K θ w j.succ =
      match rules j.1 with
      | .grad _ => w.grad_f (iterSeq rules θ w (j.1 + 1))
      | .prox τ => (τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - iterSeq rules θ w (j.1 + 1)) := by rfl

/-- Component objective-value vector `F(θ) ∈ ℝ^{K+1}` along `iterSeq`. -/
noncomputable def compValVec {E_Θ : Type*} {d : ℕ}
    (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ) (θ : E_Θ) (w : CompositeInstance d) :
    EuclideanSpace ℝ (Fin (K + 1)) :=
  WithLp.toLp 2 <| Fin.cases (w.f w.x0 - w.f w.xStar) fun j ↦
    match rules j.1 with
    | .grad _ => w.f (iterSeq rules θ w (j.1 + 1)) - w.f w.xStar
    | .prox _ => (w.g (iterSeq rules θ w (j.1 + 1))).toReal - (w.g w.xStar).toReal

theorem compValVec_def {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) :
    compValVec rules K θ w =
      WithLp.toLp 2 (Fin.cases (w.f w.x0 - w.f w.xStar) fun j ↦
        match rules j.1 with
        | .grad _ => w.f (iterSeq rules θ w (j.1 + 1)) - w.f w.xStar
        | .prox _ => (w.g (iterSeq rules θ w (j.1 + 1))).toReal - (w.g w.xStar).toReal) := by rfl

@[simp, grind =]
theorem compValVec_apply_zero {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) :
    (compValVec rules K θ w).ofLp 0 = w.f w.x0 - w.f w.xStar := by rfl

@[simp, grind =]
theorem compValVec_apply_succ {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) (j : Fin K) :
    (compValVec rules K θ w).ofLp j.succ =
      match rules j.1 with
      | .grad _ => w.f (iterSeq rules θ w (j.1 + 1)) - w.f w.xStar
      | .prox _ => (w.g (iterSeq rules θ w (j.1 + 1))).toReal - (w.g w.xStar).toReal := by rfl

/-- Lifted Gram–value output `A_θ(w) = (G(θ), F(θ)) ∈ LiftedSpace K` of a `K`-step mixed
gradient-and-proximal schedule. -/
noncomputable def algoLifted {E_Θ : Type*} {d : ℕ}
    (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ) (θ : E_Θ) (w : CompositeInstance d) :
    LiftedSpace K :=
  WithLp.toLp 2 (gramMatrix (stackCols (w.x0 - w.xStar) (subgradSeq rules K θ w)),
    compValVec rules K θ w)

theorem algoLifted_def {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) :
    algoLifted rules K θ w =
      WithLp.toLp 2 (gramMatrix (stackCols (w.x0 - w.xStar) (subgradSeq rules K θ w)),
        compValVec rules K θ w) := by rfl

@[simp, grind =]
theorem algoLifted_fst {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) :
    (algoLifted rules K θ w).fst =
      gramMatrix (stackCols (w.x0 - w.xStar) (subgradSeq rules K θ w)) := by rfl

@[simp, grind =]
theorem algoLifted_snd {E_Θ : Type*} {d : ℕ} (rules : (k : ℕ) → StepRule E_Θ k) (K : ℕ)
    (θ : E_Θ) (w : CompositeInstance d) :
    (algoLifted rules K θ w).snd = compValVec rules K θ w := by rfl

/-- Uniform boundedness conditions on a composite problem instance `w` for smoothness modulus `L`,
reference step `η > 0`, initial radius `R₀`, smooth gradient bound `M_f`, and proximal residual
bound `M_g`. -/
def IsBoundedComposite {d : ℕ} (L η : ℝ≥0) (R₀ M_f M_g : ℝ) (w : CompositeInstance d) : Prop :=
  LipschitzWith L w.grad_f ∧
    ‖w.x0 - w.xStar‖ ≤ R₀ ∧
    ‖w.grad_f w.xStar‖ ≤ M_f ∧
    ‖w.xStar - VariationalAnalysis.proximalOp w.g η w.xStar‖ ≤ M_g

theorem isBoundedComposite_def {d : ℕ} (L η : ℝ≥0) (R₀ M_f M_g : ℝ) (w : CompositeInstance d) :
    IsBoundedComposite L η R₀ M_f M_g w =
      (LipschitzWith L w.grad_f ∧ ‖w.x0 - w.xStar‖ ≤ R₀ ∧ ‖w.grad_f w.xStar‖ ≤ M_f ∧
        ‖w.xStar - VariationalAnalysis.proximalOp w.g η w.xStar‖ ≤ M_g) := by rfl

@[simp, grind =]
theorem isBoundedComposite_iff {d : ℕ} {L η : ℝ≥0} {R₀ M_f M_g : ℝ} {w : CompositeInstance d} :
    IsBoundedComposite L η R₀ M_f M_g w ↔
      LipschitzWith L w.grad_f ∧ ‖w.x0 - w.xStar‖ ≤ R₀ ∧ ‖w.grad_f w.xStar‖ ≤ M_f ∧
        ‖w.xStar - VariationalAnalysis.proximalOp w.g η w.xStar‖ ≤ M_g := by rfl

private lemma exists_coeff_max_fin {E_Θ : Type*} [PseudoMetricSpace E_Θ] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) {m : ℕ} {coeff : E_Θ → Fin m → ℝ}
    (hcont : ∀ i : Fin m, ContinuousOn (fun θ ↦ coeff θ i) Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin m, ∀ θ ∈ Θ, |coeff θ i| ≤ C := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨C₀, hC₀, h₀⟩ := exists_abs_le_of_isCompact hΘ (hcont 0)
    obtain ⟨C₁, _, h₁⟩ := ih (fun j ↦ hcont j.succ)
    exact ⟨max C₀ C₁, le_max_of_le_left hC₀, Fin.cases
      (fun θ hθ ↦ (h₀ θ hθ).trans (le_max_left _ _))
      (fun j θ hθ ↦ (h₁ j θ hθ).trans (le_max_right _ _))⟩

private lemma grad_norm_le_of_iter_bound {d : ℕ} {L η : ℝ≥0} {R₀ M_f M_g B : ℝ}
    {w : CompositeInstance d} (hw : IsBoundedComposite L η R₀ M_f M_g w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x - w.xStar‖ ≤ B) :
    ‖w.grad_f x‖ ≤ (L : ℝ) * B + max M_f 0 := by
  have hd := hw.1.dist_le_mul x w.xStar
  rw [dist_eq_norm, dist_eq_norm] at hd
  have h1 := hd.trans (mul_le_mul_of_nonneg_left hx L.coe_nonneg)
  have htri := norm_add_le (w.grad_f x - w.grad_f w.xStar) (w.grad_f w.xStar)
  rw [sub_add_cancel] at htri
  linarith [hw.2.2.1.trans (le_max_left M_f 0)]

private lemma exists_bound_iterSeq_aux {E_Θ : Type*} [PseudoMetricSpace E_Θ] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) {d : ℕ} {L L_θ η : ℝ≥0} (hη : 0 < η)
    {R₀ M_f M_g : ℝ} {Z : Set (CompositeInstance d)}
    (hZ : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w)
    {rules : (k : ℕ) → StepRule E_Θ k} :
    ∀ n : ℕ, (∀ k < n, (rules k).IsRegularOn L_θ Θ) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ m ≤ n, ∀ θ ∈ Θ, ∀ w ∈ Z, ‖iterSeq rules θ w m - w.xStar‖ ≤ B := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨max R₀ 0, le_max_right _ _, fun m hm _ _ w hw ↦ ?_⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    rw [iterSeq_zero]; exact (hZ w hw).2.1.trans (le_max_left _ _)
  | succ n ih =>
    intro hreg
    obtain ⟨B_n, hBn0, hBn⟩ := ih (fun k hk ↦ hreg k (Nat.lt_succ_of_lt hk))
    have hreg_n := hreg n (Nat.lt_succ_self n)
    set G_n : ℝ := (L : ℝ) * B_n + max M_f 0
    cases hr : rules n with
    | grad coeff =>
      rw [hr, StepRule.isRegularOn_grad_iff] at hreg_n
      obtain ⟨C_n, hCn0, hCn⟩ := exists_coeff_max_fin hΘ (fun i ↦ (hreg_n i).continuousOn)
      have hterm0 : 0 ≤ (n + 1 : ℝ) * C_n * G_n := by positivity
      refine ⟨B_n + (n + 1 : ℝ) * C_n * G_n, by positivity, fun m hm θ hθ w hw ↦ ?_⟩
      rcases Nat.of_le_succ hm with hle | rfl
      · exact (hBn m hle θ hθ w hw).trans (by linarith)
      · rw [iterSeq_succ, hr]
        have hsum : ‖∑ i : Fin (n + 1), coeff θ i • w.grad_f (iterSeq rules θ w i.1)‖ ≤
            (n + 1 : ℝ) * C_n * G_n := by
          calc ‖∑ i : Fin (n + 1), coeff θ i • w.grad_f (iterSeq rules θ w i.1)‖
              ≤ ∑ i : Fin (n + 1), ‖coeff θ i • w.grad_f (iterSeq rules θ w i.1)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _i : Fin (n + 1), C_n * G_n := Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hCn i θ hθ) (grad_norm_le_of_iter_bound (hZ w hw)
                  (hBn i.1 (Nat.lt_succ_iff.mp i.2) θ hθ w hw)) (norm_nonneg _) hCn0
            _ = (n + 1 : ℝ) * C_n * G_n := by simp [Finset.sum_const]; ring
        rw [show iterSeq rules θ w n +
              (∑ i : Fin (n + 1), coeff θ i • w.grad_f (iterSeq rules θ w i.1)) - w.xStar =
            (iterSeq rules θ w n - w.xStar) +
              ∑ i : Fin (n + 1), coeff θ i • w.grad_f (iterSeq rules θ w i.1) by abel]
        exact (norm_add_le _ _).trans (add_le_add (hBn n le_rfl θ hθ w hw) hsum)
    | prox τ =>
      rw [hr, StepRule.isRegularOn_prox_iff] at hreg_n
      obtain ⟨τ_min, τ_max, hmin, _, hIcc⟩ :=
        exists_pos_Icc_of_isCompact hΘ hne hreg_n.1.continuousOn hreg_n.2
      set S_n : ℝ := max 1 ((τ_max : ℝ) / (η : ℝ)) * max M_g 0
      refine ⟨B_n + S_n, by positivity, fun m hm θ hθ w hw ↦ ?_⟩
      rcases Nat.of_le_succ hm with hle | rfl
      · exact (hBn m hle θ hθ w hw).trans (by linarith [show 0 ≤ S_n by positivity])
      · rw [iterSeq_succ, hr]
        have h1 : ‖VariationalAnalysis.proximalOp w.g (τ θ) (iterSeq rules θ w n) -
            VariationalAnalysis.proximalOp w.g (τ θ) w.xStar‖ ≤
              ‖iterSeq rules θ w n - w.xStar‖ := by
          have hd := (VariationalAnalysis.lipschitzWith_one_proximalOp w.isProper_g w.convexEpi_g
            w.lsc_g (hreg_n.2 θ hθ)).dist_le_mul (iterSeq rules θ w n) w.xStar
          rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hd
        have h2 : ‖VariationalAnalysis.proximalOp w.g (τ θ) w.xStar - w.xStar‖ ≤ S_n := by
          rw [norm_sub_rev]
          exact norm_sub_proximalOp_le_mul_of_mem_Icc w.isProper_g w.convexEpi_g w.lsc_g
            hη hmin (hIcc θ hθ) ((hZ w hw).2.2.2.trans (le_max_left _ _))
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (h1.trans (hBn n le_rfl θ hθ w hw)) h2)

private lemma exists_bound_subgrad_and_val_aux {E_Θ : Type*} [PseudoMetricSpace E_Θ] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) (hne : Θ.Nonempty) {d K : ℕ} {L L_θ η : ℝ≥0} (hη : 0 < η)
    {R₀ M_f M_g B_x : ℝ} (hBx0 : 0 ≤ B_x) {Z : Set (CompositeInstance d)}
    (hZ : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w)
    {rules : (k : ℕ) → StepRule E_Θ k} (hreg : ∀ k < K, (rules k).IsRegularOn L_θ Θ)
    (hBx : ∀ m ≤ K, ∀ θ ∈ Θ, ∀ w ∈ Z, ‖iterSeq rules θ w m - w.xStar‖ ≤ B_x) :
    ∃ M_sg : ℝ, 0 ≤ M_sg ∧ ∀ θ ∈ Θ, ∀ w ∈ Z,
      (∀ k : Fin (K + 1), ‖subgradSeq rules K θ w k‖ ≤ M_sg) ∧
      (∀ k : Fin (K + 1), |(compValVec rules K θ w).ofLp k| ≤ M_sg * B_x) := by
  set G_max : ℝ := (L : ℝ) * B_x + max M_f 0
  have hG0 : 0 ≤ G_max := by positivity
  have hf_val_bd : ∀ m ≤ K, ∀ θ ∈ Θ, ∀ w ∈ Z,
      |w.f (iterSeq rules θ w m) - w.f w.xStar| ≤ G_max * B_x := fun m hm θ hθ w hw ↦ by
    have hf_lip := abs_apply_sub_le_of_hasGradientAt w.hasGrad_f (hZ w hw).1 w.xStar
      (iterSeq rules θ w m) w.xStar
    rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)] at hf_lip
    have hx_le := hBx m hm θ hθ w hw
    have hC_le : ‖w.grad_f w.xStar‖ + (L : ℝ) * ‖iterSeq rules θ w m - w.xStar‖ ≤ G_max := by
      dsimp only [G_max]; nlinarith [L.coe_nonneg, (hZ w hw).2.2.1.trans (le_max_left M_f 0)]
    exact hf_lip.trans (mul_le_mul hC_le hx_le (norm_nonneg _) hG0)
  have hstep_bd : ∀ j : Fin K, ∃ M_j : ℝ, 0 ≤ M_j ∧ ∀ θ ∈ Θ, ∀ w ∈ Z,
      ‖subgradSeq rules K θ w j.succ‖ ≤ M_j ∧
      |(compValVec rules K θ w).ofLp j.succ| ≤ M_j * B_x := fun j ↦ by
    have hj_reg := hreg j.1 j.2
    cases hr : rules j.1 with
    | grad _ =>
      refine ⟨G_max, hG0, fun θ hθ w hw ↦ ?_⟩
      rw [subgradSeq_succ, compValVec_apply_succ, hr]
      exact ⟨grad_norm_le_of_iter_bound (hZ w hw) (hBx (j.1 + 1) j.2 θ hθ w hw),
        hf_val_bd (j.1 + 1) j.2 θ hθ w hw⟩
    | prox τ =>
      rw [hr, StepRule.isRegularOn_prox_iff] at hj_reg
      obtain ⟨τ_min, _, hmin, _, hIcc⟩ :=
        exists_pos_Icc_of_isCompact hΘ hne hj_reg.1.continuousOn hj_reg.2
      have hmin_pos : (0 : ℝ) < τ_min := NNReal.coe_pos.2 hmin
      set R_min : ℝ := max 1 ((τ_min : ℝ) / (η : ℝ)) * max M_g 0
      set M_j : ℝ := max G_max ((B_x + R_min) / (τ_min : ℝ))
      refine ⟨M_j, le_max_of_le_left hG0, fun θ hθ w hw ↦ ?_⟩
      rw [subgradSeq_succ, compValVec_apply_succ, hr]
      have hτ : 0 < τ θ := hj_reg.2 θ hθ
      have hiter_eq : iterSeq rules θ w (j.1 + 1) =
          VariationalAnalysis.proximalOp w.g (τ θ) (iterSeq rules θ w j.1) := by
        rw [iterSeq_succ, hr]
      have hres_min : ‖w.xStar - VariationalAnalysis.proximalOp w.g τ_min w.xStar‖ ≤ R_min :=
        norm_sub_proximalOp_le_mul_of_mem_Icc w.isProper_g w.convexEpi_g w.lsc_g
          hη hmin ⟨le_rfl, le_rfl⟩ ((hZ w hw).2.2.2.trans (le_max_left _ _))
      have hdiv : ‖iterSeq rules θ w j.1 - iterSeq rules θ w (j.1 + 1)‖ / (τ θ : ℝ) ≤
          (B_x + R_min) / (τ_min : ℝ) := by
        rw [hiter_eq]
        exact (VariationalAnalysis.norm_sub_proximalOp_div_le_of_le w.isProper_g w.convexEpi_g
          w.lsc_g hmin (hIcc θ hθ).1 (iterSeq rules θ w j.1) w.xStar).trans
          (div_le_div_of_nonneg_right
            (add_le_add (hBx j.1 (Nat.le_of_lt j.2) θ hθ w hw) hres_min) hmin_pos.le)
      have hsg : ‖(τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - iterSeq rules θ w (j.1 + 1))‖ ≤ M_j := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_pos.2 hτ).le),
          ← div_eq_inv_mul]
        exact hdiv.trans (le_max_right _ _)
      refine ⟨hsg, ?_⟩
      set p := iterSeq rules θ w (j.1 + 1)
      have hp_top : w.g p ≠ ⊤ := hiter_eq ▸ VariationalAnalysis.apply_proximalOp_ne_top
        w.isProper_g w.convexEpi_g w.lsc_g hτ (iterSeq rules θ w j.1)
      have hsub_p : (τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - p) ∈
          TauCeti.subdifferential (innerₗ _) w.g p := by
        simpa only [p, hiter_eq] using VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
          w.isProper_g w.convexEpi_g w.lsc_g hτ (iterSeq rules θ w j.1)
      have hub : (w.g p).toReal - (w.g w.xStar).toReal ≤ M_j * B_x := by
        have hi := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hsub_p
          w.g_xStar_ne_top
        rw [innerₗ_apply_apply] at hi
        have hneg : ⟪p - w.xStar, (τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - p)⟫_ℝ =
            -⟪w.xStar - p, (τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - p)⟫_ℝ := by
          rw [← inner_neg_left, neg_sub]
        calc (w.g p).toReal - (w.g w.xStar).toReal
            ≤ ⟪p - w.xStar, (τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - p)⟫_ℝ := by linarith
          _ ≤ ‖p - w.xStar‖ * ‖(τ θ : ℝ)⁻¹ • (iterSeq rules θ w j.1 - p)‖ := real_inner_le_norm _ _
          _ ≤ B_x * M_j := mul_le_mul (hBx (j.1 + 1) j.2 θ hθ w hw) hsg (norm_nonneg _) hBx0
          _ = M_j * B_x := mul_comm _ _
      have hlb : (w.g w.xStar).toReal - (w.g p).toReal ≤ M_j * B_x := by
        have hmin_eq : (w.f w.xStar : EReal) + w.g w.xStar ≤ (w.f p : EReal) + w.g p :=
          isMinOn_univ_iff.mp w.isMin p
        rw [← EReal.coe_toReal w.g_xStar_ne_top (w.isProper_g.ne_bot w.xStar),
          ← EReal.coe_toReal hp_top (w.isProper_g.ne_bot p), ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hmin_eq
        have hgm : G_max * B_x ≤ M_j * B_x := mul_le_mul_of_nonneg_right (le_max_left _ _) hBx0
        linarith [(le_abs_self (w.f p - w.f w.xStar)).trans (hf_val_bd (j.1 + 1) j.2 θ hθ w hw)]
      exact abs_le.mpr ⟨by linarith, hub⟩
  classical
  let M_fin : Fin K → ℝ := fun j ↦ (hstep_bd j).choose
  have hM_fin : ∀ j : Fin K, 0 ≤ M_fin j ∧ ∀ θ ∈ Θ, ∀ w ∈ Z,
      ‖subgradSeq rules K θ w j.succ‖ ≤ M_fin j ∧
      |(compValVec rules K θ w).ofLp j.succ| ≤ M_fin j * B_x := fun j ↦ (hstep_bd j).choose_spec
  set M_sg : ℝ := G_max + ∑ j : Fin K, M_fin j
  have hM_sum0 : 0 ≤ ∑ j : Fin K, M_fin j := Finset.sum_nonneg fun j _ ↦ (hM_fin j).1
  have hG_le : G_max ≤ M_sg := by dsimp only [M_sg]; linarith
  have hMj_le : ∀ j : Fin K, M_fin j ≤ M_sg := fun j ↦ by
    have h1 := Finset.single_le_sum (fun i _ ↦ (hM_fin i).1) (Finset.mem_univ j)
    dsimp only [M_sg]; linarith
  refine ⟨M_sg, by positivity, fun θ hθ w hw ↦ ⟨?_, ?_⟩⟩
  · refine Fin.cases ?_ (fun j ↦ ((hM_fin j).2 θ hθ w hw).1.trans (hMj_le j))
    rw [subgradSeq_zero, ← iterSeq_zero rules θ w]
    exact (grad_norm_le_of_iter_bound (hZ w hw) (hBx 0 (Nat.zero_le K) θ hθ w hw)).trans hG_le
  · refine Fin.cases ?_ (fun j ↦ ((hM_fin j).2 θ hθ w hw).2.trans
      (mul_le_mul_of_nonneg_right (hMj_le j) hBx0))
    rw [compValVec_apply_zero, ← iterSeq_zero rules θ w]
    exact (hf_val_bd 0 (Nat.zero_le K) θ hθ w hw).trans (mul_le_mul_of_nonneg_right hG_le hBx0)

private lemma exists_lip_iterSeq_aux {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    {Θ : Set E_Θ} (hΘ : IsCompact Θ) (hne : Θ.Nonempty) {d : ℕ} {L L_θ η : ℝ≥0} (hη : 0 < η)
    {R₀ M_f M_g : ℝ} {Z : Set (CompositeInstance d)}
    (hZ : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w)
    {rules : (k : ℕ) → StepRule E_Θ k} :
    ∀ n : ℕ, (∀ k < n, (rules k).IsRegularOn L_θ Θ) →
      ∃ L_it : ℝ, 0 ≤ L_it ∧ ∀ m ≤ n, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ w ∈ Z,
        ‖iterSeq rules θ₁ w m - iterSeq rules θ₂ w m‖ ≤ L_it * ‖θ₁ - θ₂‖ := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨0, le_rfl, fun m hm _ _ _ _ _ _ ↦ ?_⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  | succ n ih =>
    intro hreg
    obtain ⟨L_n, hLn0, hLn⟩ := ih (fun k hk ↦ hreg k (Nat.lt_succ_of_lt hk))
    obtain ⟨B_n, hBn0, hBn⟩ :=
      exists_bound_iterSeq_aux hΘ hne hη hZ n (fun k hk ↦ hreg k (Nat.lt_succ_of_lt hk))
    have hreg_n := hreg n (Nat.lt_succ_self n)
    set G_n : ℝ := (L : ℝ) * B_n + max M_f 0
    cases hr : rules n with
    | grad coeff =>
      rw [hr, StepRule.isRegularOn_grad_iff] at hreg_n
      obtain ⟨C_n, hCn0, hCn⟩ := exists_coeff_max_fin hΘ (fun i ↦ (hreg_n i).continuousOn)
      set L_step : ℝ := L_n + (n + 1 : ℝ) * ((L_θ : ℝ) * G_n + C_n * (L : ℝ) * L_n)
      have hLn_le : L_n ≤ L_step := by
        dsimp only [L_step]
        linarith [show 0 ≤ (n + 1 : ℝ) * ((L_θ : ℝ) * G_n + C_n * (L : ℝ) * L_n) by positivity]
      refine ⟨L_step, by positivity, fun m hm θ₁ hθ₁ θ₂ hθ₂ w hw ↦ ?_⟩
      rcases Nat.of_le_succ hm with hle | rfl
      · exact (hLn m hle θ₁ hθ₁ θ₂ hθ₂ w hw).trans
          (mul_le_mul_of_nonneg_right hLn_le (norm_nonneg _))
      · rw [iterSeq_succ, iterSeq_succ, hr]
        have hterm : ∀ i : Fin (n + 1),
            ‖coeff θ₁ i • w.grad_f (iterSeq rules θ₁ w i.1) -
              coeff θ₂ i • w.grad_f (iterSeq rules θ₂ w i.1)‖ ≤
              ((L_θ : ℝ) * G_n + C_n * (L : ℝ) * L_n) * ‖θ₁ - θ₂‖ := fun i ↦ by
          rw [show coeff θ₁ i • w.grad_f (iterSeq rules θ₁ w i.1) -
                coeff θ₂ i • w.grad_f (iterSeq rules θ₂ w i.1) =
              (coeff θ₁ i - coeff θ₂ i) • w.grad_f (iterSeq rules θ₁ w i.1) +
                coeff θ₂ i • (w.grad_f (iterSeq rules θ₁ w i.1) -
                  w.grad_f (iterSeq rules θ₂ w i.1)) by rw [sub_smul, smul_sub]; abel]
          have hcd : |coeff θ₁ i - coeff θ₂ i| ≤ (L_θ : ℝ) * ‖θ₁ - θ₂‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using (hreg_n i).dist_le_mul θ₁ hθ₁ θ₂ hθ₂
          have hgd : ‖w.grad_f (iterSeq rules θ₁ w i.1) - w.grad_f (iterSeq rules θ₂ w i.1)‖ ≤
              (L : ℝ) * (L_n * ‖θ₁ - θ₂‖) := by
            have hd := (hZ w hw).1.dist_le_mul (iterSeq rules θ₁ w i.1) (iterSeq rules θ₂ w i.1)
            rw [dist_eq_norm, dist_eq_norm] at hd
            exact hd.trans (mul_le_mul_of_nonneg_left
              (hLn i.1 (Nat.lt_succ_iff.mp i.2) θ₁ hθ₁ θ₂ hθ₂ w hw) L.coe_nonneg)
          calc ‖(coeff θ₁ i - coeff θ₂ i) • w.grad_f (iterSeq rules θ₁ w i.1) +
                coeff θ₂ i • (w.grad_f (iterSeq rules θ₁ w i.1) -
                  w.grad_f (iterSeq rules θ₂ w i.1))‖
              ≤ |coeff θ₁ i - coeff θ₂ i| * ‖w.grad_f (iterSeq rules θ₁ w i.1)‖ +
                |coeff θ₂ i| * ‖w.grad_f (iterSeq rules θ₁ w i.1) -
                  w.grad_f (iterSeq rules θ₂ w i.1)‖ := (norm_add_le _ _).trans_eq (by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
            _ ≤ ((L_θ : ℝ) * ‖θ₁ - θ₂‖) * G_n + C_n * ((L : ℝ) * (L_n * ‖θ₁ - θ₂‖)) :=
                add_le_add
                  (mul_le_mul hcd (grad_norm_le_of_iter_bound (hZ w hw)
                    (hBn i.1 (Nat.lt_succ_iff.mp i.2) θ₁ hθ₁ w hw)) (norm_nonneg _) (by positivity))
                  (mul_le_mul (hCn i θ₂ hθ₂) hgd (norm_nonneg _) hCn0)
            _ = ((L_θ : ℝ) * G_n + C_n * (L : ℝ) * L_n) * ‖θ₁ - θ₂‖ := by ring
        have hsum : ‖∑ i : Fin (n + 1), coeff θ₁ i • w.grad_f (iterSeq rules θ₁ w i.1) -
            ∑ i : Fin (n + 1), coeff θ₂ i • w.grad_f (iterSeq rules θ₂ w i.1)‖ ≤
            (n + 1 : ℝ) * ((L_θ : ℝ) * G_n + C_n * (L : ℝ) * L_n) * ‖θ₁ - θ₂‖ := by
          rw [← Finset.sum_sub_distrib]
          exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
            (by simp [Finset.sum_const]; ring))
        rw [show (iterSeq rules θ₁ w n +
              ∑ i : Fin (n + 1), coeff θ₁ i • w.grad_f (iterSeq rules θ₁ w i.1)) -
            (iterSeq rules θ₂ w n +
              ∑ i : Fin (n + 1), coeff θ₂ i • w.grad_f (iterSeq rules θ₂ w i.1)) =
            (iterSeq rules θ₁ w n - iterSeq rules θ₂ w n) +
              (∑ i : Fin (n + 1), coeff θ₁ i • w.grad_f (iterSeq rules θ₁ w i.1) -
                ∑ i : Fin (n + 1), coeff θ₂ i • w.grad_f (iterSeq rules θ₂ w i.1)) by abel]
        have h1 := hLn n le_rfl θ₁ hθ₁ θ₂ hθ₂ w hw
        exact (norm_add_le _ _).trans (by dsimp only [L_step]; linarith)
    | prox τ =>
      rw [hr, StepRule.isRegularOn_prox_iff] at hreg_n
      obtain ⟨τ_min, _, hmin, _, hIcc⟩ :=
        exists_pos_Icc_of_isCompact hΘ hne hreg_n.1.continuousOn hreg_n.2
      have hmin_pos : (0 : ℝ) < τ_min := NNReal.coe_pos.2 hmin
      set R_min : ℝ := max 1 ((τ_min : ℝ) / (η : ℝ)) * max M_g 0
      set M_res : ℝ := (B_n + R_min) / (τ_min : ℝ)
      set L_step : ℝ := L_n + (L_θ : ℝ) * M_res
      have hLn_le : L_n ≤ L_step := by
        dsimp only [L_step]; linarith [show 0 ≤ (L_θ : ℝ) * M_res by positivity]
      refine ⟨L_step, by positivity, fun m hm θ₁ hθ₁ θ₂ hθ₂ w hw ↦ ?_⟩
      rcases Nat.of_le_succ hm with hle | rfl
      · exact (hLn m hle θ₁ hθ₁ θ₂ hθ₂ w hw).trans
          (mul_le_mul_of_nonneg_right hLn_le (norm_nonneg _))
      · rw [iterSeq_succ, iterSeq_succ, hr]
        have hjoint := VariationalAnalysis.norm_proximalOp_sub_proximalOp_le_add w.isProper_g
          w.convexEpi_g w.lsc_g (hreg_n.2 θ₁ hθ₁) (hreg_n.2 θ₂ hθ₂)
          (iterSeq rules θ₁ w n) (iterSeq rules θ₂ w n)
        have hres_min : ‖w.xStar - VariationalAnalysis.proximalOp w.g τ_min w.xStar‖ ≤ R_min :=
          norm_sub_proximalOp_le_mul_of_mem_Icc w.isProper_g w.convexEpi_g w.lsc_g
            hη hmin ⟨le_rfl, le_rfl⟩ ((hZ w hw).2.2.2.trans (le_max_left _ _))
        have hres2 : ‖iterSeq rules θ₂ w n -
            VariationalAnalysis.proximalOp w.g (τ θ₂) (iterSeq rules θ₂ w n)‖ / (τ θ₂ : ℝ) ≤
            M_res :=
          (VariationalAnalysis.norm_sub_proximalOp_div_le_of_le w.isProper_g w.convexEpi_g
            w.lsc_g hmin (hIcc θ₂ hθ₂).1 (iterSeq rules θ₂ w n) w.xStar).trans
            (div_le_div_of_nonneg_right
              (add_le_add (hBn n le_rfl θ₂ hθ₂ w hw) hres_min) hmin_pos.le)
        have hτ_lip : |(τ θ₁ : ℝ) - (τ θ₂ : ℝ)| ≤ (L_θ : ℝ) * ‖θ₁ - θ₂‖ := by
          have hd := hreg_n.1.dist_le_mul θ₁ hθ₁ θ₂ hθ₂
          rwa [NNReal.dist_eq, dist_eq_norm] at hd
        have hprod : |(τ θ₁ : ℝ) - (τ θ₂ : ℝ)| *
            (‖iterSeq rules θ₂ w n -
              VariationalAnalysis.proximalOp w.g (τ θ₂) (iterSeq rules θ₂ w n)‖ / (τ θ₂ : ℝ)) ≤
            ((L_θ : ℝ) * M_res) * ‖θ₁ - θ₂‖ :=
          (mul_le_mul hτ_lip hres2 (by positivity) (by positivity)).trans_eq (by ring)
        have hprev := hLn n le_rfl θ₁ hθ₁ θ₂ hθ₂ w hw
        dsimp only [L_step]; linarith

/-- Parameterized Lipschitz bound in `LiftedSpace K` for any problem family mapped into
`CompositeInstance d` with bounded initial subgradient `g0` and initial value gap `F0`. -/
theorem exists_lip_lifted_of_composite {E_Θ ι : Type*} [NormedAddCommGroup E_Θ]
    {Θ : Set E_Θ} (hΘ : IsCompact Θ) {d K : ℕ} {L L_θ η : ℝ≥0} (hη : 0 < η)
    {R₀ M_0 M_f M_g : ℝ} {S : Set ι} (toComp : ι → CompositeInstance d)
    (hS : ∀ s ∈ S, IsBoundedComposite L η R₀ M_f M_g (toComp s))
    {rules : (k : ℕ) → StepRule E_Θ k} (hreg : ∀ k < K, (rules k).IsRegularOn L_θ Θ)
    (g0 : ι → EuclideanSpace ℝ (Fin d)) (hg0 : ∀ s ∈ S, ‖g0 s‖ ≤ M_0) (F0 : ι → ℝ) :
    ∃ L_bar > 0, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ s ∈ S,
      ‖(WithLp.toLp 2 (gramMatrix (stackCols ((toComp s).x0 - (toComp s).xStar)
          (Fin.cases (g0 s) fun j : Fin K ↦ subgradSeq rules K θ₁ (toComp s) j.succ)),
        WithLp.toLp 2 (Fin.cases (F0 s) fun j : Fin K ↦
          (compValVec rules K θ₁ (toComp s)).ofLp j.succ)) : LiftedSpace K) -
      WithLp.toLp 2 (gramMatrix (stackCols ((toComp s).x0 - (toComp s).xStar)
          (Fin.cases (g0 s) fun j : Fin K ↦ subgradSeq rules K θ₂ (toComp s) j.succ)),
        WithLp.toLp 2 (Fin.cases (F0 s) fun j : Fin K ↦
          (compValVec rules K θ₂ (toComp s)).ofLp j.succ))‖ ≤ L_bar * ‖θ₁ - θ₂‖ := by
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  · let Z : Set (CompositeInstance d) := toComp '' S
    have hZ : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w := by
      rintro w ⟨s, hs, rfl⟩; exact hS s hs
    obtain ⟨B_x, hBx0, hBx⟩ := exists_bound_iterSeq_aux hΘ hne hη hZ K hreg
    obtain ⟨M_sg, hMsg0, hMsg⟩ := exists_bound_subgrad_and_val_aux hΘ hne hη hBx0 hZ hreg hBx
    obtain ⟨L_it, hLit0, hLit⟩ := exists_lip_iterSeq_aux hΘ hne hη hZ K hreg
    set B_col : ℝ := max (max R₀ 0) (max M_0 M_sg)
    have hBcol0 : 0 ≤ B_col := le_max_of_le_left (le_max_right _ _)
    set G_max : ℝ := (L : ℝ) * B_x + max M_f 0
    have hG0 : 0 ≤ G_max := by positivity
    have hsg_val_lip : ∀ j : Fin K, ∃ C_j : ℝ, 0 ≤ C_j ∧ ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ w ∈ Z,
        ‖subgradSeq rules K θ₁ w j.succ - subgradSeq rules K θ₂ w j.succ‖ ≤ C_j * ‖θ₁ - θ₂‖ ∧
        |(compValVec rules K θ₁ w).ofLp j.succ - (compValVec rules K θ₂ w).ofLp j.succ| ≤
          C_j * ‖θ₁ - θ₂‖ := fun j ↦ by
      have hj_reg := hreg j.1 j.2
      cases hr : rules j.1 with
      | grad _ =>
        set C_j : ℝ := max ((L : ℝ) * L_it) (G_max * L_it)
        refine ⟨C_j, by positivity, fun θ₁ hθ₁ θ₂ hθ₂ w hw ↦ ?_⟩
        rw [subgradSeq_succ, subgradSeq_succ, compValVec_apply_succ, compValVec_apply_succ, hr]
        have hdx := hLit (j.1 + 1) j.2 θ₁ hθ₁ θ₂ hθ₂ w hw
        refine ⟨?_, ?_⟩
        · have hd := (hZ w hw).1.dist_le_mul (iterSeq rules θ₁ w (j.1 + 1))
            (iterSeq rules θ₂ w (j.1 + 1))
          rw [dist_eq_norm, dist_eq_norm] at hd
          have h1 := hd.trans (mul_le_mul_of_nonneg_left hdx L.coe_nonneg)
          rw [← mul_assoc] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        · rw [show (w.f (iterSeq rules θ₁ w (j.1 + 1)) - w.f w.xStar) -
              (w.f (iterSeq rules θ₂ w (j.1 + 1)) - w.f w.xStar) =
              w.f (iterSeq rules θ₁ w (j.1 + 1)) - w.f (iterSeq rules θ₂ w (j.1 + 1)) by ring]
          have hmv := abs_apply_sub_le_of_hasGradientAt w.hasGrad_f (hZ w hw).1 w.xStar
            (iterSeq rules θ₁ w (j.1 + 1)) (iterSeq rules θ₂ w (j.1 + 1))
          have hmax_x := max_le (hBx (j.1 + 1) j.2 θ₁ hθ₁ w hw) (hBx (j.1 + 1) j.2 θ₂ hθ₂ w hw)
          have hC_le : ‖w.grad_f w.xStar‖ + (L : ℝ) *
              max ‖iterSeq rules θ₁ w (j.1 + 1) - w.xStar‖
                ‖iterSeq rules θ₂ w (j.1 + 1) - w.xStar‖ ≤ G_max := by
            dsimp only [G_max]; nlinarith [L.coe_nonneg, (hZ w hw).2.2.1.trans (le_max_left M_f 0)]
          have h2 := hmv.trans (mul_le_mul hC_le hdx (norm_nonneg _) hG0)
          rw [← mul_assoc] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      | prox τ =>
        rw [hr, StepRule.isRegularOn_prox_iff] at hj_reg
        obtain ⟨τ_min, _, hmin, _, hIcc⟩ :=
          exists_pos_Icc_of_isCompact hΘ hne hj_reg.1.continuousOn hj_reg.2
        have hmin_pos : (0 : ℝ) < τ_min := NNReal.coe_pos.2 hmin
        set C_j : ℝ := max ((τ_min : ℝ)⁻¹ * (2 * L_it + M_sg * (L_θ : ℝ))) (M_sg * L_it)
        refine ⟨C_j, by positivity, fun θ₁ hθ₁ θ₂ hθ₂ w hw ↦ ?_⟩
        rw [subgradSeq_succ, subgradSeq_succ, compValVec_apply_succ, compValVec_apply_succ, hr]
        have hdx0 := hLit j.1 (Nat.le_of_lt j.2) θ₁ hθ₁ θ₂ hθ₂ w hw
        have hdx1 := hLit (j.1 + 1) j.2 θ₁ hθ₁ θ₂ hθ₂ w hw
        have hiter₁ : iterSeq rules θ₁ w (j.1 + 1) =
            VariationalAnalysis.proximalOp w.g (τ θ₁) (iterSeq rules θ₁ w j.1) := by
          rw [iterSeq_succ, hr]
        have hiter₂ : iterSeq rules θ₂ w (j.1 + 1) =
            VariationalAnalysis.proximalOp w.g (τ θ₂) (iterSeq rules θ₂ w j.1) := by
          rw [iterSeq_succ, hr]
        have hsg₁_bd : ‖(τ θ₁ : ℝ)⁻¹ • (iterSeq rules θ₁ w j.1 - iterSeq rules θ₁ w (j.1 + 1))‖ ≤
            M_sg := by
          have h := (hMsg θ₁ hθ₁ w hw).1 j.succ; rwa [subgradSeq_succ, hr] at h
        have hsg₂_bd : ‖(τ θ₂ : ℝ)⁻¹ • (iterSeq rules θ₂ w j.1 - iterSeq rules θ₂ w (j.1 + 1))‖ ≤
            M_sg := by
          have h := (hMsg θ₂ hθ₂ w hw).1 j.succ; rwa [subgradSeq_succ, hr] at h
        refine ⟨?_, ?_⟩
        · have hinv := norm_inv_smul_sub_inv_smul_le hmin_pos
            (NNReal.coe_le_coe.2 (hIcc θ₁ hθ₁).1) (NNReal.coe_le_coe.2 (hIcc θ₂ hθ₂).1)
            (iterSeq rules θ₁ w j.1 - iterSeq rules θ₁ w (j.1 + 1)) hsg₂_bd
          have hdiff : ‖(iterSeq rules θ₁ w j.1 - iterSeq rules θ₁ w (j.1 + 1)) -
              (iterSeq rules θ₂ w j.1 - iterSeq rules θ₂ w (j.1 + 1))‖ ≤
              2 * L_it * ‖θ₁ - θ₂‖ := by
            rw [show (iterSeq rules θ₁ w j.1 - iterSeq rules θ₁ w (j.1 + 1)) -
                (iterSeq rules θ₂ w j.1 - iterSeq rules θ₂ w (j.1 + 1)) =
              (iterSeq rules θ₁ w j.1 - iterSeq rules θ₂ w j.1) -
                (iterSeq rules θ₁ w (j.1 + 1) - iterSeq rules θ₂ w (j.1 + 1)) by abel]
            exact (norm_sub_le _ _).trans (by linarith)
          have hτ_lip : |(τ θ₁ : ℝ) - (τ θ₂ : ℝ)| ≤ (L_θ : ℝ) * ‖θ₁ - θ₂‖ := by
            have hd := hj_reg.1.dist_le_mul θ₁ hθ₁ θ₂ hθ₂
            rwa [NNReal.dist_eq, dist_eq_norm] at hd
          have hinner : ‖(iterSeq rules θ₁ w j.1 - iterSeq rules θ₁ w (j.1 + 1)) -
              (iterSeq rules θ₂ w j.1 - iterSeq rules θ₂ w (j.1 + 1))‖ +
              M_sg * |(τ θ₁ : ℝ) - (τ θ₂ : ℝ)| ≤ (2 * L_it + M_sg * (L_θ : ℝ)) * ‖θ₁ - θ₂‖ := by
            linarith [mul_le_mul_of_nonneg_left hτ_lip hMsg0]
          have hstep := hinv.trans (mul_le_mul_of_nonneg_left hinner (inv_nonneg.2 hmin_pos.le))
          rw [← mul_assoc] at hstep
          exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        · rw [show ((w.g (iterSeq rules θ₁ w (j.1 + 1))).toReal - (w.g w.xStar).toReal) -
              ((w.g (iterSeq rules θ₂ w (j.1 + 1))).toReal - (w.g w.xStar).toReal) =
              (w.g (iterSeq rules θ₁ w (j.1 + 1))).toReal -
                (w.g (iterSeq rules θ₂ w (j.1 + 1))).toReal by ring]
          have hval := VariationalAnalysis.abs_toReal_apply_proximalOp_sub_le w.isProper_g
            w.convexEpi_g w.lsc_g (hj_reg.2 θ₁ hθ₁) (hj_reg.2 θ₂ hθ₂)
            (iterSeq rules θ₁ w j.1) (iterSeq rules θ₂ w j.1)
          dsimp only at hval
          rw [← hiter₁, ← hiter₂] at hval
          have hdiv₁ : ‖iterSeq rules θ₁ w j.1 - iterSeq rules θ₁ w (j.1 + 1)‖ / (τ θ₁ : ℝ) ≤
              M_sg := by
            rw [div_eq_inv_mul]
            simpa [norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_pos.2 (hj_reg.2 θ₁ hθ₁)).le)]
              using hsg₁_bd
          have hdiv₂ : ‖iterSeq rules θ₂ w j.1 - iterSeq rules θ₂ w (j.1 + 1)‖ / (τ θ₂ : ℝ) ≤
              M_sg := by
            rw [div_eq_inv_mul]
            simpa [norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_pos.2 (hj_reg.2 θ₂ hθ₂)).le)]
              using hsg₂_bd
          have h2 := hval.trans (mul_le_mul (max_le hdiv₁ hdiv₂) hdx1 (norm_nonneg _) hMsg0)
          rw [← mul_assoc] at h2
          exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    classical
    let C_fin : Fin K → ℝ := fun j ↦ (hsg_val_lip j).choose
    have hC_fin : ∀ j : Fin K, 0 ≤ C_fin j ∧ ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ w ∈ Z,
        ‖subgradSeq rules K θ₁ w j.succ - subgradSeq rules K θ₂ w j.succ‖ ≤
          C_fin j * ‖θ₁ - θ₂‖ ∧
        |(compValVec rules K θ₁ w).ofLp j.succ - (compValVec rules K θ₂ w).ofLp j.succ| ≤
          C_fin j * ‖θ₁ - θ₂‖ := fun j ↦ (hsg_val_lip j).choose_spec
    set C_all : ℝ := ∑ j : Fin K, C_fin j
    have hCall0 : 0 ≤ C_all := Finset.sum_nonneg fun j _ ↦ (hC_fin j).1
    have hCj_le : ∀ j : Fin K, C_fin j ≤ C_all := fun j ↦
      Finset.single_le_sum (fun i _ ↦ (hC_fin i).1) (Finset.mem_univ j)
    set L_bar : ℝ := 1 + 2 * (K + 2 : ℝ) * B_col * C_all + (K + 1 : ℝ) * C_all
    refine ⟨L_bar, by positivity, fun θ₁ hθ₁ θ₂ hθ₂ s hs ↦ ?_⟩
    have hw : toComp s ∈ Z := ⟨s, hs, rfl⟩
    have hpair := liftedPair_sub_norm_le ((toComp s).x0 - (toComp s).xStar)
      (Fin.cases (g0 s) fun j : Fin K ↦ subgradSeq rules K θ₁ (toComp s) j.succ)
      (Fin.cases (g0 s) fun j : Fin K ↦ subgradSeq rules K θ₂ (toComp s) j.succ)
      (WithLp.toLp 2 (Fin.cases (F0 s) fun j : Fin K ↦
        (compValVec rules K θ₁ (toComp s)).ofLp j.succ))
      (WithLp.toLp 2 (Fin.cases (F0 s) fun j : Fin K ↦
        (compValVec rules K θ₂ (toComp s)).ofLp j.succ))
      hBcol0 (mul_nonneg hCall0 (norm_nonneg _)) (mul_nonneg hCall0 (norm_nonneg _))
      ((hS s hs).2.1.trans ((le_max_left R₀ 0).trans (le_max_left _ _)))
      (Fin.cases ((hg0 s hs).trans ((le_max_left _ _).trans (le_max_right _ _))) fun j ↦
        ((hMsg θ₁ hθ₁ _ hw).1 j.succ).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (Fin.cases ((hg0 s hs).trans ((le_max_left _ _).trans (le_max_right _ _))) fun j ↦
        ((hMsg θ₂ hθ₂ _ hw).1 j.succ).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (Fin.cases (by simp [mul_nonneg hCall0 (norm_nonneg _)]) fun j ↦
        ((hC_fin j).2 θ₁ hθ₁ θ₂ hθ₂ _ hw).1.trans
          (mul_le_mul_of_nonneg_right (hCj_le j) (norm_nonneg _)))
      (Fin.cases (by simp [mul_nonneg hCall0 (norm_nonneg _)]) fun j ↦
        ((hC_fin j).2 θ₁ hθ₁ θ₂ hθ₂ _ hw).2.trans
          (mul_le_mul_of_nonneg_right (hCj_le j) (norm_nonneg _)))
    dsimp only [L_bar]
    nlinarith [norm_nonneg (θ₁ - θ₂)]

/-- **Uniform boundedness of iterates, subgradients, and lifted representations** over compact `Θ`
and uniformly bounded composite problem class `Z` (Appendix B.1, Lemma 4). -/
theorem exists_bound_algoLifted {E_Θ : Type*} [PseudoMetricSpace E_Θ] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) {d K : ℕ} {L L_θ η : ℝ≥0} (hη : 0 < η) {R₀ M_f M_g : ℝ}
    {Z : Set (CompositeInstance d)}
    (hZ : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w)
    {rules : (k : ℕ) → StepRule E_Θ k} (hreg : ∀ k < K, (rules k).IsRegularOn L_θ Θ) :
    ∃ B > 0, ∀ θ ∈ Θ, ∀ w ∈ Z,
      (∀ k : Fin (K + 1), ‖iterSeq rules θ w k.1 - w.xStar‖ ≤ B) ∧
      (∀ k : Fin (K + 1), ‖subgradSeq rules K θ w k‖ ≤ B) ∧
      ‖algoLifted rules K θ w‖ ≤ B := by
  rcases Θ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨B_x, hBx0, hBx⟩ := exists_bound_iterSeq_aux hΘ hne hη hZ K hreg
    obtain ⟨M_sg, hMsg0, hMsg⟩ := exists_bound_subgrad_and_val_aux hΘ hne hη hBx0 hZ hreg hBx
    set B_col : ℝ := max (max R₀ 0) M_sg
    have hBcol0 : 0 ≤ B_col := le_max_of_le_right hMsg0
    set B : ℝ := 1 + B_x + B_col + (K + 2 : ℝ) * B_col ^ 2 + (K + 1 : ℝ) * (M_sg * B_x)
    refine ⟨B, by positivity, fun θ hθ w hw ↦ ⟨?_, ?_, ?_⟩⟩
    · intro k
      exact (hBx k.1 (Nat.lt_succ_iff.mp k.2) θ hθ w hw).trans
        (by dsimp only [B]; linarith [show 0 ≤ 1 + B_col + (K + 2 : ℝ) * B_col ^ 2 +
          (K + 1 : ℝ) * (M_sg * B_x) by positivity])
    · intro k
      exact ((hMsg θ hθ w hw).1 k).trans ((le_max_right _ _).trans
        (by dsimp only [B]; linarith [show 0 ≤ 1 + B_x + (K + 2 : ℝ) * B_col ^ 2 +
          (K + 1 : ℝ) * (M_sg * B_x) by positivity]))
    · have hfst : ‖(algoLifted rules K θ w).fst‖ ≤ (K + 2 : ℝ) * B_col ^ 2 :=
        norm_gramMatrix_stackCols_le _ _ hBcol0
          ((hZ w hw).2.1.trans ((le_max_left R₀ 0).trans (le_max_left _ _)))
          (fun k ↦ ((hMsg θ hθ w hw).1 k).trans (le_max_right _ _))
      have hsnd : ‖(algoLifted rules K θ w).snd‖ ≤ (K + 1 : ℝ) * (M_sg * B_x) := by
        simpa [algoLifted_snd, Nat.cast_add, Nat.cast_one] using
          norm_euclidean_le_of_forall_le _ (mul_nonneg hMsg0 hBx0) (hMsg θ hθ w hw).2
      exact (liftedSpace_norm_le_add _).trans (by dsimp only [B]; linarith)

/-- **Boundedness of the lifted union support $\Xi^\Theta = \bigcup_{\theta \in \Theta}
\mathcal{A}_\theta(\mathcal{Z})$** (`main.tex:1726–1728`). -/
theorem isBounded_iUnion_algoLifted {E_Θ : Type*} [PseudoMetricSpace E_Θ] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) {d K : ℕ} {L L_θ η : ℝ≥0} (hη : 0 < η) {R₀ M_f M_g : ℝ}
    {Z : Set (CompositeInstance d)}
    (hZ : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w)
    {rules : (k : ℕ) → StepRule E_Θ k} (hreg : ∀ k < K, (rules k).IsRegularOn L_θ Θ) :
    IsBounded (⋃ θ ∈ Θ, algoLifted rules K θ '' Z) := by
  obtain ⟨B, _, hB⟩ := exists_bound_algoLifted hΘ hη hZ hreg
  refine Metric.isBounded_iff_subset_closedBall (0 : LiftedSpace K) |>.mpr ⟨B, ?_⟩
  rintro ξ hξ
  simp only [Set.mem_iUnion, Set.mem_image] at hξ
  obtain ⟨θ, hθ, w, hw, rfl⟩ := hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hB θ hθ w hw).2.2

/-- **Lemma 4 (Lipschitz stability of the mixed gradient–proximal algorithm map in
`LiftedSpace K`)**: under compact `Θ` (`Assumption 2`), Lipschitz regular step rules, and
uniformly bounded composite instances `Z`, there exists `L_bar > 0` such that
`‖algoLifted rules K θ₁ w - algoLifted rules K θ₂ w‖ ≤ L_bar * ‖θ₁ - θ₂‖`. -/
theorem algo_map_lipschitz {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    {Θ : Set E_Θ} (hΘ : IsCompact Θ) {d K : ℕ} {L L_θ η : ℝ≥0} (hη : 0 < η) {R₀ M_f M_g : ℝ}
    {Z : Set (CompositeInstance d)}
    (hZ : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w)
    {rules : (k : ℕ) → StepRule E_Θ k} (hreg : ∀ k < K, (rules k).IsRegularOn L_θ Θ) :
    ∃ L_bar > 0, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ w ∈ Z,
      ‖algoLifted rules K θ₁ w - algoLifted rules K θ₂ w‖ ≤ L_bar * ‖θ₁ - θ₂‖ := by
  obtain ⟨L_bar, hLbar, hLip⟩ := exists_lip_lifted_of_composite hΘ hη (K := K)
    (M_0 := (L : ℝ) * max R₀ 0 + max M_f 0) (id : CompositeInstance d → CompositeInstance d) hZ hreg
    (fun w ↦ w.grad_f w.x0)
    (fun w hw ↦ grad_norm_le_of_iter_bound (hZ w hw) ((hZ w hw).2.1.trans (le_max_left R₀ 0)))
    (fun w ↦ w.f w.x0 - w.f w.xStar)
  refine ⟨L_bar, hLbar, fun θ₁ hθ₁ θ₂ hθ₂ w hw ↦ ?_⟩
  have heq : ∀ θ, algoLifted rules K θ w =
      WithLp.toLp 2 (gramMatrix (stackCols (w.x0 - w.xStar)
          (Fin.cases (w.grad_f w.x0) fun j : Fin K ↦ subgradSeq rules K θ w j.succ)),
        WithLp.toLp 2 (Fin.cases (w.f w.x0 - w.f w.xStar) fun j : Fin K ↦
          (compValVec rules K θ w).ofLp j.succ)) := fun θ ↦ by
    apply liftedSpace_ext
    · rw [algoLifted_fst]; congr 2
    · rw [algoLifted_snd]; ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
  rw [heq θ₁, heq θ₂]
  exact hLip θ₁ hθ₁ θ₂ hθ₂ w hw

end CompositeSchedule

end Papers.arxiv_2605_06585

end
