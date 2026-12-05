module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou, "Polyak-Type Extragradient
   Methods for Monotone Root-Finding Problems", arXiv:2609.26581,
   https://arxiv.org/abs/2609.26581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.MonotoneEquation.GeneralizedLipschitz
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import Papers.arxiv_2609_26581.StochasticBasic

/-!
# Deterministic Polyak-Type Extragradient Method (`PolyakEG`)

Formalization of the deterministic `PolyakEG` algorithm, geometric half-space projection, critical
condition sufficiency, and unified convergence rates for monotone root-finding $F(x) = 0$ on real
inner product and Hilbert spaces.

## Main declarations

- Extrapolation & derivation: `extrapPoint`, `extrapPoint_def`,
  `extrapPoint_apply`, `sub_extrapPoint_eq`, `egDistanceUpperBound`,
  `egDistanceUpperBound_def`, `egDistanceUpperBound_apply`,
  `norm_egStep_sub_sq_le_egDistanceUpperBound`, `isMinOn_egDistanceUpperBound`,
  `eq_of_isMinOn_egDistanceUpperBound`, `isMinOn_egDistanceUpperBound_of_nonneg`.
- Algorithm 1 & half-space geometry: `polyakEGStepSize`, `polyakEGStepSize_def`,
  `polyakEGStepSize_of_eq_zero`, `polyakEGStepSize_of_ne_zero`,
  `polyakEGStepSize_eq_polyakSEGStepSize`, `polyakEGStepSize_mul_norm_sq`,
  `polyakEGStep`, `polyakEGStep_def`, `polyakEGStep_apply`,
  `polyakEGStep_eq_polyakSEGStep`, `polyakEGIter`, `polyakEGIter_zero`,
  `polyakEGIter_succ`, `polyakEGIter_eq_polyakSEGIter`,
  `polyakHalfspace`, `polyakHalfspace_def`, `mem_polyakHalfspace_iff`,
  `polyakHalfspace_eq_sepHalfspace`, `polyakHalfspace_nonempty`,
  `isClosed_polyakHalfspace`, `convex_polyakHalfspace`,
  `zeroSet_subset_polyakHalfspace`, `polyakEGStep_eq_projSepHalfspace`,
  `polyakEGStep_eq_hilbertProjection`.
- Critical condition & sufficiency: `inner_extrapPoint_ge_half`,
  `polyakEGStepSize_ge`, `inner_sub_extrapPoint_pos`,
  `satisfiesCriticalCond_of_lipschitzWith`, `satisfiesCriticalCond_of_holderWith`,
  `satisfiesCriticalCond_of_isL0L1Lipschitz`, `div_one_add_mul_exp_le`.
- Unified convergence & explicit rates: `polyakEGStep_norm_sub_sq_le_monotone`,
  `polyakEGIter_norm_sub_sq_le_monotone`, `sum_polyakEGIter_residual_le_sub`,
  `sum_polyakEGIter_residual_le`, `polyakEG_min_extrap_residual_sq_le`,
  `polyakEG_exists_extrap_residual_sq_le`, `polyakEG_min_iter_residual_sq_le`,
  `polyakEG_exists_iter_residual_sq_le`, `polyakEG_strongMonotone_step_le`,
  `polyakEG_strongMonotone_linear_rate`, `polyakEG_lipschitz_extrap_rate`,
  `polyakEG_lipschitz_iter_rate`, `polyakEG_lipschitz_strongMonotone_rate`,
  `polyakEG_lipschitz_strongMonotone_one_third`, `polyakEGHolderState`,
  `polyakEGHolderGamma`, `polyakEGHolderGamma_pos`,
  `polyakEGHolderGamma_of_ne_zero`, `polyakEG_holder_iter_rate`,
  `polyakEGL0L1Iter`, `polyakEGL0L1Gamma`, `polyakEGL0L1Gamma_eq`,
  `polyakEG_l0l1_monotone_rate`, `polyakEG_l0l1_norm_sub_le`,
  `polyakEG_l0l1_norm_eval_le`, `polyakEG_l0l1_strongMonotone_prod_rate`,
  `polyakEG_l0l1_strongMonotone_rate`.

## Source correspondence

Anchored to `arxiv_final.tex` (`arXiv:2609.26581`):
- Section 2: `extrapPoint` through `polyakEGStep_eq_hilbertProjection`.
- Section 3.1:
  `SatisfiesCriticalCond` (`StochasticBasic.lean`), `inner_extrapPoint_ge_half`,
  `polyakEGStepSize_ge`, `inner_sub_extrapPoint_pos`.
- Section 3.1.2:
  `satisfiesCriticalCond_of_*`, `div_one_add_mul_exp_le`.
- Section 3.2.1: `polyakEGIter_norm_sub_sq_le_monotone` through
  `polyakEG_strongMonotone_linear_rate`.
- Section 3.2.2: `polyakEG_lipschitz_*`, `polyakEG_holder_iter_rate`,
  `polyakEG_l0l1_*`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_26581

/-! ### 1. Polyak-Type Derivation, Algorithm 1 (`PolyakEG`), and Half-Space Geometry -/

section ExtrapPoint

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Extragradient extrapolation point $\hat{x} = x - \gamma F(x)$. -/
def extrapPoint (F : E → E) (γ : ℝ) (x : E) : E := x - γ • F x

theorem extrapPoint_def (F : E → E) (γ : ℝ) (x : E) : extrapPoint F γ x = x - γ • F x := rfl

@[simp, grind =]
theorem extrapPoint_apply (F : E → E) (γ : ℝ) (x : E) : extrapPoint F γ x = x - γ • F x := rfl

/-- Displacement identity $x - \hat{x} = \gamma F(x)$ for `extrapPoint`. -/
theorem sub_extrapPoint_eq (F : E → E) (γ : ℝ) (x : E) :
    x - extrapPoint F γ x = γ • F x := sub_sub_cancel x (γ • F x)

end ExtrapPoint

section DerivationAndAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step squared-distance upper bound minimized to derive the `PolyakEG` update step-size. -/
noncomputable def egDistanceUpperBound (F : E → E) (x xStar xHat : E) (α : ℝ) : ℝ :=
  ‖x - xStar‖ ^ 2 - 2 * α * ⟪F xHat, x - xHat⟫_ℝ + α ^ 2 * ‖F xHat‖ ^ 2

theorem egDistanceUpperBound_def (F : E → E) (x xStar xHat : E) (α : ℝ) :
    egDistanceUpperBound F x xStar xHat α =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪F xHat, x - xHat⟫_ℝ + α ^ 2 * ‖F xHat‖ ^ 2 := rfl

@[simp, grind =]
theorem egDistanceUpperBound_apply (F : E → E) (x xStar xHat : E) (α : ℝ) :
    egDistanceUpperBound F x xStar xHat α =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪F xHat, x - xHat⟫_ℝ + α ^ 2 * ‖F xHat‖ ^ 2 := rfl

private lemma norm_egStep_sub_sq_expand (F : E → E) (x xStar xHat : E) (α : ℝ) :
    ‖(x - α • F xHat) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪F xHat, x - xHat⟫_ℝ -
        2 * α * ⟪F xHat, xHat - xStar⟫_ℝ + α ^ 2 * ‖F xHat‖ ^ 2 := by
  rw [show (x - α • F xHat) - xStar = (x - xStar) - α • F xHat by abel,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F xHat) (x - xStar),
    show x - xStar = (x - xHat) + (xHat - xStar) by abel, inner_add_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Monotone derivation inequality: `‖(x - α • F xHat) - xStar‖ ^ 2 ≤ egDistanceUpperBound ...`
for monotone `F`, `F xStar = 0`, and `0 ≤ α`. -/
theorem norm_egStep_sub_sq_le_egDistanceUpperBound {F : E → E} {x xStar xHat : E} {α : ℝ}
    (hF : IsMonotoneOperator F) (hxStar : F xStar = 0) (hα : 0 ≤ α) :
    ‖(x - α • F xHat) - xStar‖ ^ 2 ≤ egDistanceUpperBound F x xStar xHat α := by
  have hmono : 0 ≤ ⟪F xHat, xHat - xStar⟫_ℝ := by simpa [hxStar] using hF xHat xStar
  rw [norm_egStep_sub_sq_expand, egDistanceUpperBound_apply]
  nlinarith

private lemma egDistanceUpperBound_sub_quad {F : E → E} (x xStar xHat : E) (α : ℝ)
    (hF : F xHat ≠ 0) :
    egDistanceUpperBound F x xStar xHat α -
        egDistanceUpperBound F x xStar xHat (⟪F xHat, x - xHat⟫_ℝ / ‖F xHat‖ ^ 2) =
      ‖F xHat‖ ^ 2 * (α - ⟪F xHat, x - xHat⟫_ℝ / ‖F xHat‖ ^ 2) ^ 2 := by
  have hnorm : ‖F xHat‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hF)
  simp only [egDistanceUpperBound_apply]; field_simp [hnorm]; ring

/-- Nonnegative minimizer `max ⟪F xHat, x - xHat⟫_ℝ 0 / ‖F xHat‖ ^ 2` of
`egDistanceUpperBound F x xStar xHat` on `Set.Ici 0` when `F xHat ≠ 0`. -/
theorem isMinOn_egDistanceUpperBound {F : E → E} (x xStar xHat : E) (hF : F xHat ≠ 0) :
    IsMinOn (egDistanceUpperBound F x xStar xHat) (Set.Ici 0)
      (max ⟪F xHat, x - xHat⟫_ℝ 0 / ‖F xHat‖ ^ 2) := by
  intro α hα
  change egDistanceUpperBound F x xStar xHat (max ⟪F xHat, x - xHat⟫_ℝ 0 / ‖F xHat‖ ^ 2) ≤
    egDistanceUpperBound F x xStar xHat α
  have hnorm : 0 < ‖F xHat‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hF)
  rcases le_total 0 ⟪F xHat, x - xHat⟫_ℝ with hb | hb
  · rw [max_eq_left hb]
    have hdiff := egDistanceUpperBound_sub_quad x xStar xHat α hF
    linarith [mul_nonneg hnorm.le (sq_nonneg (α - ⟪F xHat, x - xHat⟫_ℝ / ‖F xHat‖ ^ 2))]
  · rw [max_eq_right hb, zero_div]
    simp only [egDistanceUpperBound_apply, Set.mem_Ici] at hα ⊢
    nlinarith [sq_nonneg α]

/-- Strict uniqueness of the minimizer of `egDistanceUpperBound F x xStar xHat` on `Set.Ici 0`
when `F xHat ≠ 0`. -/
theorem eq_of_isMinOn_egDistanceUpperBound {F : E → E} {x xStar xHat : E} {α : ℝ}
    (hF : F xHat ≠ 0) (hα : α ∈ Set.Ici 0)
    (hmin : IsMinOn (egDistanceUpperBound F x xStar xHat) (Set.Ici 0) α) :
    α = max ⟪F xHat, x - xHat⟫_ℝ 0 / ‖F xHat‖ ^ 2 := by
  have hnorm : 0 < ‖F xHat‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hF)
  have hle : egDistanceUpperBound F x xStar xHat α ≤
      egDistanceUpperBound F x xStar xHat (max ⟪F xHat, x - xHat⟫_ℝ 0 / ‖F xHat‖ ^ 2) :=
    hmin (div_nonneg (le_max_right _ 0) hnorm.le)
  rcases le_total 0 ⟪F xHat, x - xHat⟫_ℝ with hb | hb
  · rw [max_eq_left hb] at hle ⊢
    have hdiff := egDistanceUpperBound_sub_quad x xStar xHat α hF
    have hsq0 : (α - ⟪F xHat, x - xHat⟫_ℝ / ‖F xHat‖ ^ 2) ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  · rw [max_eq_right hb, zero_div] at hle ⊢
    simp only [egDistanceUpperBound_apply, Set.mem_Ici] at hα hle
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · rfl
    · nlinarith [mul_pos hnorm hα_pos]

/-- Unclipped minimizer `⟪F xHat, x - xHat⟫_ℝ / ‖F xHat‖ ^ 2` of `egDistanceUpperBound` on
`Set.Ici 0` when `F xHat ≠ 0` and `0 ≤ ⟪F xHat, x - xHat⟫_ℝ`. -/
theorem isMinOn_egDistanceUpperBound_of_nonneg {F : E → E} {x xStar xHat : E}
    (hF : F xHat ≠ 0) (hinner : 0 ≤ ⟪F xHat, x - xHat⟫_ℝ) :
    IsMinOn (egDistanceUpperBound F x xStar xHat) (Set.Ici 0)
      (⟪F xHat, x - xHat⟫_ℝ / ‖F xHat‖ ^ 2) := by
  simpa only [max_eq_left hinner] using isMinOn_egDistanceUpperBound x xStar xHat hF

/-- Deterministic `PolyakEG` update step-size with division-by-zero safeguard at `F xHat = 0`. -/
noncomputable def polyakEGStepSize (F : E → E) (γ : ℝ) (x : E) : ℝ :=
  have := Classical.propDecidable (F (extrapPoint F γ x) = 0)
  if F (extrapPoint F γ x) = 0 then γ
  else ⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ / ‖F (extrapPoint F γ x)‖ ^ 2

theorem polyakEGStepSize_def (F : E → E) (γ : ℝ) (x : E) :
    polyakEGStepSize F γ x =
      have := Classical.propDecidable (F (extrapPoint F γ x) = 0)
      if F (extrapPoint F γ x) = 0 then γ
      else ⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ / ‖F (extrapPoint F γ x)‖ ^ 2 := rfl

/-- Zero-residual branch of `polyakEGStepSize`. -/
theorem polyakEGStepSize_of_eq_zero {F : E → E} {γ : ℝ} {x : E}
    (h : F (extrapPoint F γ x) = 0) : polyakEGStepSize F γ x = γ := by
  dsimp only [polyakEGStepSize]; split_ifs; rfl

/-- Nonzero-residual branch of `polyakEGStepSize`. -/
theorem polyakEGStepSize_of_ne_zero {F : E → E} {γ : ℝ} {x : E}
    (h : F (extrapPoint F γ x) ≠ 0) :
    polyakEGStepSize F γ x =
      ⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ / ‖F (extrapPoint F γ x)‖ ^ 2 := by
  dsimp only [polyakEGStepSize]; split_ifs with h0
  · exact absurd h0 h
  · rfl

/-- Bridge identifying `polyakEGStepSize` with `polyakSEGStepSize`. -/
theorem polyakEGStepSize_eq_polyakSEGStepSize (F : E → E) (γ : ℝ) (x : E) :
    polyakEGStepSize F γ x = polyakSEGStepSize F γ x := by
  by_cases h : F (extrapPoint F γ x) = 0
  · have h' : F (x - γ • F x) = 0 := by simpa only [extrapPoint_apply] using h
    rw [polyakEGStepSize_of_eq_zero h, polyakSEGStepSize_of_eq_zero h']
  · have h' : F (x - γ • F x) ≠ 0 := by simpa only [extrapPoint_apply] using h
    rw [polyakEGStepSize_of_ne_zero h, polyakSEGStepSize_of_ne_zero h',
      sub_extrapPoint_eq, real_inner_smul_right, extrapPoint_apply]

/-- Unconditional quadratic step-size identity
`polyakEGStepSize F γ x * ‖F (extrapPoint F γ x)‖ ^ 2 = ⟪F (extrapPoint F γ x), x - xHat⟫_ℝ`. -/
theorem polyakEGStepSize_mul_norm_sq (F : E → E) (γ : ℝ) (x : E) :
    polyakEGStepSize F γ x * ‖F (extrapPoint F γ x)‖ ^ 2 =
      ⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ := by
  rw [polyakEGStepSize_eq_polyakSEGStepSize]; exact polyakSEGStepSize_mul_norm_sq F γ x

/-- Single `PolyakEG` update step `x - polyakEGStepSize F γ x • F (extrapPoint F γ x)`. -/
noncomputable def polyakEGStep (F : E → E) (γ : ℝ) (x : E) : E :=
  x - polyakEGStepSize F γ x • F (extrapPoint F γ x)

theorem polyakEGStep_def (F : E → E) (γ : ℝ) (x : E) :
    polyakEGStep F γ x = x - polyakEGStepSize F γ x • F (extrapPoint F γ x) := rfl

@[simp, grind =]
theorem polyakEGStep_apply (F : E → E) (γ : ℝ) (x : E) :
    polyakEGStep F γ x = x - polyakEGStepSize F γ x • F (extrapPoint F γ x) := rfl

/-- Bridge identifying `polyakEGStep` with `polyakSEGStep`. -/
theorem polyakEGStep_eq_polyakSEGStep (F : E → E) (γ : ℝ) (x : E) :
    polyakEGStep F γ x = polyakSEGStep F γ x := by
  rw [polyakEGStep_apply, polyakSEGStep_apply, polyakEGStepSize_eq_polyakSEGStepSize,
    extrapPoint_apply]

/-- Deterministic `PolyakEG` iterate sequence starting from `x₀` with schedule `γ : ℕ → ℝ`. -/
noncomputable def polyakEGIter (F : E → E) (γ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => polyakEGStep F (γ k) (polyakEGIter F γ x₀ k)

@[simp, grind =]
theorem polyakEGIter_zero (F : E → E) (γ : ℕ → ℝ) (x₀ : E) : polyakEGIter F γ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem polyakEGIter_succ (F : E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    polyakEGIter F γ x₀ (k + 1) = polyakEGStep F (γ k) (polyakEGIter F γ x₀ k) := rfl

/-- Bridge identifying `polyakEGIter` with constant-operator `polyakSEGIter`. -/
theorem polyakEGIter_eq_polyakSEGIter (F : E → E) (γ : ℕ → ℝ) (x₀ : E) :
    polyakEGIter F γ x₀ = polyakSEGIter (fun _ ↦ F) γ x₀ := by
  ext k; induction k with
  | zero => rfl
  | succ k ih => rw [polyakEGIter_succ, polyakSEGIter_succ, ih, polyakEGStep_eq_polyakSEGStep]

end DerivationAndAlgorithm

section GeometricHalfspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Separating half-space $\mathcal{D}(\hat{x}) = \{x \in E \mid \langle F(\hat{x}),
\hat{x} - x \rangle \ge 0\}$. -/
def polyakHalfspace (F : E → E) (xHat : E) : Set E := {x : E | 0 ≤ ⟪F xHat, xHat - x⟫_ℝ}

theorem polyakHalfspace_def (F : E → E) (xHat : E) :
    polyakHalfspace F xHat = {x : E | 0 ≤ ⟪F xHat, xHat - x⟫_ℝ} := rfl

@[simp, grind =]
theorem mem_polyakHalfspace_iff {F : E → E} {xHat x : E} :
    x ∈ polyakHalfspace F xHat ↔ 0 ≤ ⟪F xHat, xHat - x⟫_ℝ := Iff.rfl

/-- Identification of `polyakHalfspace F xHat` with
`MonotoneEquation.sepHalfspace xHat (F xHat)`. -/
theorem polyakHalfspace_eq_sepHalfspace (F : E → E) (xHat : E) :
    polyakHalfspace F xHat = MonotoneEquation.sepHalfspace xHat (F xHat) := by
  ext x
  rw [mem_polyakHalfspace_iff, MonotoneEquation.mem_sepHalfspace_iff,
    show xHat - x = -(x - xHat) by abel, inner_neg_right, real_inner_comm]
  exact neg_nonneg

/-- Every `polyakHalfspace F xHat` is nonempty. -/
theorem polyakHalfspace_nonempty (F : E → E) (xHat : E) : (polyakHalfspace F xHat).Nonempty := by
  rw [polyakHalfspace_eq_sepHalfspace]; exact MonotoneEquation.sepHalfspace_nonempty xHat (F xHat)

/-- Every `polyakHalfspace F xHat` is closed. -/
theorem isClosed_polyakHalfspace (F : E → E) (xHat : E) : IsClosed (polyakHalfspace F xHat) := by
  rw [polyakHalfspace_eq_sepHalfspace]; exact MonotoneEquation.isClosed_sepHalfspace xHat (F xHat)

/-- Every `polyakHalfspace F xHat` is convex over `ℝ`. -/
theorem convex_polyakHalfspace (F : E → E) (xHat : E) : Convex ℝ (polyakHalfspace F xHat) := by
  rw [polyakHalfspace_eq_sepHalfspace]; exact MonotoneEquation.convex_sepHalfspace xHat (F xHat)

/-- For monotone `F`, every root belongs to `polyakHalfspace F xHat`. -/
theorem zeroSet_subset_polyakHalfspace {F : E → E} (hF : IsMonotoneOperator F) (xHat : E) :
    MonotoneEquation.zeroSet F ⊆ polyakHalfspace F xHat := by
  rw [polyakHalfspace_eq_sepHalfspace]; exact MonotoneEquation.zeroSet_subset_sepHalfspace hF xHat

/-- Whenever `F (extrapPoint F γ x) ≠ 0`, `polyakEGStep F γ x` equals
`MonotoneEquation.projSepHalfspace (extrapPoint F γ x) (F (extrapPoint F γ x)) x`. -/
theorem polyakEGStep_eq_projSepHalfspace {F : E → E} {γ : ℝ} {x : E}
    (hF : F (extrapPoint F γ x) ≠ 0) :
    polyakEGStep F γ x =
      MonotoneEquation.projSepHalfspace (extrapPoint F γ x) (F (extrapPoint F γ x)) x := by
  rw [polyakEGStep_apply, polyakEGStepSize_of_ne_zero hF, MonotoneEquation.projSepHalfspace_apply,
    real_inner_comm (x - extrapPoint F γ x)]

/-- In a complete inner product space, whenever `0 < ⟪F xHat, x - xHat⟫_ℝ`, `polyakEGStep F γ x`
is the Hilbert metric projection onto `polyakHalfspace F xHat`. -/
theorem polyakEGStep_eq_hilbertProjection [CompleteSpace E] {F : E → E} {γ : ℝ} {x : E}
    (h : 0 < ⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ) :
    polyakEGStep F γ x =
      GameTheory.hilbertProjection (polyakHalfspace F (extrapPoint F γ x))
        (polyakHalfspace_nonempty F (extrapPoint F γ x))
        (isClosed_polyakHalfspace F (extrapPoint F γ x)).isComplete
        (convex_polyakHalfspace F (extrapPoint F γ x)) x := by
  have hpos : 0 < ⟪x - extrapPoint F γ x, F (extrapPoint F γ x)⟫_ℝ := by rwa [real_inner_comm]
  rw [polyakEGStep_eq_projSepHalfspace (MonotoneEquation.ne_zero_of_inner_sub_pos hpos)]
  refine (GameTheory.eq_hilbertProjection_iff
    (polyakHalfspace_nonempty F (extrapPoint F γ x))
    (isClosed_polyakHalfspace F (extrapPoint F γ x)).isComplete
    (convex_polyakHalfspace F (extrapPoint F γ x))).mpr ⟨?_, fun y hy ↦ ?_⟩
  · rw [polyakHalfspace_eq_sepHalfspace]
    exact MonotoneEquation.projSepHalfspace_mem_sepHalfspace hpos
  · rw [polyakHalfspace_eq_sepHalfspace] at hy
    exact MonotoneEquation.inner_sub_projSepHalfspace_le_zero hpos y hy

end GeometricHalfspace

/-! ### 2. Critical Condition and Sufficient Step-Size Rules -/

section CriticalConditionAndSufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product lower bound under `SatisfiesCriticalCond F A γ x` with `0 ≤ A`. -/
theorem inner_extrapPoint_ge_half {F : E → E} {A γ : ℝ} {x : E}
    (hA : 0 ≤ A) (hcrit : SatisfiesCriticalCond F A γ x) :
    (‖F (extrapPoint F γ x)‖ ^ 2 + (1 - A ^ 2) * ‖F x‖ ^ 2) / 2 ≤
      ⟪F (extrapPoint F γ x), F x⟫_ℝ := by
  have h := inner_extrap_ge_half_of_criticalCond hA hcrit
  rw [← extrapPoint_apply] at h; linarith

/-- Step-size lower bound `γ / (1 + A) ≤ polyakEGStepSize F γ x` for `A ∈ (0, 1]` and `0 < γ`. -/
theorem polyakEGStepSize_ge {F : E → E} {A γ : ℝ} {x : E}
    (hA0 : 0 < A) (hA1 : A ≤ 1) (hγ : 0 < γ) (hcrit : SatisfiesCriticalCond F A γ x) :
    γ / (1 + A) ≤ polyakEGStepSize F γ x := by
  rw [polyakEGStepSize_eq_polyakSEGStepSize]
  exact polyakSEGStepSize_ge_of_criticalCond hA0.le hA1 hγ.le hcrit

/-- Strict positivity of `⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ` under
`SatisfiesCriticalCond F A γ x` with `0 < γ`, `A ∈ (0, 1]`, and `F (extrapPoint F γ x) ≠ 0`. -/
theorem inner_sub_extrapPoint_pos {F : E → E} {A γ : ℝ} {x : E}
    (hA0 : 0 < A) (hA1 : A ≤ 1) (hγ : 0 < γ) (hcrit : SatisfiesCriticalCond F A γ x)
    (hF : F (extrapPoint F γ x) ≠ 0) :
    0 < ⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ := by
  have hmax := inner_extrap_ge_max_of_criticalCond hA0.le hA1 hcrit
  rw [← extrapPoint_apply] at hmax
  have hinner_pos : 0 < ⟪F (extrapPoint F γ x), F x⟫_ℝ :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hF)) (by linarith))
      ((le_max_right _ _).trans hmax)
  rw [sub_extrapPoint_eq, real_inner_smul_right]; exact mul_pos hγ hinner_pos

/-- Sufficiency of `0 < γ ≤ A / L` for `SatisfiesCriticalCond F A γ x` under `LipschitzWith L F`. -/
theorem satisfiesCriticalCond_of_lipschitzWith {F : E → E} {L : ℝ≥0} {A γ : ℝ} {x : E}
    (hF : LipschitzWith L F) (hL : 0 < (L : ℝ)) (hγ0 : 0 < γ) (hγL : γ ≤ A / (L : ℝ)) :
    SatisfiesCriticalCond F A γ x := by
  rw [satisfiesCriticalCond_iff]
  have hdist : ‖F (x - γ • F x) - F x‖ ≤ (L : ℝ) * ‖(x - γ • F x) - x‖ := by
    simpa only [dist_eq_norm] using hF.dist_le_mul (x - γ • F x) x
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ0.le] at hdist
  have hLA : (L : ℝ) * γ ≤ A := by rw [mul_comm]; exact (le_div_iff₀ hL).mp hγL
  exact hdist.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLA (norm_nonneg _))

private lemma holder_rpow_mul_eq {A L ν r : ℝ} (hA : 0 < A) (hL : 0 < L) (hν : 0 < ν) (hr : 0 < r) :
    (A / L) ^ (1 / ν) * r ^ ((1 - ν) / ν) * r = (A * r / L) ^ (1 / ν) := by
  have hexp : (1 - ν) / ν + 1 = 1 / ν := by field_simp [hν.ne']; ring
  calc (A / L) ^ (1 / ν) * r ^ ((1 - ν) / ν) * r
      = (A / L) ^ (1 / ν) * (r ^ ((1 - ν) / ν) * r ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = (A / L) ^ (1 / ν) * r ^ (1 / ν) := by rw [← Real.rpow_add hr, hexp]
    _ = (A * r / L) ^ (1 / ν) := by
        rw [← Real.mul_rpow (div_pos hA hL).le hr.le, div_mul_eq_mul_div]

/-- Sufficiency of `0 < γ ≤ (A / L) ^ (1 / ν) * ‖F x‖ ^ ((1 - ν) / ν)` for `HolderWith L ν F`
when `F x ≠ 0`. -/
theorem satisfiesCriticalCond_of_holderWith {F : E → E} {L ν : ℝ≥0} {A γ : ℝ} {x : E}
    (hF : HolderWith L ν F) (hL : 0 < (L : ℝ)) (hν0 : 0 < (ν : ℝ)) (hA0 : 0 < A)
    (hx : F x ≠ 0) (hγ0 : 0 < γ)
    (hγL : γ ≤ (A / (L : ℝ)) ^ (1 / (ν : ℝ)) * ‖F x‖ ^ ((1 - (ν : ℝ)) / (ν : ℝ))) :
    SatisfiesCriticalCond F A γ x := by
  rw [satisfiesCriticalCond_iff]
  have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hx
  have hdist := MonotoneEquation.holderWith_norm_sub_le hF (x - γ • F x) x
  rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ0.le] at hdist
  have hmul : γ * ‖F x‖ ≤ (A * ‖F x‖ / (L : ℝ)) ^ (1 / (ν : ℝ)) :=
    (mul_le_mul_of_nonneg_right hγL hFx_pos.le).trans_eq (holder_rpow_mul_eq hA0 hL hν0 hFx_pos)
  have hrpow : (γ * ‖F x‖) ^ (ν : ℝ) ≤ A * ‖F x‖ / (L : ℝ) :=
    (Real.rpow_le_rpow (mul_nonneg hγ0.le hFx_pos.le) hmul hν0.le).trans_eq <| by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν0.ne', Real.rpow_one]
  exact hdist.trans ((mul_le_mul_of_nonneg_left hrpow hL.le).trans_eq (mul_div_cancel₀ _ hL.ne'))

/-- Sufficiency of `0 < γ ≤ νA / (L₀ + L₁ * ‖F x‖)` when `νA * exp νA ≤ A` for `(L₀, L₁)`-Lipschitz
operators. -/
theorem satisfiesCriticalCond_of_isL0L1Lipschitz {F : E → E} {L₀ L₁ A νA γ : ℝ} {x : E}
    (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hden : 0 < L₀ + L₁ * ‖F x‖) (hνA_le : νA * Real.exp νA ≤ A) (hγ0 : 0 < γ)
    (hγ_le : γ ≤ νA / (L₀ + L₁ * ‖F x‖)) :
    SatisfiesCriticalCond F A γ x := by
  rw [satisfiesCriticalCond_iff, norm_sub_rev]
  have hmul : γ * (L₀ + L₁ * ‖F x‖) ≤ νA := (le_div_iff₀ hden).mp hγ_le
  have hνA_nonneg : 0 ≤ νA := (mul_nonneg hγ0.le hden.le).trans hmul
  have hexp : Real.exp (L₁ * (γ * ‖F x‖)) ≤ Real.exp νA :=
    Real.exp_le_exp.mpr ((show L₁ * (γ * ‖F x‖) ≤ γ * (L₀ + L₁ * ‖F x‖) by nlinarith).trans hmul)
  have hlip := hF.norm_sub_le_mul_exp hL₀ hL₁ x (x - γ • F x)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hγ0.le] at hlip
  calc ‖F x - F (x - γ • F x)‖
      ≤ (γ * (L₀ + L₁ * ‖F x‖)) * Real.exp (L₁ * (γ * ‖F x‖)) * ‖F x‖ := hlip.trans_eq (by ring)
    _ ≤ (νA * Real.exp νA) * ‖F x‖ := by gcongr
    _ ≤ A * ‖F x‖ := mul_le_mul_of_nonneg_right hνA_le (norm_nonneg _)

/-- Explicit parameter witness `(A / (1 + A)) * Real.exp (A / (1 + A)) ≤ A` for `0 < A`. -/
theorem div_one_add_mul_exp_le {A : ℝ} (hA : 0 < A) :
    (A / (1 + A)) * Real.exp (A / (1 + A)) ≤ A := by
  have h1A : 0 < 1 + A := by linarith
  have hneg : (1 + A)⁻¹ ≤ (Real.exp (A / (1 + A)))⁻¹ := by
    rw [← Real.exp_neg, show (1 + A)⁻¹ = -(A / (1 + A)) + 1 by field_simp [h1A.ne']; ring]
    exact Real.add_one_le_exp (-(A / (1 + A)))
  have hexp : Real.exp (A / (1 + A)) ≤ 1 + A := (inv_le_inv₀ h1A (Real.exp_pos _)).mp hneg
  exact (mul_le_mul_of_nonneg_left hexp (div_pos hA h1A).le).trans_eq (div_mul_cancel₀ A h1A.ne')

end CriticalConditionAndSufficiency

/-! ### 3. Unified Deterministic Convergence -/

section UnifiedConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inf'_range_add_one_le_of_sum_le {K : ℕ} {f : ℕ → ℝ} {c B : ℝ}
    (hc : 0 < c) (hsum : ∑ k ∈ Finset.range (K + 1), c * f k ≤ B) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one f ≤ B / (c * ((K : ℝ) + 1)) := by
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set m := (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one f
  have hmul : c * ((K : ℝ) + 1) * m ≤ B := by
    calc c * ((K : ℝ) + 1) * m = ∑ _k ∈ Finset.range (K + 1), c * m := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ k ∈ Finset.range (K + 1), c * f k :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le f hk) hc.le
      _ ≤ B := hsum
  exact (le_div_iff₀ (mul_pos hc hK)).mpr (by linarith)

private lemma inf'_range_add_one_congr {K : ℕ} {f g : ℕ → ℝ}
    (h : ∀ k ∈ Finset.range (K + 1), f k = g k) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one f =
      (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one g :=
  le_antisymm
    (Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦ (h k hk) ▸ Finset.inf'_le f hk)
    (Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦ (h k hk).symm ▸ Finset.inf'_le g hk)

/-- One-step Fejér descent inequality for `polyakEGStep` on a monotone operator. -/
theorem polyakEGStep_norm_sub_sq_le_monotone {F : E → E} {x xStar : E} {A γ : ℝ}
    (hmono : IsMonotoneOperator F) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A ≤ 1)
    (hγ : 0 < γ) (hcrit : SatisfiesCriticalCond F A γ x) :
    ‖polyakEGStep F γ x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
        γ ^ 2 / (2 * (1 + A)) * (‖F (extrapPoint F γ x)‖ ^ 2 + (1 - A ^ 2) * ‖F x‖ ^ 2) := by
  have h1A : 0 < 1 + A := by linarith
  have hα_ge := polyakEGStepSize_ge hA0 hA1 hγ hcrit
  have hα_nonneg : 0 ≤ polyakEGStepSize F γ x := le_trans (div_pos hγ h1A).le hα_ge
  have hub := norm_egStep_sub_sq_le_egDistanceUpperBound
    (x := x) (xHat := extrapPoint F γ x) hmono hxStar hα_nonneg
  rw [egDistanceUpperBound_apply, ← polyakEGStep_apply] at hub
  have hsq_id : polyakEGStepSize F γ x ^ 2 * ‖F (extrapPoint F γ x)‖ ^ 2 =
      polyakEGStepSize F γ x * ⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ := by
    rw [sq, mul_assoc, polyakEGStepSize_mul_norm_sq]
  have hnonneg : 0 ≤ (‖F (extrapPoint F γ x)‖ ^ 2 + (1 - A ^ 2) * ‖F x‖ ^ 2) / 2 := by
    have h1mA2 : 0 ≤ 1 - A ^ 2 := by nlinarith
    positivity
  have hαγ : γ ^ 2 / (1 + A) ≤ polyakEGStepSize F γ x * γ := by
    simpa [div_mul_eq_mul_div, sq] using mul_le_mul_of_nonneg_right hα_ge hγ.le
  have hdesc : γ ^ 2 / (2 * (1 + A)) * (‖F (extrapPoint F γ x)‖ ^ 2 + (1 - A ^ 2) * ‖F x‖ ^ 2) ≤
      polyakEGStepSize F γ x * ⟪F (extrapPoint F γ x), x - extrapPoint F γ x⟫_ℝ := by
    rw [sub_extrapPoint_eq, real_inner_smul_right, ← mul_assoc]
    calc γ ^ 2 / (2 * (1 + A)) * (‖F (extrapPoint F γ x)‖ ^ 2 + (1 - A ^ 2) * ‖F x‖ ^ 2)
        = (γ ^ 2 / (1 + A)) * ((‖F (extrapPoint F γ x)‖ ^ 2 + (1 - A ^ 2) * ‖F x‖ ^ 2) / 2) := by
            field_simp [h1A.ne']
      _ ≤ (polyakEGStepSize F γ x * γ) *
            ((‖F (extrapPoint F γ x)‖ ^ 2 + (1 - A ^ 2) * ‖F x‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right hαγ hnonneg
      _ ≤ (polyakEGStepSize F γ x * γ) * ⟪F (extrapPoint F γ x), F x⟫_ℝ :=
          mul_le_mul_of_nonneg_left (inner_extrapPoint_ge_half hA0.le hcrit)
            (mul_nonneg hα_nonneg hγ.le)
  linarith

/-- One-step Fejér descent inequality for `polyakEGIter` on a monotone operator. -/
theorem polyakEGIter_norm_sub_sq_le_monotone {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A ≤ 1)
    {k : ℕ} (hγ : 0 < γ k) (hcrit : SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k)) :
    ‖polyakEGIter F γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      ‖polyakEGIter F γ x₀ k - xStar‖ ^ 2 -
        (γ k) ^ 2 / (2 * (1 + A)) *
          (‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2 +
            (1 - A ^ 2) * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) := by
  rw [polyakEGIter_succ]; exact polyakEGStep_norm_sub_sq_le_monotone hmono hxStar hA0 hA1 hγ hcrit

/-- Telescoping residual sum bound with remainder `‖x_{K+1} - x_*‖ ^ 2` for `PolyakEG`. -/
theorem sum_polyakEGIter_residual_le_sub {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A ≤ 1)
    (K : ℕ) (hγ : ∀ k ≤ K, 0 < γ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k)) :
    ∑ k ∈ Finset.range (K + 1),
        (γ k) ^ 2 / (2 * (1 + A)) *
          (‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2 +
            (1 - A ^ 2) * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) ≤
      ‖x₀ - xStar‖ ^ 2 - ‖polyakEGIter F γ x₀ (K + 1) - xStar‖ ^ 2 := by
  have htel : ∑ k ∈ Finset.range (K + 1),
      (‖polyakEGIter F γ x₀ k - xStar‖ ^ 2 - ‖polyakEGIter F γ x₀ (k + 1) - xStar‖ ^ 2) =
      ‖x₀ - xStar‖ ^ 2 - ‖polyakEGIter F γ x₀ (K + 1) - xStar‖ ^ 2 := by
    simpa only [polyakEGIter_zero] using
      Finset.sum_range_sub' (fun k ↦ ‖polyakEGIter F γ x₀ k - xStar‖ ^ 2) (K + 1)
  rw [← htel]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  linarith [polyakEGIter_norm_sub_sq_le_monotone hmono hxStar hA0 hA1 (hγ k hkK) (hcrit k hkK)]

/-- Telescoping residual sum bound for `PolyakEG` on monotone operators. -/
theorem sum_polyakEGIter_residual_le {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A ≤ 1)
    (K : ℕ) (hγ : ∀ k ≤ K, 0 < γ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k)) :
    ∑ k ∈ Finset.range (K + 1),
        (γ k) ^ 2 / (2 * (1 + A)) *
          (‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2 +
            (1 - A ^ 2) * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) ≤
      ‖x₀ - xStar‖ ^ 2 := by
  linarith [sum_polyakEGIter_residual_le_sub hmono hxStar hA0 hA1 K hγ hcrit,
    sq_nonneg ‖polyakEGIter F γ x₀ (K + 1) - xStar‖]

/-- Minimum weighted squared extrapolation residual bound (`Finset.inf'` form) for `PolyakEG`
on monotone operators under the critical condition with `A ∈ (0, 1]`. -/
theorem polyakEG_min_extrap_residual_sq_le {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A ≤ 1)
    (K : ℕ) (hγ : ∀ k ≤ K, 0 < γ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k)) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ (γ k) ^ 2 * ‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2) ≤
      (1 + A) ^ 2 * ‖x₀ - xStar‖ ^ 2 / ((K : ℝ) + 1) := by
  have h1A : 0 < 1 + A := by linarith
  have hsum : ∑ k ∈ Finset.range (K + 1),
      (1 / (1 + A) ^ 2) *
        ((γ k) ^ 2 * ‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2) ≤
      ‖x₀ - xStar‖ ^ 2 := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (sum_polyakEGIter_residual_le hmono hxStar hA0 hA1 K hγ hcrit)
    have hhi := (norm_extrap_bounds_of_criticalCond
      (hcrit k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).2
    rw [← extrapPoint_apply] at hhi
    have hsq : ‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2 / (1 + A) ^ 2 ≤
        ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos h1A)).mpr
        ((pow_le_pow_left₀ (norm_nonneg _) hhi 2).trans_eq (by ring))
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 - A ^ 2 by nlinarith)
    rw [show (1 / (1 + A) ^ 2) *
        ((γ k) ^ 2 * ‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2) =
        (γ k) ^ 2 / (2 * (1 + A)) *
          (‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2 +
            (1 - A ^ 2) * (‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2 /
              (1 + A) ^ 2)) by field_simp [h1A.ne']; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hmul _) (by positivity)
  exact (inf'_range_add_one_le_of_sum_le (by positivity) hsum).trans_eq (by field_simp [h1A.ne'])

/-- Existential form of `polyakEG_min_extrap_residual_sq_le`. -/
theorem polyakEG_exists_extrap_residual_sq_le {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A ≤ 1)
    (K : ℕ) (hγ : ∀ k ≤ K, 0 < γ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k)) :
    ∃ k ≤ K, (γ k) ^ 2 * ‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2 ≤
        (1 + A) ^ 2 * ‖x₀ - xStar‖ ^ 2 / ((K : ℝ) + 1) := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun k ↦ (γ k) ^ 2 * ‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2)
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk),
    hkeq ▸ polyakEG_min_extrap_residual_sq_le hmono hxStar hA0 hA1 K hγ hcrit⟩

/-- Minimum weighted squared iterate residual bound (`Finset.inf'` form) for `PolyakEG` on
monotone operators under the critical condition with `A ∈ (0, 1)`. -/
theorem polyakEG_min_iter_residual_sq_le {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A < 1)
    (K : ℕ) (hγ : ∀ k ≤ K, 0 < γ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k)) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ (γ k) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
  have h1A : 0 < 1 + A := by linarith
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have hsum : ∑ k ∈ Finset.range (K + 1),
      ((1 - A) / (1 + A)) * ((γ k) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) ≤
      ‖x₀ - xStar‖ ^ 2 := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (sum_polyakEGIter_residual_le hmono hxStar hA0 hA1.le K hγ hcrit)
    have hlo := (norm_extrap_bounds_of_criticalCond
      (hcrit k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).1
    rw [← extrapPoint_apply] at hlo
    have hsq : (1 - A) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 ≤
        ‖F (extrapPoint F (γ k) (polyakEGIter F γ x₀ k))‖ ^ 2 :=
      (pow_le_pow_left₀ (mul_nonneg h1mA.le (norm_nonneg _)) hlo 2).trans_eq' (by ring)
    rw [show ((1 - A) / (1 + A)) * ((γ k) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) =
        (γ k) ^ 2 / (2 * (1 + A)) *
          ((1 - A) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 +
            (1 - A ^ 2) * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) by field_simp [h1A.ne']; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hsq _) (by positivity)
  exact (inf'_range_add_one_le_of_sum_le (div_pos h1mA h1A) hsum).trans_eq
    (by field_simp [h1A.ne', h1mA.ne'])

/-- Existential form of `polyakEG_min_iter_residual_sq_le`. -/
theorem polyakEG_exists_iter_residual_sq_le {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A < 1)
    (K : ℕ) (hγ : ∀ k ≤ K, 0 < γ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k)) :
    ∃ k ≤ K, (γ k) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 ≤
        (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun k ↦ (γ k) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2)
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk),
    hkeq ▸ polyakEG_min_iter_residual_sq_le hmono hxStar hA0 hA1 K hγ hcrit⟩

/-- One-step contraction inequality for `polyakEGStep` on a `μ`-strongly monotone
operator `F` with `A ∈ (0, 1)` and `0 < γ`. -/
theorem polyakEG_strongMonotone_step_le {F : E → E} {x xStar : E} {μ A γ : ℝ}
    (hstrong : IsStronglyMonotoneOperator μ F) (hμ : 0 < μ) (hxStar : F xStar = 0)
    (hA0 : 0 < A) (hA1 : A < 1) (hγ : 0 < γ) (hcrit : SatisfiesCriticalCond F A γ x) :
    ‖polyakEGStep F γ x - xStar‖ ^ 2 ≤
      (1 - 2 * (1 - A) * γ * μ / (1 + A) ^ 2) * ‖x - xStar‖ ^ 2 := by
  have h1A : 0 < 1 + A := by linarith
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  set α := polyakEGStepSize F γ x
  set xHat := extrapPoint F γ x
  have hα_ge : γ / (1 + A) ≤ α := polyakEGStepSize_ge hA0 hA1.le hγ hcrit
  have hα_nonneg : 0 ≤ α := le_trans (div_pos hγ h1A).le hα_ge
  have hexpand : ‖polyakEGStep F γ x - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪F xHat, xHat - xStar⟫_ℝ - α * γ * ⟪F xHat, F x⟫_ℝ := by
    have hsq_id : α ^ 2 * ‖F xHat‖ ^ 2 = α * ⟪F xHat, x - xHat⟫_ℝ := by
      rw [sq, mul_assoc, polyakEGStepSize_mul_norm_sq F γ x]
    rw [polyakEGStep_apply, norm_egStep_sub_sq_expand, hsq_id, sub_extrapPoint_eq,
      real_inner_smul_right]
    ring
  have hstr_xStar : μ * ‖xHat - xStar‖ ^ 2 ≤ ⟪F xHat, xHat - xStar⟫_ℝ := by
    simpa [hxStar] using hstrong xHat xStar
  set ω := 2 * A / (1 - A)
  have hω_pos : 0 < ω := div_pos (by positivity) h1mA
  have hyoung : ‖x - xStar‖ ^ 2 / (1 + ω) ≤ ‖xHat - xStar‖ ^ 2 + ‖x - xHat‖ ^ 2 / ω := by
    have h0 : 0 ≤ ‖ω • (xHat - xStar) - (x - xHat)‖ ^ 2 := sq_nonneg _
    have h1 : ‖ω • (xHat - xStar) - (x - xHat)‖ ^ 2 =
        ω ^ 2 * ‖xHat - xStar‖ ^ 2 - 2 * ω * ⟪xHat - xStar, x - xHat⟫_ℝ + ‖x - xHat‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hω_pos, real_inner_smul_left]
      ring
    have h2 : ‖x - xStar‖ ^ 2 =
        ‖xHat - xStar‖ ^ 2 + 2 * ⟪xHat - xStar, x - xHat⟫_ℝ + ‖x - xHat‖ ^ 2 := by
      rw [show x - xStar = (xHat - xStar) + (x - xHat) by abel, norm_add_sq_real]
    have hdiv : ‖x - xStar‖ ^ 2 ≤ (1 + ω) * (ω * ‖xHat - xStar‖ ^ 2 + ‖x - xHat‖ ^ 2) / ω :=
      (le_div_iff₀ hω_pos).mpr (by nlinarith)
    exact (div_le_iff₀ (by positivity)).mpr <| hdiv.trans_eq (by field_simp [hω_pos.ne'])
  have hdiff_sub : ‖x - xHat‖ ^ 2 = γ ^ 2 * ‖F x‖ ^ 2 := by
    rw [sub_extrapPoint_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hγ, mul_pow]
  have hstr_extrap : γ * μ * ‖F x‖ ^ 2 ≤ ‖F x‖ ^ 2 - ⟪F xHat, F x⟫_ℝ := by
    have h := hstrong x xHat
    rw [sub_extrapPoint_eq, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg hγ.le, mul_pow] at h
    exact le_of_mul_le_mul_right
      (by linarith [show γ * μ * ‖F x‖ ^ 2 * γ = μ * (γ ^ 2 * ‖F x‖ ^ 2) by ring,
        show (‖F x‖ ^ 2 - ⟪F xHat, F x⟫_ℝ) * γ = γ * (‖F x‖ ^ 2 - ⟪F xHat, F x⟫_ℝ) by ring]) hγ
  have hinner_Fx : (1 - A) * ‖F x‖ ^ 2 ≤ ⟪F xHat, F x⟫_ℝ :=
    (le_max_left _ _).trans (by
      simpa only [← extrapPoint_apply] using
        inner_extrap_ge_max_of_criticalCond hA0.le hA1.le hcrit)
  have hrest_nonpos : (2 * γ * μ / ω) * ‖F x‖ ^ 2 - ⟪F xHat, F x⟫_ℝ ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hstr_extrap (div_nonneg zero_le_two hω_pos.le)
    have hcoef : (1 + 2 / ω) * (1 - A) = 2 / ω := by
      dsimp only [ω]; field_simp [h1mA.ne', hA0.ne']; ring
    have h2 := mul_le_mul_of_nonneg_left hinner_Fx
      (add_pos zero_lt_one (div_pos zero_lt_two hω_pos)).le
    rw [← mul_assoc, hcoef] at h2
    linarith [show (2 / ω) * (γ * μ * ‖F x‖ ^ 2) = (2 * γ * μ / ω) * ‖F x‖ ^ 2 by ring]
  have hstep1 : ‖polyakEGStep F γ x - xStar‖ ^ 2 ≤ (1 - 2 * α * μ / (1 + ω)) * ‖x - xStar‖ ^ 2 := by
    have hhyoung := mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤ 2 * α * μ)
    rw [hdiff_sub] at hhyoung
    have h_st := mul_le_mul_of_nonneg_left hstr_xStar (by positivity : 0 ≤ 2 * α)
    have heq1 : 2 * α * μ * (‖x - xStar‖ ^ 2 / (1 + ω)) =
        (2 * α * μ / (1 + ω)) * ‖x - xStar‖ ^ 2 := by ring
    have heq2 : 2 * α * μ * (‖xHat - xStar‖ ^ 2 + γ ^ 2 * ‖F x‖ ^ 2 / ω) =
        2 * α * (μ * ‖xHat - xStar‖ ^ 2) + α * γ * ((2 * γ * μ / ω) * ‖F x‖ ^ 2) := by ring
    rw [heq1, heq2] at hhyoung
    have hdrop := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα_nonneg hγ.le) hrest_nonpos
    rw [hexpand]; linarith
  have h1ω : 1 / (1 + ω) = (1 - A) / (1 + A) := by
    dsimp only [ω]; field_simp [h1mA.ne', h1A.ne']; ring
  have hrate : 1 - 2 * α * μ / (1 + ω) ≤ 1 - 2 * (1 - A) * γ * μ / (1 + A) ^ 2 := by
    rw [show 2 * α * μ / (1 + ω) = 2 * α * μ * (1 / (1 + ω)) by ring, h1ω]
    have hmul : 2 * (1 - A) * γ * μ / (1 + A) ^ 2 ≤ 2 * α * μ * ((1 - A) / (1 + A)) :=
      (by field_simp [h1A.ne'] : 2 * (1 - A) * γ * μ / (1 + A) ^ 2 =
        2 * (γ / (1 + A)) * μ * ((1 - A) / (1 + A))) ▸ by gcongr
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_right hrate (sq_nonneg _))

private lemma polyakEGIter_eq_of_map_eq_zero {F : E → E} {γ : ℕ → ℝ} {xStar : E}
    (hxStar : F xStar = 0) (n : ℕ) : polyakEGIter F γ xStar n = xStar := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [polyakEGIter_succ, polyakEGStep_apply, ih,
        show extrapPoint F (γ n) xStar = xStar by simp [extrapPoint_apply, hxStar],
        hxStar, smul_zero, sub_zero]

private lemma polyakEG_strongMonotone_factor_pos {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E}
    {μ A : ℝ} (hstrong : IsStronglyMonotoneOperator μ F) (hμ : 0 < μ) (hxStar : F xStar = 0)
    (hA0 : 0 < A) (hA1 : A < 1) (hx0 : x₀ ≠ xStar) (k : ℕ) (hγ : ∀ j ≤ k, 0 < γ j)
    (hcrit : ∀ j ≤ k, SatisfiesCriticalCond F A (γ j) (polyakEGIter F γ x₀ j)) :
    ∀ j ≤ k, 0 < 1 - 2 * (1 - A) * γ j * μ / (1 + A) ^ 2 := by
  have h1A : 0 < 1 + A := by linarith
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have hinv_ne : ∀ j ≤ k, polyakEGIter F γ x₀ j ≠ xStar := by
    intro j hj
    induction j with
    | zero => exact hx0
    | succ j ih =>
        have hj_le : j ≤ k := Nat.le_of_succ_le hj
        have hFxj_ne : F (polyakEGIter F γ x₀ j) ≠ 0 := fun h0 ↦
          ih hj_le ((hstrong.injective hμ) (h0.trans hxStar.symm))
        have hlo := (norm_extrap_bounds_of_criticalCond (hcrit j hj_le)).1
        rw [← extrapPoint_apply] at hlo
        set xj := polyakEGIter F γ x₀ j
        set xhatj := extrapPoint F (γ j) xj
        have hFxhat_ne : F xhatj ≠ 0 := fun h0 ↦ by
          have := mul_pos h1mA (norm_pos_iff.mpr hFxj_ne)
          rw [h0, norm_zero] at hlo; linarith
        intro heq
        have hxj_eq : xj - xStar = polyakEGStepSize F (γ j) xj • F xhatj := by
          calc xj - xStar = xj - (xj - polyakEGStepSize F (γ j) xj • F xhatj) := by
                  rw [← heq, polyakEGIter_succ, polyakEGStep_apply]
            _ = polyakEGStepSize F (γ j) xj • F xhatj := sub_sub_cancel _ _
        have hinner0 : ⟪F xhatj, xhatj - xStar⟫_ℝ = 0 := by
          have h1 : ⟪F xhatj, xj - xStar⟫_ℝ = ⟪F xhatj, xj - xhatj⟫_ℝ := by
            rw [hxj_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
              polyakEGStepSize_mul_norm_sq]
          rw [show xhatj - xStar = (xj - xStar) - (xj - xhatj) by abel, inner_sub_right, h1,
            sub_self]
        have hstr := hstrong xhatj xStar
        rw [hxStar, sub_zero, hinner0] at hstr
        have h0 : ‖xhatj - xStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hstr hμ
        exact hFxhat_ne ((sub_eq_zero.mp (norm_eq_zero.mp
          (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))) ▸ hxStar)
  intro j hj
  set xj := polyakEGIter F γ x₀ j
  set xhatj := extrapPoint F (γ j) xj
  have hFxj_ne : F xj ≠ 0 := fun h0 ↦
    hinv_ne j hj ((hstrong.injective hμ) (h0.trans hxStar.symm))
  have hcritj := satisfiesCriticalCond_iff.mp (hcrit j hj)
  rw [← extrapPoint_apply] at hcritj
  have hnorm_sub : ‖xj - xhatj‖ = γ j * ‖F xj‖ := by
    rw [sub_extrapPoint_eq, norm_smul, Real.norm_of_nonneg (hγ j hj).le]
  have hγμ_le : γ j * μ ≤ A := by
    have hmul : (γ j * μ) * (γ j * ‖F xj‖ ^ 2) ≤ A * (γ j * ‖F xj‖ ^ 2) := by
      calc (γ j * μ) * (γ j * ‖F xj‖ ^ 2)
          = μ * ‖xj - xhatj‖ ^ 2 := by rw [hnorm_sub]; ring
        _ ≤ ‖F xj - F xhatj‖ * ‖xj - xhatj‖ := (hstrong xj xhatj).trans (real_inner_le_norm _ _)
        _ = ‖F xhatj - F xj‖ * (γ j * ‖F xj‖) := by rw [norm_sub_rev, hnorm_sub]
        _ ≤ (A * ‖F xj‖) * (γ j * ‖F xj‖) :=
            mul_le_mul_of_nonneg_right hcritj (mul_nonneg (hγ j hj).le (norm_nonneg _))
        _ = A * (γ j * ‖F xj‖ ^ 2) := by ring
    exact le_of_mul_le_mul_right hmul (mul_pos (hγ j hj) (sq_pos_of_pos (norm_pos_iff.mpr hFxj_ne)))
  have hnum : 2 * (1 - A) * γ j * μ < (1 + A) ^ 2 :=
    calc 2 * (1 - A) * γ j * μ = 2 * (1 - A) * (γ j * μ) := by ring
      _ ≤ 2 * (1 - A) * A := mul_le_mul_of_nonneg_left hγμ_le (by positivity)
      _ < (1 + A) ^ 2 := by nlinarith [hA0]
  rw [sub_pos, div_lt_one (sq_pos_of_pos h1A)]; exact hnum

/-- Unified linear convergence bound for `PolyakEG` on `μ`-strongly monotone operators (`0 < μ`,
`A ∈ (0, 1)`). -/
theorem polyakEG_strongMonotone_linear_rate {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {μ A : ℝ}
    (hstrong : IsStronglyMonotoneOperator μ F) (hμ : 0 < μ) (hxStar : F xStar = 0)
    (hA0 : 0 < A) (hA1 : A < 1) (k : ℕ) (hγ : ∀ j ≤ k, 0 < γ j)
    (hcrit : ∀ j ≤ k, SatisfiesCriticalCond F A (γ j) (polyakEGIter F γ x₀ j)) :
    ‖polyakEGIter F γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      (∏ j ∈ Finset.range (k + 1), (1 - 2 * (1 - A) * γ j * μ / (1 + A) ^ 2)) *
        ‖x₀ - xStar‖ ^ 2 := by
  by_cases hx0 : x₀ = xStar
  · rw [hx0, polyakEGIter_eq_of_map_eq_zero hxStar (k + 1), sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero]
  · have hfac := polyakEG_strongMonotone_factor_pos hstrong hμ hxStar hA0 hA1 hx0 k hγ hcrit
    have hind : ∀ m ≤ k + 1, ‖polyakEGIter F γ x₀ m - xStar‖ ^ 2 ≤
        (∏ j ∈ Finset.range m, (1 - 2 * (1 - A) * γ j * μ / (1 + A) ^ 2)) * ‖x₀ - xStar‖ ^ 2 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          have hm_le : m ≤ k := Nat.le_of_succ_le_succ hm
          have hstep := polyakEG_strongMonotone_step_le
            hstrong hμ hxStar hA0 hA1 (hγ m hm_le) (hcrit m hm_le)
          rw [← polyakEGIter_succ] at hstep
          calc ‖polyakEGIter F γ x₀ (m + 1) - xStar‖ ^ 2
              ≤ (1 - 2 * (1 - A) * γ m * μ / (1 + A) ^ 2) *
                  ‖polyakEGIter F γ x₀ m - xStar‖ ^ 2 := hstep
            _ ≤ (1 - 2 * (1 - A) * γ m * μ / (1 + A) ^ 2) *
                  ((∏ j ∈ Finset.range m, (1 - 2 * (1 - A) * γ j * μ / (1 + A) ^ 2)) *
                    ‖x₀ - xStar‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (hfac m hm_le).le
            _ = (∏ j ∈ Finset.range (m + 1), (1 - 2 * (1 - A) * γ j * μ / (1 + A) ^ 2)) *
                  ‖x₀ - xStar‖ ^ 2 := by rw [Finset.prod_range_succ]; ring
    exact hind (k + 1) le_rfl

end UnifiedConvergence

/-! ### 4. Explicit Convergence Consequences -/

section ExplicitConsequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inf'_range_add_one_const_mul {K : ℕ} {c : ℝ} (hc : 0 < c) (f : ℕ → ℝ) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (fun k ↦ c * f k) =
      c * (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one f := by
  refine le_antisymm ?_ (Finset.le_inf' Finset.nonempty_range_add_one _ fun k hk ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le f hk) hc.le)
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one f
  rw [hkeq]; exact Finset.inf'_le (fun j ↦ c * f j) hk

/-- **Lipschitz extrapolation-residual rate ($A = 1$, $\gamma_k = 1 / L$).** -/
theorem polyakEG_lipschitz_extrap_rate {F : E → E} {L : ℝ≥0} {x₀ xStar : E}
    (hmono : IsMonotoneOperator F) (hlip : LipschitzWith L F) (hL : 0 < (L : ℝ))
    (hxStar : F xStar = 0) (K : ℕ) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ ‖F (extrapPoint F (1 / (L : ℝ))
          (polyakEGIter F (fun _ ↦ 1 / (L : ℝ)) x₀ k))‖ ^ 2) ≤
      4 * (L : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2 / ((K : ℝ) + 1) := by
  have hmaster := polyakEG_min_extrap_residual_sq_le (x₀ := x₀) hmono hxStar one_pos le_rfl K
    (fun _ _ ↦ div_pos one_pos hL)
    (fun _ _ ↦ satisfiesCriticalCond_of_lipschitzWith hlip hL (div_pos one_pos hL) le_rfl)
  rw [inf'_range_add_one_const_mul (sq_pos_of_pos (div_pos one_pos hL))] at hmaster
  calc (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one _
      = (L : ℝ) ^ 2 * ((1 / (L : ℝ)) ^ 2 *
          (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one _) := by field_simp [hL.ne']
    _ ≤ (L : ℝ) ^ 2 * ((1 + 1) ^ 2 * ‖x₀ - xStar‖ ^ 2 / ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hmaster (sq_nonneg (L : ℝ))
    _ = 4 * (L : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2 / ((K : ℝ) + 1) := by ring

/-- **Lipschitz iterate-residual rate ($A \in (0, 1)$, $\gamma_k = A / L$).** -/
theorem polyakEG_lipschitz_iter_rate {F : E → E} {L : ℝ≥0} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hlip : LipschitzWith L F) (hL : 0 < (L : ℝ))
    (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A < 1) (K : ℕ) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ ‖F (polyakEGIter F (fun _ ↦ A / (L : ℝ)) x₀ k)‖ ^ 2) ≤
      (1 + A) * (L : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (A ^ 2 * (1 - A) * ((K : ℝ) + 1)) := by
  have hmaster := polyakEG_min_iter_residual_sq_le (x₀ := x₀) hmono hxStar hA0 hA1 K
    (fun _ _ ↦ div_pos hA0 hL)
    (fun _ _ ↦ satisfiesCriticalCond_of_lipschitzWith hlip hL (div_pos hA0 hL) le_rfl)
  rw [inf'_range_add_one_const_mul (sq_pos_of_pos (div_pos hA0 hL))] at hmaster
  calc (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one _
      = ((L : ℝ) / A) ^ 2 * ((A / (L : ℝ)) ^ 2 *
          (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one _) := by
        field_simp [hA0.ne', hL.ne']
    _ ≤ ((L : ℝ) / A) ^ 2 * ((1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hmaster (sq_nonneg ((L : ℝ) / A))
    _ = (1 + A) * (L : ℝ) ^ 2 * ‖x₀ - xStar‖ ^ 2 / (A ^ 2 * (1 - A) * ((K : ℝ) + 1)) := by
        field_simp [hA0.ne', hL.ne']

/-- **Lipschitz strongly monotone linear rate ($A \in (0, 1)$, $\gamma_k = A / L$).** -/
theorem polyakEG_lipschitz_strongMonotone_rate {F : E → E} {L : ℝ≥0} {x₀ xStar : E} {μ A : ℝ}
    (hstrong : IsStronglyMonotoneOperator μ F) (hμ : 0 < μ) (hlip : LipschitzWith L F)
    (hL : 0 < (L : ℝ)) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A < 1) (k : ℕ) :
    ‖polyakEGIter F (fun _ ↦ A / (L : ℝ)) x₀ (k + 1) - xStar‖ ^ 2 ≤
      (1 - 2 * A * (1 - A) / (1 + A) ^ 2 * (μ / (L : ℝ))) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2 := by
  have hmaster := polyakEG_strongMonotone_linear_rate (x₀ := x₀) hstrong hμ hxStar hA0 hA1 k
    (fun _ _ ↦ div_pos hA0 hL)
    (fun _ _ ↦ satisfiesCriticalCond_of_lipschitzWith hlip hL (div_pos hA0 hL) le_rfl)
  simpa only [Finset.prod_const, Finset.card_range,
    show 1 - 2 * (1 - A) * (A / (L : ℝ)) * μ / (1 + A) ^ 2 =
      1 - 2 * A * (1 - A) / (1 + A) ^ 2 * (μ / (L : ℝ)) by ring] using hmaster

/-- **State-of-the-art linear rate at $A = 1 / 3$, $\gamma_k = 1 / (3 L)$:**
`‖x_{k+1} - xStar‖ ^ 2 ≤ (1 - μ / (4 * L)) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2`. -/
theorem polyakEG_lipschitz_strongMonotone_one_third {F : E → E} {L : ℝ≥0} {x₀ xStar : E} {μ : ℝ}
    (hstrong : IsStronglyMonotoneOperator μ F) (hμ : 0 < μ) (hlip : LipschitzWith L F)
    (hL : 0 < (L : ℝ)) (hxStar : F xStar = 0) (k : ℕ) :
    ‖polyakEGIter F (fun _ ↦ 1 / (3 * (L : ℝ))) x₀ (k + 1) - xStar‖ ^ 2 ≤
      (1 - μ / (4 * (L : ℝ))) ^ (k + 1) * ‖x₀ - xStar‖ ^ 2 := by
  have hrate := polyakEG_lipschitz_strongMonotone_rate (x₀ := x₀)
    hstrong hμ hlip hL hxStar (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) k
  rw [show (fun _ : ℕ ↦ (1 / 3 : ℝ) / (L : ℝ)) = fun _ : ℕ ↦ 1 / (3 * (L : ℝ)) by
    funext _; ring] at hrate
  rwa [show 1 - 2 * (1 / 3 : ℝ) * (1 - 1 / 3) / (1 + 1 / 3) ^ 2 * (μ / (L : ℝ)) =
      1 - μ / (4 * (L : ℝ)) by field_simp [hL.ne']; ring] at hrate

/-- Canonical recursive state sequence for `PolyakEG` with adaptive Hölder step-sizes. -/
noncomputable def polyakEGHolderState (F : E → E) (A L ν : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let x := polyakEGHolderState F A L ν x₀ k
      let γk :=
        have := Classical.propDecidable (F x = 0)
        if F x = 0 then (1 : ℝ) else (A / L) ^ (1 / ν) * ‖F x‖ ^ ((1 - ν) / ν)
      polyakEGStep F γk x

/-- Canonical adaptive Hölder extrapolation step-size schedule. -/
noncomputable def polyakEGHolderGamma (F : E → E) (A L ν : ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  have := Classical.propDecidable (F (polyakEGHolderState F A L ν x₀ k) = 0)
  if F (polyakEGHolderState F A L ν x₀ k) = 0 then (1 : ℝ)
  else (A / L) ^ (1 / ν) * ‖F (polyakEGHolderState F A L ν x₀ k)‖ ^ ((1 - ν) / ν)

private lemma polyakEGIter_holderGamma_eq (F : E → E) (A L ν : ℝ) (x₀ : E) (k : ℕ) :
    polyakEGIter F (polyakEGHolderGamma F A L ν x₀) x₀ k = polyakEGHolderState F A L ν x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [polyakEGIter_succ, ih]; rfl

/-- Strict positivity of `polyakEGHolderGamma` for `0 < A` and `0 < L`. -/
theorem polyakEGHolderGamma_pos {F : E → E} {A L ν : ℝ} (hA : 0 < A) (hL : 0 < L)
    (x₀ : E) (k : ℕ) : 0 < polyakEGHolderGamma F A L ν x₀ k := by
  dsimp only [polyakEGHolderGamma]; split_ifs with h0
  · exact one_pos
  · exact mul_pos (Real.rpow_pos_of_pos (div_pos hA hL) _)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr h0) _)

/-- Evaluation formula for `polyakEGHolderGamma` off the root set of `F`. -/
theorem polyakEGHolderGamma_of_ne_zero {F : E → E} {A L ν : ℝ} {x₀ : E} {k : ℕ}
    (hne : F (polyakEGIter F (polyakEGHolderGamma F A L ν x₀) x₀ k) ≠ 0) :
    polyakEGHolderGamma F A L ν x₀ k =
      (A / L) ^ (1 / ν) *
        ‖F (polyakEGIter F (polyakEGHolderGamma F A L ν x₀) x₀ k)‖ ^ ((1 - ν) / ν) := by
  rw [polyakEGIter_holderGamma_eq] at hne ⊢; dsimp only [polyakEGHolderGamma]; simp [hne]

/-- **$(L, \nu)$-Hölder adaptive-step convergence rate.** -/
theorem polyakEG_holder_iter_rate {F : E → E} {L ν : ℝ≥0} {γ : ℕ → ℝ} {x₀ xStar : E} {A : ℝ}
    (hmono : IsMonotoneOperator F) (hF : HolderWith L ν F) (hL : 0 < (L : ℝ))
    (hν0 : 0 < (ν : ℝ)) (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A < 1) (K : ℕ)
    (hγ_pos : ∀ k ≤ K, 0 < γ k)
    (hγ_eq : ∀ k ≤ K, F (polyakEGIter F γ x₀ k) ≠ 0 →
      γ k = (A / (L : ℝ)) ^ (1 / (ν : ℝ)) *
        ‖F (polyakEGIter F γ x₀ k)‖ ^ ((1 - (ν : ℝ)) / (ν : ℝ))) :
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ (A * ‖F (polyakEGIter F γ x₀ k)‖ / (L : ℝ)) ^ (2 / (ν : ℝ))) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
  have hcrit : ∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k) := fun k hk ↦ by
    by_cases h0 : F (polyakEGIter F γ x₀ k) = 0
    · rw [satisfiesCriticalCond_iff,
        show polyakEGIter F γ x₀ k - γ k • F (polyakEGIter F γ x₀ k) = polyakEGIter F γ x₀ k by
          simp [h0], sub_self, norm_zero, h0, norm_zero, mul_zero]
    · exact satisfiesCriticalCond_of_holderWith hF hL hν0 hA0 h0 (hγ_pos k hk)
        (le_of_eq (hγ_eq k hk h0))
  have hcongr : (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
      (fun k ↦ (A * ‖F (polyakEGIter F γ x₀ k)‖ / (L : ℝ)) ^ (2 / (ν : ℝ))) =
      (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ (γ k) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) := by
    refine inf'_range_add_one_congr fun k hk ↦ ?_
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases h0 : F (polyakEGIter F γ x₀ k) = 0
    · simp only [h0, norm_zero, mul_zero, zero_div, zero_pow two_ne_zero]
      exact Real.zero_rpow (by positivity)
    · have hprod : γ k * ‖F (polyakEGIter F γ x₀ k)‖ =
          (A * ‖F (polyakEGIter F γ x₀ k)‖ / (L : ℝ)) ^ (1 / (ν : ℝ)) := by
        rw [hγ_eq k hkK h0]; exact holder_rpow_mul_eq hA0 hL hν0 (norm_pos_iff.mpr h0)
      calc (A * ‖F (polyakEGIter F γ x₀ k)‖ / (L : ℝ)) ^ (2 / (ν : ℝ))
          = ((A * ‖F (polyakEGIter F γ x₀ k)‖ / (L : ℝ)) ^ (1 / (ν : ℝ))) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
              congr 1; push_cast; ring
        _ = (γ k) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 := by rw [← hprod]; ring
  exact hcongr ▸ polyakEG_min_iter_residual_sq_le hmono hxStar hA0 hA1 K hγ_pos hcrit

/-- Canonical recursive iterate sequence for `PolyakEG` with adaptive `(L₀, L₁)` step-sizes. -/
noncomputable def polyakEGL0L1Iter (F : E → E) (νA L₀ L₁ : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let x := polyakEGL0L1Iter F νA L₀ L₁ x₀ k
      polyakEGStep F (νA / (L₀ + L₁ * ‖F x‖)) x

/-- Canonical adaptive `(L₀, L₁)` extrapolation step-size schedule. -/
noncomputable def polyakEGL0L1Gamma (F : E → E) (νA L₀ L₁ : ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  νA / (L₀ + L₁ * ‖F (polyakEGL0L1Iter F νA L₀ L₁ x₀ k)‖)

private lemma polyakEGIter_l0l1Gamma_eq (F : E → E) (νA L₀ L₁ : ℝ) (x₀ : E) (k : ℕ) :
    polyakEGIter F (polyakEGL0L1Gamma F νA L₀ L₁ x₀) x₀ k =
      polyakEGL0L1Iter F νA L₀ L₁ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [polyakEGIter_succ, ih]; rfl

/-- Fixed-point formula for `polyakEGL0L1Gamma` along `polyakEGIter`. -/
theorem polyakEGL0L1Gamma_eq (F : E → E) (νA L₀ L₁ : ℝ) (x₀ : E) (k : ℕ) :
    polyakEGL0L1Gamma F νA L₀ L₁ x₀ k =
      νA / (L₀ + L₁ * ‖F (polyakEGIter F (polyakEGL0L1Gamma F νA L₀ L₁ x₀) x₀ k)‖) := by
  rw [polyakEGIter_l0l1Gamma_eq]; rfl

private lemma l0l1_schedule_pos_and_crit {F : E → E} {γ : ℕ → ℝ} {x₀ : E} {L₀ L₁ A νA : ℝ}
    (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hνA : 0 < νA) (hνA_le : νA * Real.exp νA ≤ A) (K : ℕ)
    (hγ : ∀ k ≤ K, γ k = νA / (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ k)‖)) :
    (∀ k ≤ K, 0 < γ k) ∧
      (∀ k ≤ K, SatisfiesCriticalCond F A (γ k) (polyakEGIter F γ x₀ k)) := by
  have hden : ∀ k : ℕ, 0 < L₀ + L₁ * ‖F (polyakEGIter F γ x₀ k)‖ := fun k ↦ by positivity
  have hpos : ∀ k ≤ K, 0 < γ k := fun k hk ↦ (hγ k hk).symm ▸ div_pos hνA (hden k)
  exact ⟨hpos, fun k hk ↦ satisfiesCriticalCond_of_isL0L1Lipschitz
    hF hL₀.le hL₁ (hden k) hνA_le (hpos k hk) (le_of_eq (hγ k hk))⟩

/-- **$(L_0, L_1)$-Lipschitz monotone convergence rates** under adaptive step-sizes. -/
theorem polyakEG_l0l1_monotone_rate {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E}
    {L₀ L₁ A νA : ℝ} (hmono : IsMonotoneOperator F)
    (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A < 1) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (K : ℕ)
    (hγ : ∀ k ≤ K, γ k = νA / (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ k)‖)) :
    let τ := Real.sqrt ((1 + A) / (1 - A)) * ‖x₀ - xStar‖ / Real.sqrt ((K : ℝ) + 1)
    ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ νA ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 /
          (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ k)‖) ^ 2) ≤ τ ^ 2) ∧
      (L₁ * τ < νA →
        (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
          (fun k ↦ ‖F (polyakEGIter F γ x₀ k)‖) ≤ L₀ * τ / (νA - L₁ * τ)) := by
  intro τ
  have h1A : 0 < 1 + A := by linarith
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hτ_sq : τ ^ 2 = (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
    dsimp only [τ]
    rw [div_pow, mul_pow, Real.sq_sqrt (div_pos h1A h1mA).le, Real.sq_sqrt hK.le]
    field_simp [h1mA.ne', hK.ne']
  obtain ⟨hγpos, hcrit⟩ := l0l1_schedule_pos_and_crit hF hL₀ hL₁ hνA hνA_le K hγ
  have hcongr : (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
      (fun k ↦ νA ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 /
        (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ k)‖) ^ 2) =
      (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
        (fun k ↦ (γ k) ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2) :=
    inf'_range_add_one_congr fun k hk ↦ by
      have hden : 0 < L₀ + L₁ * ‖F (polyakEGIter F γ x₀ k)‖ := by positivity
      rw [hγ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; field_simp [hden.ne']
  have hpart1 : (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one
      (fun k ↦ νA ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 /
        (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ k)‖) ^ 2) ≤ τ ^ 2 :=
    hcongr ▸ hτ_sq ▸ polyakEG_min_iter_residual_sq_le hmono hxStar hA0 hA1 K hγpos hcrit
  refine ⟨hpart1, fun hτ_lt ↦ ?_⟩
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun k ↦ νA ^ 2 * ‖F (polyakEGIter F γ x₀ k)‖ ^ 2 /
      (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ k)‖) ^ 2)
  set r := ‖F (polyakEGIter F γ x₀ k)‖
  have hden_pos : 0 < L₀ + L₁ * r := by positivity
  have hsq_le : (νA * r / (L₀ + L₁ * r)) ^ 2 ≤ τ ^ 2 := by
    simpa only [div_pow, mul_pow] using hkeq ▸ hpart1
  have hlin_le : νA * r / (L₀ + L₁ * r) ≤ τ := by
    have hτ_nonneg : 0 ≤ τ := by dsimp only [τ]; positivity
    nlinarith [div_nonneg (mul_nonneg hνA.le (norm_nonneg (F (polyakEGIter F γ x₀ k))))
      hden_pos.le]
  have hmul_le : νA * r ≤ τ * (L₀ + L₁ * r) := (div_le_iff₀ hden_pos).mp hlin_le
  exact (Finset.inf'_le (fun j ↦ ‖F (polyakEGIter F γ x₀ j)‖) hk).trans
    ((le_div_iff₀ (sub_pos.mpr hτ_lt)).mpr (by linarith))

/-- Iterates under the `(L₀, L₁)` schedule stay within `‖x_j - xStar‖ ≤ ‖x₀ - xStar‖`. -/
theorem polyakEG_l0l1_norm_sub_le {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E}
    {L₀ L₁ A νA : ℝ} (hmono : IsMonotoneOperator F)
    (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A ≤ 1) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (k : ℕ)
    (hγ : ∀ j ≤ k, γ j = νA / (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖)) :
    ∀ j ≤ k + 1, ‖polyakEGIter F γ x₀ j - xStar‖ ≤ ‖x₀ - xStar‖ := by
  obtain ⟨hγpos, hcrit⟩ := l0l1_schedule_pos_and_crit hF hL₀ hL₁ hνA hνA_le k hγ
  have hsq : ∀ j ≤ k + 1, ‖polyakEGIter F γ x₀ j - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
        have hj_le : j ≤ k := Nat.le_of_succ_le_succ hj
        have hstep := polyakEGIter_norm_sub_sq_le_monotone
          hmono hxStar hA0 hA1 (hγpos j hj_le) (hcrit j hj_le)
        have hdrop : 0 ≤ (γ j) ^ 2 / (2 * (1 + A)) *
            (‖F (extrapPoint F (γ j) (polyakEGIter F γ x₀ j))‖ ^ 2 +
              (1 - A ^ 2) * ‖F (polyakEGIter F γ x₀ j)‖ ^ 2) := by
          have h1mA2 : 0 ≤ 1 - A ^ 2 := by nlinarith
          positivity
        exact (by linarith : ‖polyakEGIter F γ x₀ (j + 1) - xStar‖ ^ 2 ≤
          ‖polyakEGIter F γ x₀ j - xStar‖ ^ 2).trans (ih (Nat.le_of_succ_le hj))
  intro j hj
  nlinarith [hsq j hj, norm_nonneg (polyakEGIter F γ x₀ j - xStar), norm_nonneg (x₀ - xStar)]

/-- Uniform operator-norm bound `‖F (x_j)‖ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖`. -/
theorem polyakEG_l0l1_norm_eval_le {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E}
    {L₀ L₁ A νA : ℝ} (hmono : IsMonotoneOperator F)
    (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A ≤ 1) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (k : ℕ)
    (hγ : ∀ j ≤ k, γ j = νA / (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖)) :
    ∀ j ≤ k + 1,
      ‖F (polyakEGIter F γ x₀ j)‖ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by
  have hball := polyakEG_l0l1_norm_sub_le hmono hF hL₀ hL₁ hxStar hA0 hA1 hνA hνA_le k hγ
  intro j hj
  have hrad := hball j hj
  have hlip := hF.norm_sub_le_mul_exp hL₀.le hL₁ xStar (polyakEGIter F γ x₀ j)
  rw [hxStar, zero_sub, norm_neg, norm_zero, mul_zero, add_zero,
    norm_sub_rev xStar (polyakEGIter F γ x₀ j)] at hlip
  exact hlip.trans (by gcongr)

/-- **$(L_0, L_1)$-Lipschitz strongly monotone product linear rate** under adaptive step-sizes. -/
theorem polyakEG_l0l1_strongMonotone_prod_rate {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E}
    {μ L₀ L₁ A νA : ℝ} (hstrong : IsStronglyMonotoneOperator μ F) (hμ : 0 < μ)
    (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A < 1) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (k : ℕ)
    (hγ : ∀ j ≤ k, γ j = νA / (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖)) :
    ‖polyakEGIter F γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      (∏ j ∈ Finset.range (k + 1),
        (1 - 2 * (1 - A) * νA * μ /
          ((1 + A) ^ 2 * (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖)))) *
        ‖x₀ - xStar‖ ^ 2 := by
  obtain ⟨hγpos, hcrit⟩ := l0l1_schedule_pos_and_crit hF hL₀ hL₁ hνA hνA_le k hγ
  have hmaster := polyakEG_strongMonotone_linear_rate hstrong hμ hxStar hA0 hA1 k hγpos hcrit
  have h1A : 0 < 1 + A := by linarith
  have hprod : ∏ j ∈ Finset.range (k + 1), (1 - 2 * (1 - A) * γ j * μ / (1 + A) ^ 2) =
      ∏ j ∈ Finset.range (k + 1),
        (1 - 2 * (1 - A) * νA * μ /
          ((1 + A) ^ 2 * (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖))) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hden_j : 0 < L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖ := by positivity
    rw [hγ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]; field_simp [h1A.ne', hden_j.ne']
  rwa [hprod] at hmaster

/-- **$(L_0, L_1)$-Lipschitz strongly monotone uniform-factor linear convergence rate.** -/
theorem polyakEG_l0l1_strongMonotone_rate {F : E → E} {γ : ℕ → ℝ} {x₀ xStar : E}
    {μ L₀ L₁ A νA : ℝ} (hstrong : IsStronglyMonotoneOperator μ F) (hμ : 0 < μ)
    (hF : MonotoneEquation.IsL0L1Lipschitz L₀ L₁ F) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hxStar : F xStar = 0) (hA0 : 0 < A) (hA1 : A < 1) (hνA : 0 < νA)
    (hνA_le : νA * Real.exp νA ≤ A) (k : ℕ)
    (hγ : ∀ j ≤ k, γ j = νA / (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖)) :
    ‖polyakEGIter F γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      (1 - 2 * (1 - A) * νA * μ /
        ((1 + A) ^ 2 *
          (L₀ + L₁ * L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖))) ^ (k + 1) *
        ‖x₀ - xStar‖ ^ 2 := by
  have hmono : IsMonotoneOperator F := hstrong.isMonotoneOperator hμ.le
  have hprod_bound := polyakEG_l0l1_strongMonotone_prod_rate
    hstrong hμ hF hL₀ hL₁ hxStar hA0 hA1 hνA hνA_le k hγ
  have heval_le := polyakEG_l0l1_norm_eval_le
    hmono hF hL₀ hL₁ hxStar hA0 hA1.le hνA hνA_le k hγ
  have h1A : 0 < 1 + A := by linarith
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  set M := L₀ + L₁ * L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖
  have hM_pos : 0 < M := by positivity
  by_cases hx0 : x₀ = xStar
  · rw [hx0, polyakEGIter_eq_of_map_eq_zero hxStar (k + 1), sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero]
  · obtain ⟨hγpos, hcrit⟩ := l0l1_schedule_pos_and_crit hF hL₀ hL₁ hνA hνA_le k hγ
    have hfac_pos := polyakEG_strongMonotone_factor_pos hstrong hμ hxStar hA0 hA1 hx0 k hγpos hcrit
    have hprod_le : ∏ j ∈ Finset.range (k + 1),
        (1 - 2 * (1 - A) * νA * μ /
          ((1 + A) ^ 2 * (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖))) ≤
        (1 - 2 * (1 - A) * νA * μ / ((1 + A) ^ 2 * M)) ^ (k + 1) := by
      rw [show (1 - 2 * (1 - A) * νA * μ / ((1 + A) ^ 2 * M)) ^ (k + 1) =
          ∏ _j ∈ Finset.range (k + 1), (1 - 2 * (1 - A) * νA * μ / ((1 + A) ^ 2 * M)) by
          simp [Finset.prod_const, Finset.card_range]]
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hden_j : 0 < L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖ := by positivity
        have hf := hfac_pos j hj_le
        rw [hγ j hj_le] at hf
        exact hf.le.trans_eq (by field_simp [h1A.ne', hden_j.ne'])
      · have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hden_j : 0 < L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖ := by positivity
        have hM_ge : L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖ ≤ M := by
          dsimp only [M]; nlinarith [heval_le j (Nat.le_succ_of_le hj_le)]
        have hfrac : 2 * (1 - A) * νA * μ / ((1 + A) ^ 2 * M) ≤
            2 * (1 - A) * νA * μ /
              ((1 + A) ^ 2 * (L₀ + L₁ * ‖F (polyakEGIter F γ x₀ j)‖)) := by gcongr
        linarith
    exact hprod_bound.trans (mul_le_mul_of_nonneg_right hprod_le (sq_nonneg _))

end ExplicitConsequences

end Papers.arxiv_2609_26581
