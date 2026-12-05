module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_09717.Framework

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Exact Line Search for Landweber Iteration

Formalization of Section 2.2.3 (`\label{subsec ELS}`, `\eqref{eq delta}`, `\eqref{eq delta12}`)
and the corresponding proof in Appendix B (lines 1338–1353) of Gilles Germain, *The general
regularisation scheme applied to conditional density estimation* (`arXiv:2605.09717v1`,
`paper_CDE.tex`), under standard Lean axioms:

1. **Exact line-search step sizes (`\eqref{eq delta}`)**: `stepSize1` (`δ^{(1)}`) and `stepSize2`
   (`δ^{(2)}`), nonnegativity, and the `L²(μZ)` inner-product representation `stepSize2_eq_inner`.
2. **Global quadratic optimality along `-∇F(f)`**: exact quadratic expansions
   `discrepancy_sq_sub_smul_eq` and `discrepancyK_sq_sub_smul_eq`, and unique global minimality
   `stepSize1_isMinOn` and `stepSize2_isMinOn` on both `Set.univ` and `Set.Ioi 0`.
3. **Step-size ordering (`\eqref{eq delta12}`)**: `stepSize2_le_stepSize1` for all `f : H`, the
   spectral lower bound `(2 * ‖I_k† ∘ I_k‖)⁻¹ ≤ stepSize2` at non-stationary points
   (`inv_two_opNorm_le_stepSize2`), and specializations to `RKHS.inclusionL2` and
   `RKHS.integralOpH` including `(2 * κ ^ 2)⁻¹ ≤ (2 * ‖L_H‖)⁻¹ ≤ stepSize2 ≤ stepSize1`.
4. **Unboundedness on an infinite-dimensional RKHS (lines 616–619)**: explicit witness
   `exists_rkhs_stepSize2_unbounded` using the Kronecker-delta RKHS on `ℕ` (`κ = 1`) and the
   geometric probability measure `μZ = ∑' n, 2^(-(n + 1)) δ_n`, showing `¬ FiniteDimensional ℝ H`
   and unboundedness of both `stepSize2` and `stepSize1` (hence violation of `δ_i ≤ κ⁻²`).

## Main declarations

* `Papers.arxiv_2605_09717.stepSize1`, `Papers.arxiv_2605_09717.stepSize1_def`,
  `Papers.arxiv_2605_09717.stepSize1_apply`, `Papers.arxiv_2605_09717.stepSize1_nonneg`.
* `Papers.arxiv_2605_09717.stepSize2`, `Papers.arxiv_2605_09717.stepSize2_def`,
  `Papers.arxiv_2605_09717.stepSize2_apply`, `Papers.arxiv_2605_09717.stepSize2_nonneg`,
  `Papers.arxiv_2605_09717.stepSize2_eq_inner`.
* `Papers.arxiv_2605_09717.discrepancy_sq_sub_smul_eq`,
  `Papers.arxiv_2605_09717.stepSize1_isMinOn`,
  `Papers.arxiv_2605_09717.discrepancyK_sq_sub_smul_eq`,
  `Papers.arxiv_2605_09717.stepSize2_isMinOn`.
* `Papers.arxiv_2605_09717.stepSize2_le_stepSize1`,
  `Papers.arxiv_2605_09717.inv_two_opNorm_le_stepSize2`,
  `Papers.arxiv_2605_09717.stepSize2_inclusionL2_le_stepSize1`,
  `Papers.arxiv_2605_09717.inv_two_opNorm_integralOpH_le_stepSize2`,
  `Papers.arxiv_2605_09717.stepSize_ordering_inclusionL2`.
* `Papers.arxiv_2605_09717.exists_rkhs_stepSize2_unbounded`,
  `Papers.arxiv_2605_09717.exists_rkhs_stepSize2_gt_inv_sq`.

## Source correspondence

* `paper_CDE.tex` (`arXiv:2605.09717v1`), Section 2.2.3 and Appendix B (`\label{sec proof}`, lines
  1338–1353).

## Formalization Notes

* None. (The lower bound `(2 * ‖L_H‖)⁻¹ ≤ δ^{(2)}` in `\eqref{eq delta12}` is stated under the
  tacit non-stationarity assumption `L_H (L_H f - b) ≠ 0`, while `δ^{(2)} ≤ δ^{(1)}` holds for
  all `f : H` under Lean division-by-zero totalization.)
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal

/-! ### 1. Exact Line-Search Step Sizes (`\eqref{eq delta}`) -/

section StepSizeDefs

variable {𝒵 H : Type*} [MeasurableSpace 𝒵]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact line-search step size `δ^{(1)}` minimizing `δ ↦ 𝔻(f - δ ∇F(f), f_*) ^ 2` along
`-∇F(f) = -2 • g` where `g = I_k† (I_k f) - b`: `‖g‖ ^ 2 / (2 * ‖I_k g‖ ^ 2)`. -/
def stepSize1 {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H) : ℝ :=
  let g := I_k.adjoint (I_k f) - b
  ‖g‖ ^ 2 / (2 * ‖I_k g‖ ^ 2)

/-- Unfolding formula for `stepSize1`. -/
theorem stepSize1_def {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b : H) :
    stepSize1 I_k b = fun f : H ↦
      ‖I_k.adjoint (I_k f) - b‖ ^ 2 / (2 * ‖I_k (I_k.adjoint (I_k f) - b)‖ ^ 2) := by
  rfl

/-- Evaluation of `stepSize1`. -/
@[simp, grind =]
theorem stepSize1_apply {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H) :
    stepSize1 I_k b f =
      ‖I_k.adjoint (I_k f) - b‖ ^ 2 / (2 * ‖I_k (I_k.adjoint (I_k f) - b)‖ ^ 2) := by
  rfl

/-- Nonnegativity of `stepSize1`. -/
theorem stepSize1_nonneg {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H) :
    0 ≤ stepSize1 I_k b f := by
  rw [stepSize1_apply]
  positivity

/-- Exact line-search step size `δ^{(2)}` (`\eqref{eq delta}`) minimizing
`δ ↦ 𝔻_k(f - δ ∇F(f), f_*) ^ 2` along `-∇F(f) = -2 • g` where `g = I_k† (I_k f) - b`:
`‖I_k g‖ ^ 2 / (2 * ‖I_k† (I_k g)‖ ^ 2)`. -/
def stepSize2 {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H) : ℝ :=
  let g := I_k.adjoint (I_k f) - b
  ‖I_k g‖ ^ 2 / (2 * ‖I_k.adjoint (I_k g)‖ ^ 2)

/-- Unfolding formula for `stepSize2`. -/
theorem stepSize2_def {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b : H) :
    stepSize2 I_k b = fun f : H ↦
      ‖I_k (I_k.adjoint (I_k f) - b)‖ ^ 2 /
        (2 * ‖I_k.adjoint (I_k (I_k.adjoint (I_k f) - b))‖ ^ 2) := by
  rfl

/-- Evaluation of `stepSize2`. -/
@[simp, grind =]
theorem stepSize2_apply {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H) :
    stepSize2 I_k b f =
      ‖I_k (I_k.adjoint (I_k f) - b)‖ ^ 2 /
        (2 * ‖I_k.adjoint (I_k (I_k.adjoint (I_k f) - b))‖ ^ 2) := by
  rfl

/-- Nonnegativity of `stepSize2`. -/
theorem stepSize2_nonneg {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H) :
    0 ≤ stepSize2 I_k b f := by
  rw [stepSize2_apply]
  positivity

private lemma norm_adjoint_apply_sq_eq_inner {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (g : H) :
    ‖I_k.adjoint (I_k g)‖ ^ 2 = ⟪I_k (I_k.adjoint (I_k g)), I_k g⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, adjoint_inner_right]

/-- Second equality in `\eqref{eq delta}`:
`stepSize2 I_k b f = ‖I_k g‖ ^ 2 / (2 * ⟪I_k (I_k† (I_k g)), I_k g⟫_ℝ)`. -/
theorem stepSize2_eq_inner {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H) :
    let g := I_k.adjoint (I_k f) - b
    stepSize2 I_k b f = ‖I_k g‖ ^ 2 / (2 * ⟪I_k (I_k.adjoint (I_k g)), I_k g⟫_ℝ) := by
  intro g
  rw [stepSize2_apply, norm_adjoint_apply_sq_eq_inner]

end StepSizeDefs

/-! ### 2. Exact Quadratic Optimality Along `-∇F(f)` -/

section ExactOptimality

variable {𝒵 H : Type*} [MeasurableSpace 𝒵]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact quadratic expansion of `𝔻(f - 2 δ g, f_*) ^ 2` along `-∇F(f) = -2 • g` when
`b = I_k† fStarL2`:
`discrepancyZ I_k fStarL2 (f - (2 * δ) • g) ^ 2 =`
`  discrepancyZ I_k fStarL2 f ^ 2 - 4 * δ * ‖g‖ ^ 2 + 4 * δ ^ 2 * ‖I_k g‖ ^ 2`. -/
theorem discrepancy_sq_sub_smul_eq {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ)
    (fStarL2 : Lp ℝ 2 μZ) {b : H} (hb : b = I_k.adjoint fStarL2) (f : H) (δ : ℝ) :
    let g := I_k.adjoint (I_k f) - b
    discrepancyZ I_k fStarL2 (f - (2 * δ) • g) ^ 2 =
      discrepancyZ I_k fStarL2 f ^ 2 - 4 * δ * ‖g‖ ^ 2 + 4 * δ ^ 2 * ‖I_k g‖ ^ 2 := by
  intro g
  have hg_eq : I_k.adjoint (I_k f - fStarL2) = g := by
    dsimp only [g]
    rw [map_sub, hb]
  have hinner : ⟪I_k f - fStarL2, (2 * δ) • I_k g⟫_ℝ = (2 * δ) * ‖g‖ ^ 2 := by
    rw [real_inner_smul_right, ← adjoint_inner_left, hg_eq, real_inner_self_eq_norm_sq]
  have hnorm_smul : ‖(2 * δ) • I_k g‖ ^ 2 = 4 * δ ^ 2 * ‖I_k g‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [discrepancyZ_apply, discrepancyZ_apply, map_sub, map_smul]
  have hsub : I_k f - (2 * δ) • I_k g - fStarL2 = (I_k f - fStarL2) - (2 * δ) • I_k g := by
    abel
  rw [hsub, norm_sub_sq_real, hinner, hnorm_smul]
  ring

/-- Global quadratic optimality of `stepSize1`: when `b = I_k† fStarL2` and `I_k g ≠ 0`,
`0 < stepSize1 I_k b f` and `δ ↦ discrepancyZ I_k fStarL2 (f - δ • ((2 : ℝ) • g)) ^ 2` attains
its unique global minimum on both `Set.univ` and `Set.Ioi 0` at `δ = stepSize1 I_k b f`. -/
theorem stepSize1_isMinOn {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ)
    (fStarL2 : Lp ℝ 2 μZ) {b : H} (hb : b = I_k.adjoint fStarL2) (f : H)
    (hg : I_k (I_k.adjoint (I_k f) - b) ≠ 0) :
    let g := I_k.adjoint (I_k f) - b
    let δ₁ := stepSize1 I_k b f
    0 < δ₁ ∧
      IsMinOn (fun δ : ℝ ↦ discrepancyZ I_k fStarL2 (f - δ • ((2 : ℝ) • g)) ^ 2)
        Set.univ δ₁ ∧
      IsMinOn (fun δ : ℝ ↦ discrepancyZ I_k fStarL2 (f - δ • ((2 : ℝ) • g)) ^ 2)
        (Set.Ioi 0) δ₁ ∧
      ∀ δ : ℝ, δ ≠ δ₁ →
        discrepancyZ I_k fStarL2 (f - δ₁ • ((2 : ℝ) • g)) ^ 2 <
          discrepancyZ I_k fStarL2 (f - δ • ((2 : ℝ) • g)) ^ 2 := by
  intro g δ₁
  have hg_ne : g ≠ 0 := fun h0 ↦ hg (by simp [g, h0])
  have hIk_pos : 0 < ‖I_k g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]
    rw [stepSize1_apply]
    exact div_pos hg_pos (by positivity)
  have hgnorm : ‖g‖ ^ 2 = 2 * δ₁ * ‖I_k g‖ ^ 2 := by
    have hden : 2 * ‖I_k g‖ ^ 2 ≠ 0 := by positivity
    dsimp only [δ₁]
    rw [stepSize1_apply]
    change ‖g‖ ^ 2 = 2 * (‖g‖ ^ 2 / (2 * ‖I_k g‖ ^ 2)) * ‖I_k g‖ ^ 2
    calc ‖g‖ ^ 2 = (2 * ‖I_k g‖ ^ 2) * (‖g‖ ^ 2 / (2 * ‖I_k g‖ ^ 2)) :=
          (mul_div_cancel₀ _ hden).symm
      _ = 2 * (‖g‖ ^ 2 / (2 * ‖I_k g‖ ^ 2)) * ‖I_k g‖ ^ 2 := by ring
  have hdiff (δ : ℝ) :
      discrepancyZ I_k fStarL2 (f - δ • ((2 : ℝ) • g)) ^ 2 -
          discrepancyZ I_k fStarL2 (f - δ₁ • ((2 : ℝ) • g)) ^ 2 =
        4 * ‖I_k g‖ ^ 2 * (δ - δ₁) ^ 2 := by
    have hsmul (t : ℝ) : t • ((2 : ℝ) • g) = (2 * t) • g := by
      rw [smul_smul, mul_comm]
    rw [hsmul δ, hsmul δ₁, discrepancy_sq_sub_smul_eq I_k fStarL2 hb f δ,
      discrepancy_sq_sub_smul_eq I_k fStarL2 hb f δ₁]
    change (discrepancyZ I_k fStarL2 f ^ 2 - 4 * δ * ‖g‖ ^ 2 + 4 * δ ^ 2 * ‖I_k g‖ ^ 2) -
        (discrepancyZ I_k fStarL2 f ^ 2 - 4 * δ₁ * ‖g‖ ^ 2 + 4 * δ₁ ^ 2 * ‖I_k g‖ ^ 2) =
      4 * ‖I_k g‖ ^ 2 * (δ - δ₁) ^ 2
    rw [hgnorm]
    ring
  have hmin : IsMinOn (fun δ : ℝ ↦ discrepancyZ I_k fStarL2 (f - δ • ((2 : ℝ) • g)) ^ 2)
      Set.univ δ₁ := by
    intro δ _
    change discrepancyZ I_k fStarL2 (f - δ₁ • ((2 : ℝ) • g)) ^ 2 ≤
      discrepancyZ I_k fStarL2 (f - δ • ((2 : ℝ) • g)) ^ 2
    have hnn : 0 ≤ 4 * ‖I_k g‖ ^ 2 * (δ - δ₁) ^ 2 := by positivity
    linarith [hdiff δ]
  refine ⟨hδ₁_pos, hmin, fun δ _ ↦ hmin (Set.mem_univ δ), fun δ hne ↦ ?_⟩
  have hpos : 0 < 4 * ‖I_k g‖ ^ 2 * (δ - δ₁) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith [hdiff δ]

/-- Exact quadratic expansion of `𝔻_k(f - 2 δ g, f_*) ^ 2` along `-∇F(f) = -2 • g` where
`L_H = I_k† ∘ I_k` and `g = I_k† (I_k f) - b`:
`discrepancyK L_H b (f - (2 * δ) • g) ^ 2 =`
`  ‖g‖ ^ 2 - 4 * δ * ‖I_k g‖ ^ 2 + 4 * δ ^ 2 * ‖L_H g‖ ^ 2`. -/
theorem discrepancyK_sq_sub_smul_eq {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ)
    (b f : H) (δ : ℝ) :
    let L_H := I_k.adjoint.comp I_k
    let g := I_k.adjoint (I_k f) - b
    discrepancyK L_H b (f - (2 * δ) • g) ^ 2 =
      ‖g‖ ^ 2 - 4 * δ * ‖I_k g‖ ^ 2 + 4 * δ ^ 2 * ‖L_H g‖ ^ 2 := by
  intro L_H g
  have hinner : ⟪g, (2 * δ) • L_H g⟫_ℝ = (2 * δ) * ‖I_k g‖ ^ 2 := by
    rw [real_inner_smul_right, comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hnorm_smul : ‖(2 * δ) • L_H g‖ ^ 2 = 4 * δ ^ 2 * ‖L_H g‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [discrepancyK_apply, map_sub, map_smul]
  have hsub : L_H f - (2 * δ) • L_H g - b = g - (2 * δ) • L_H g := by
    dsimp only [L_H, g]
    rw [comp_apply]
    abel
  rw [hsub, norm_sub_sq_real, hinner, hnorm_smul]
  ring

/-- Global quadratic optimality of `stepSize2`: when `L_H g ≠ 0`, `0 < stepSize2 I_k b f` and
`δ ↦ discrepancyK L_H b (f - δ • ((2 : ℝ) • g)) ^ 2` attains its unique global minimum on both
`Set.univ` and `Set.Ioi 0` at `δ = stepSize2 I_k b f`. -/
theorem stepSize2_isMinOn {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H)
    (hLg : I_k.adjoint (I_k (I_k.adjoint (I_k f) - b)) ≠ 0) :
    let L_H := I_k.adjoint.comp I_k
    let g := I_k.adjoint (I_k f) - b
    let δ₂ := stepSize2 I_k b f
    0 < δ₂ ∧
      IsMinOn (fun δ : ℝ ↦ discrepancyK L_H b (f - δ • ((2 : ℝ) • g)) ^ 2)
        Set.univ δ₂ ∧
      IsMinOn (fun δ : ℝ ↦ discrepancyK L_H b (f - δ • ((2 : ℝ) • g)) ^ 2)
        (Set.Ioi 0) δ₂ ∧
      ∀ δ : ℝ, δ ≠ δ₂ →
        discrepancyK L_H b (f - δ₂ • ((2 : ℝ) • g)) ^ 2 <
          discrepancyK L_H b (f - δ • ((2 : ℝ) • g)) ^ 2 := by
  intro L_H g δ₂
  have hIk_ne : I_k g ≠ 0 := fun h0 ↦ hLg (by simp [g, h0])
  have hIk_pos : 0 < ‖I_k g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hIk_ne)
  have hLg_pos : 0 < ‖L_H g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hLg)
  have hδ₂_pos : 0 < δ₂ := by
    dsimp only [δ₂]
    rw [stepSize2_apply]
    exact div_pos hIk_pos (by positivity)
  have hIknorm : ‖I_k g‖ ^ 2 = 2 * δ₂ * ‖L_H g‖ ^ 2 := by
    have hden : 2 * ‖L_H g‖ ^ 2 ≠ 0 := by positivity
    dsimp only [δ₂]
    rw [stepSize2_apply]
    change ‖I_k g‖ ^ 2 = 2 * (‖I_k g‖ ^ 2 / (2 * ‖L_H g‖ ^ 2)) * ‖L_H g‖ ^ 2
    calc ‖I_k g‖ ^ 2 = (2 * ‖L_H g‖ ^ 2) * (‖I_k g‖ ^ 2 / (2 * ‖L_H g‖ ^ 2)) :=
          (mul_div_cancel₀ _ hden).symm
      _ = 2 * (‖I_k g‖ ^ 2 / (2 * ‖L_H g‖ ^ 2)) * ‖L_H g‖ ^ 2 := by ring
  have hdiff (δ : ℝ) :
      discrepancyK L_H b (f - δ • ((2 : ℝ) • g)) ^ 2 -
          discrepancyK L_H b (f - δ₂ • ((2 : ℝ) • g)) ^ 2 =
        4 * ‖L_H g‖ ^ 2 * (δ - δ₂) ^ 2 := by
    have hsmul (t : ℝ) : t • ((2 : ℝ) • g) = (2 * t) • g := by
      rw [smul_smul, mul_comm]
    rw [hsmul δ, hsmul δ₂, discrepancyK_sq_sub_smul_eq I_k b f δ,
      discrepancyK_sq_sub_smul_eq I_k b f δ₂]
    change (‖g‖ ^ 2 - 4 * δ * ‖I_k g‖ ^ 2 + 4 * δ ^ 2 * ‖L_H g‖ ^ 2) -
        (‖g‖ ^ 2 - 4 * δ₂ * ‖I_k g‖ ^ 2 + 4 * δ₂ ^ 2 * ‖L_H g‖ ^ 2) =
      4 * ‖L_H g‖ ^ 2 * (δ - δ₂) ^ 2
    rw [hIknorm]
    ring
  have hmin : IsMinOn (fun δ : ℝ ↦ discrepancyK L_H b (f - δ • ((2 : ℝ) • g)) ^ 2)
      Set.univ δ₂ := by
    intro δ _
    change discrepancyK L_H b (f - δ₂ • ((2 : ℝ) • g)) ^ 2 ≤
      discrepancyK L_H b (f - δ • ((2 : ℝ) • g)) ^ 2
    have hnn : 0 ≤ 4 * ‖L_H g‖ ^ 2 * (δ - δ₂) ^ 2 := by positivity
    linarith [hdiff δ]
  refine ⟨hδ₂_pos, hmin, fun δ _ ↦ hmin (Set.mem_univ δ), fun δ hne ↦ ?_⟩
  have hpos : 0 < 4 * ‖L_H g‖ ^ 2 * (δ - δ₂) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith [hdiff δ]

end ExactOptimality

/-! ### 3. Step-Size Ordering (`\eqref{eq delta12}`, Appendix B lines 1338–1353) -/

section Ordering

variable {𝒵 H : Type*} [MeasurableSpace 𝒵]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First inequality in `\eqref{eq delta12}` (Appendix B, lines 1338–1353):
`stepSize2 I_k b f ≤ stepSize1 I_k b f` for every `f : H`. -/
theorem stepSize2_le_stepSize1 {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H) :
    stepSize2 I_k b f ≤ stepSize1 I_k b f := by
  set g := I_k.adjoint (I_k f) - b
  by_cases hLg : I_k.adjoint (I_k g) = 0
  · rw [stepSize2_apply]
    change ‖I_k g‖ ^ 2 / (2 * ‖I_k.adjoint (I_k g)‖ ^ 2) ≤ stepSize1 I_k b f
    rw [hLg, norm_zero, zero_pow two_ne_zero, mul_zero, div_zero]
    exact stepSize1_nonneg I_k b f
  · have hIk_ne : I_k g ≠ 0 := fun h0 ↦ hLg (by simp [h0])
    have hIk_pos : 0 < ‖I_k g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hIk_ne)
    have hLg_pos : 0 < ‖I_k.adjoint (I_k g)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hLg)
    have hcs : ‖I_k g‖ ^ 2 ≤ ‖I_k.adjoint (I_k g)‖ * ‖g‖ := by
      calc ‖I_k g‖ ^ 2
          = ⟪I_k g, I_k g⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪I_k.adjoint (I_k g), g⟫_ℝ := (adjoint_inner_left I_k g (I_k g)).symm
        _ ≤ ‖I_k.adjoint (I_k g)‖ * ‖g‖ := real_inner_le_norm _ _
    have hsq : (‖I_k g‖ ^ 2) ^ 2 ≤ (‖I_k.adjoint (I_k g)‖ * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs 2
    rw [stepSize2_apply, stepSize1_apply]
    change ‖I_k g‖ ^ 2 / (2 * ‖I_k.adjoint (I_k g)‖ ^ 2) ≤ ‖g‖ ^ 2 / (2 * ‖I_k g‖ ^ 2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsq]

/-- Second inequality in `\eqref{eq delta12}`: whenever `I_k† (I_k (I_k† (I_k f) - b)) ≠ 0`,
`(2 * ‖I_k† ∘ I_k‖)⁻¹ ≤ stepSize2 I_k b f`. -/
theorem inv_two_opNorm_le_stepSize2 {μZ : Measure 𝒵} (I_k : H →L[ℝ] Lp ℝ 2 μZ) (b f : H)
    (hLg : I_k.adjoint (I_k (I_k.adjoint (I_k f) - b)) ≠ 0) :
    (2 * ‖I_k.adjoint.comp I_k‖)⁻¹ ≤ stepSize2 I_k b f := by
  set g := I_k.adjoint (I_k f) - b
  have hIk_ne : I_k g ≠ 0 := fun h0 ↦ hLg (by simp [g, h0])
  have hIk_pos : 0 < ‖I_k g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hIk_ne)
  have hLg_pos : 0 < ‖I_k.adjoint (I_k g)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hLg)
  have hop_eq : ‖I_k.comp I_k.adjoint‖ = ‖I_k.adjoint.comp I_k‖ := by
    rw [norm_adjoint_comp_self]
    have hL2 : ‖I_k.comp I_k.adjoint‖ = ‖I_k.adjoint‖ * ‖I_k.adjoint‖ := by
      simpa only [adjoint_adjoint] using norm_adjoint_comp_self I_k.adjoint
    rw [hL2, LinearIsometryEquiv.norm_map adjoint I_k]
  have hbound : ‖I_k.adjoint (I_k g)‖ ^ 2 ≤ ‖I_k.adjoint.comp I_k‖ * ‖I_k g‖ ^ 2 := by
    calc ‖I_k.adjoint (I_k g)‖ ^ 2
        = ⟪I_k (I_k.adjoint (I_k g)), I_k g⟫_ℝ := norm_adjoint_apply_sq_eq_inner I_k g
      _ = ⟪(I_k.comp I_k.adjoint) (I_k g), I_k g⟫_ℝ := rfl
      _ ≤ ‖(I_k.comp I_k.adjoint) (I_k g)‖ * ‖I_k g‖ := real_inner_le_norm _ _
      _ ≤ (‖I_k.comp I_k.adjoint‖ * ‖I_k g‖) * ‖I_k g‖ :=
          mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = ‖I_k.adjoint.comp I_k‖ * ‖I_k g‖ ^ 2 := by rw [hop_eq]; ring
  have hop_pos : 0 < ‖I_k.adjoint.comp I_k‖ := by
    have hne : I_k.adjoint.comp I_k ≠ 0 := fun h0 ↦ by
      have happ : (I_k.adjoint.comp I_k) g = 0 := by simp [h0]
      exact hLg happ
    exact norm_pos_iff.mpr hne
  rw [stepSize2_apply, inv_eq_one_div]
  change 1 / (2 * ‖I_k.adjoint.comp I_k‖) ≤ ‖I_k g‖ ^ 2 / (2 * ‖I_k.adjoint (I_k g)‖ ^ 2)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hbound]

end Ordering

section RKHSOrdering

variable {𝒵 H : Type*} [MeasurableSpace 𝒵] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ]

/-- Specialization of `stepSize2_le_stepSize1` to the RKHS `L²`-inclusion `RKHS.inclusionL2`. -/
theorem stepSize2_inclusionL2_le_stepSize1 {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {κ : ℝ}
    (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ) (b f : H) :
    stepSize2 (RKHS.inclusionL2 H μZ hκ hbound hmeas) b f ≤
      stepSize1 (RKHS.inclusionL2 H μZ hκ hbound hmeas) b f :=
  stepSize2_le_stepSize1 (RKHS.inclusionL2 H μZ hκ hbound hmeas) b f

/-- Specialization of `inv_two_opNorm_le_stepSize2` to `RKHS.inclusionL2` and `RKHS.integralOpH`,
together with `(2 * κ ^ 2)⁻¹ ≤ (2 * ‖RKHS.integralOpH ...‖)⁻¹`. -/
theorem inv_two_opNorm_integralOpH_le_stepSize2 {μZ : Measure 𝒵} [IsProbabilityMeasure μZ]
    {κ : ℝ} (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ) (b f : H)
    (hLg : RKHS.integralOpH H μZ hκ hbound hmeas
      (RKHS.integralOpH H μZ hκ hbound hmeas f - b) ≠ 0) :
    (2 * κ ^ 2)⁻¹ ≤ (2 * ‖RKHS.integralOpH H μZ hκ hbound hmeas‖)⁻¹ ∧
      (2 * ‖RKHS.integralOpH H μZ hκ hbound hmeas‖)⁻¹ ≤
        stepSize2 (RKHS.inclusionL2 H μZ hκ hbound hmeas) b f := by
  set L_H := RKHS.integralOpH H μZ hκ hbound hmeas
  set I_k := RKHS.inclusionL2 H μZ hκ hbound hmeas
  have hL_ne : L_H ≠ 0 := fun h0 ↦ hLg (by simp [h0])
  have hL_pos : 0 < ‖L_H‖ := norm_pos_iff.mpr hL_ne
  have hL_le : ‖L_H‖ ≤ κ ^ 2 := RKHS.opNorm_integralOpH_le hκ hbound hmeas
  have hinv_le : (2 * κ ^ 2)⁻¹ ≤ (2 * ‖L_H‖)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  have hLg' : I_k.adjoint (I_k (I_k.adjoint (I_k f) - b)) ≠ 0 := by
    simpa only [L_H, I_k, RKHS.integralOpH_def, comp_apply] using hLg
  have hstep := inv_two_opNorm_le_stepSize2 I_k b f hLg'
  rw [← RKHS.integralOpH_def hκ hbound hmeas] at hstep
  exact ⟨hinv_le, hstep⟩

/-- Complete step-size ordering chain `\eqref{eq delta12}` for `RKHS.inclusionL2` and
`RKHS.integralOpH`:
`(2 * κ ^ 2)⁻¹ ≤ (2 * ‖L_H‖)⁻¹ ≤ stepSize2 I_k b f ≤ stepSize1 I_k b f`. -/
theorem stepSize_ordering_inclusionL2 {μZ : Measure 𝒵} [IsProbabilityMeasure μZ] {κ : ℝ}
    (hκ : 0 ≤ κ) (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    (hmeas : ∀ f : H, AEStronglyMeasurable (fun z : 𝒵 ↦ f z) μZ) (b f : H)
    (hLg : RKHS.integralOpH H μZ hκ hbound hmeas
      (RKHS.integralOpH H μZ hκ hbound hmeas f - b) ≠ 0) :
    (2 * κ ^ 2)⁻¹ ≤ (2 * ‖RKHS.integralOpH H μZ hκ hbound hmeas‖)⁻¹ ∧
      (2 * ‖RKHS.integralOpH H μZ hκ hbound hmeas‖)⁻¹ ≤
        stepSize2 (RKHS.inclusionL2 H μZ hκ hbound hmeas) b f ∧
      stepSize2 (RKHS.inclusionL2 H μZ hκ hbound hmeas) b f ≤
        stepSize1 (RKHS.inclusionL2 H μZ hκ hbound hmeas) b f := by
  obtain ⟨h1, h2⟩ := inv_two_opNorm_integralOpH_le_stepSize2 hκ hbound hmeas b f hLg
  exact ⟨h1, h2, stepSize2_inclusionL2_le_stepSize1 hκ hbound hmeas b f⟩

end RKHSOrdering

/-! ### 4. Unboundedness of `stepSize2` and `stepSize1` on an Infinite-Dimensional RKHS -/

section Unboundedness

/-- **Unboundedness of exact line-search step sizes on an infinite-dimensional RKHS**
(`paper_CDE.tex`, Section 2.2.3, lines 616–619): on the Kronecker-delta RKHS `H` over `ℕ`
(`k(i, j) = 1_{i = j}`, `κ = 1`) equipped with the geometric probability measure
`μZ = ∑' n, 2^(-(n + 1)) δ_n` and `b = 0`, `H` is infinite-dimensional and both `stepSize2` and
`stepSize1` are unbounded above over non-stationary points `f` (`L_H (L_H f) ≠ 0`). -/
theorem exists_rkhs_stepSize2_unbounded :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ℕ ℝ) (μZ : Measure ℕ) (_ : IsProbabilityMeasure μZ)
      (hκ : (0 : ℝ) ≤ 1) (hbound : ∀ n : ℕ, RKHS.scalarKernel H n n ≤ 1 ^ 2)
      (hmeas : ∀ f : H, AEStronglyMeasurable (fun n : ℕ ↦ f n) μZ),
      ¬ FiniteDimensional ℝ H ∧
      (∀ M : ℝ, ∃ f : H,
        RKHS.integralOpH H μZ hκ hbound hmeas
          (RKHS.integralOpH H μZ hκ hbound hmeas f) ≠ 0 ∧
        M < stepSize2 (RKHS.inclusionL2 H μZ hκ hbound hmeas) 0 f ∧
        M < stepSize1 (RKHS.inclusionL2 H μZ hκ hbound hmeas) 0 f) := by
  let K : ℕ → ℕ → ℝ := fun i j ↦ if i = j then 1 else 0
  have hK_psd : Matrix.PosSemidef K := by
    change Matrix.PosSemidef (Matrix.of K)
    rw [show Matrix.of K = (1 : Matrix ℕ ℕ ℝ) from by ext i j; simp [K, Matrix.one_apply]]
    exact Matrix.PosSemidef.one
  let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK_psd⟩
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
  have hker (i j : ℕ) : RKHS.scalarKernel H i j = if i = j then (1 : ℝ) else 0 := by
    rw [RKHS.scalarKernel_def, RKHS.OfKernel.kernel_ofKernel,
      TauCeti.positiveDefiniteKernelOperator_apply]
    simp [K]
  let μZ : Measure ℕ :=
    Measure.sum (fun n : ℕ ↦ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • Measure.dirac n)
  have hprob : IsProbabilityMeasure μZ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm (n : ℕ) :
        (((2 : ℝ≥0∞) ^ (n + 1))⁻¹ • Measure.dirac n) Set.univ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
      simp [ENNReal.inv_pow]
    simp_rw [hterm]
    rw [ENNReal.tsum_geometric_add_one]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by norm_num)]
    rw [hsub]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hκ : (0 : ℝ) ≤ 1 := zero_le_one
  have hbound : ∀ n : ℕ, RKHS.scalarKernel H n n ≤ 1 ^ 2 := fun n ↦ by
    simp [hker n n]
  have hmeas : ∀ f : H, AEStronglyMeasurable (fun n : ℕ ↦ f n) μZ :=
    fun f ↦ (measurable_of_countable _).aestronglyMeasurable
  let e : ℕ → H := RKHS.scalarKerVec H
  have he_ortho : Orthonormal ℝ e := by
    refine ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [e]
      simp [RKHS.norm_scalarKerVec, hker]
    · dsimp only [e]
      simp [hker, Ne.symm hij]
  have hnotfin : ¬ FiniteDimensional ℝ H := fun _ ↦ by
    have : Finite ℕ := he_ortho.linearIndependent.finite
    exact not_finite ℕ
  have hreal_sing (n : ℕ) : μZ.real {n} = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    have hs : μZ {n} = ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ :=
      Measure.sum_smul_dirac_singleton
    rw [Measure.real_def, hs, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  let I_k := RKHS.inclusionL2 H μZ hκ hbound hmeas
  let L_H := RKHS.integralOpH H μZ hκ hbound hmeas
  have hIk_L (x : H) : I_k.adjoint (I_k x) = L_H x := by
    dsimp only [L_H, I_k]
    rw [RKHS.integralOpH_def, comp_apply]
  have hL_eig (n : ℕ) : L_H (e n) = ((2 : ℝ) ^ (n + 1))⁻¹ • e n := by
    refine ext_inner_right ℝ fun g ↦ ?_
    rw [RKHS.inner_integralOpH]
    have hfun : (fun m : ℕ ↦ e n m * g m) = Set.indicator {n} (fun _ ↦ g n) := by
      ext m
      by_cases hm : m = n
      · subst hm
        simp [e, RKHS.scalarKerVec_apply, hker]
      · simp [e, RKHS.scalarKerVec_apply, hker, hm]
    rw [hfun, integral_indicator_const (g n) (measurableSet_singleton n), hreal_sing,
      smul_eq_mul, real_inner_smul_left, RKHS.inner_scalarKerVec_left]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, μZ, hprob, hκ,
    hbound, hmeas, hnotfin, fun M ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  set c : ℝ := ((2 : ℝ) ^ (n + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hnorm_e : ‖e n‖ = 1 := he_ortho.1 n
  have he_ne : e n ≠ 0 := fun h0 ↦ by
    have h1 := hnorm_e
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hg : I_k.adjoint (I_k (e n)) - 0 = c • e n := by
    rw [sub_zero, hIk_L, hL_eig n]
  have hL_g : I_k.adjoint (I_k (c • e n)) = (c * c) • e n := by
    rw [hIk_L, map_smul, hL_eig n, smul_smul]
  have hnorm_g : ‖c • e n‖ ^ 2 = c ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hnorm_e, mul_one]
  have hnorm_Ikg : ‖I_k (c • e n)‖ ^ 2 = c ^ 3 := by
    rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, hIk_L, map_smul, hL_eig n,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm_e]
    dsimp only [c]
    ring
  have hnorm_Lg : ‖(c * c) • e n‖ ^ 2 = c ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc_pos hc_pos), hnorm_e, mul_one]
    ring
  have htwoc : (2 * c)⁻¹ = (2 : ℝ) ^ n := by
    dsimp only [c]
    rw [mul_inv, inv_inv, pow_succ']
    ring
  have hstep2 : stepSize2 I_k 0 (e n) = (2 : ℝ) ^ n := by
    rw [stepSize2_apply, hg, hL_g, hnorm_Ikg, hnorm_Lg]
    calc c ^ 3 / (2 * c ^ 4) = (2 * c)⁻¹ := by
          field_simp [hc_ne]
      _ = (2 : ℝ) ^ n := htwoc
  have hstep1 : stepSize1 I_k 0 (e n) = (2 : ℝ) ^ n := by
    rw [stepSize1_apply, hg, hnorm_g, hnorm_Ikg]
    calc c ^ 2 / (2 * c ^ 3) = (2 * c)⁻¹ := by
          field_simp [hc_ne]
      _ = (2 : ℝ) ^ n := htwoc
  have hnat : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  refine ⟨e n, ?_, hstep2.symm ▸ lt_trans hn hnat, hstep1.symm ▸ lt_trans hn hnat⟩
  rw [hL_eig n, map_smul, hL_eig n, smul_smul]
  exact smul_ne_zero (mul_pos hc_pos hc_pos).ne' he_ne

/-- Failure of the Landweber step-size condition `δ_i ≤ 1 / κ ^ 2` (`paper_CDE.tex` lines
616–619): there exists an infinite-dimensional RKHS (`κ = 1`) and a non-stationary element `f`
with `(1 : ℝ) / 1 ^ 2 < stepSize2 ... 0 f ≤ stepSize1 ... 0 f`. -/
theorem exists_rkhs_stepSize2_gt_inv_sq :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ℕ ℝ) (μZ : Measure ℕ) (_ : IsProbabilityMeasure μZ)
      (hκ : (0 : ℝ) ≤ 1) (hbound : ∀ n : ℕ, RKHS.scalarKernel H n n ≤ 1 ^ 2)
      (hmeas : ∀ f : H, AEStronglyMeasurable (fun n : ℕ ↦ f n) μZ) (f : H),
      ¬ FiniteDimensional ℝ H ∧
      RKHS.integralOpH H μZ hκ hbound hmeas
        (RKHS.integralOpH H μZ hκ hbound hmeas f) ≠ 0 ∧
      (1 : ℝ) / 1 ^ 2 < stepSize2 (RKHS.inclusionL2 H μZ hκ hbound hmeas) 0 f ∧
      (1 : ℝ) / 1 ^ 2 < stepSize1 (RKHS.inclusionL2 H μZ hκ hbound hmeas) 0 f := by
  obtain ⟨H, _, _, _, _, μZ, hprob, hκ, hbound, hmeas, hnotfin, hunb⟩ :=
    exists_rkhs_stepSize2_unbounded
  obtain ⟨f, hne, h2, h1⟩ := hunb ((1 : ℝ) / 1 ^ 2)
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, μZ, hprob, hκ, hbound,
    hmeas, f, hnotfin, hne, h2, h1⟩

end Unboundedness

end Papers.arxiv_2605_09717
