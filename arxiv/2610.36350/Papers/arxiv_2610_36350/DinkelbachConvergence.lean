module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_36350.CholeskySpectralSOCP
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Regularity of the Dinkelbach Value Function and Convergence of HSDI

This module formalizes `\label{ssec:dink-conv}`, `\label{ssec:complexity}`, and `\label{app:proofs}`
of `arXiv:2610.36350v2` (`research_v2.tex`):

1. **Regularity of the Dinkelbach value function `\label{lem:psi-reg}`**:
   For `ψ(ρ) = inf_{x ∈ X} (N(x) - ρ D(x))` on a nonempty compact domain `X` with
   `0 < γ_min ≤ D(x)` on `X`:
   - `ψ` is concave on `ℝ` (`concaveOn_dinkelbachValue`);
   - `ψ` is strictly decreasing (`strictAnti_dinkelbachValue`), globally Lipschitz
     (`lipschitzWith_dinkelbachValue`, `exists_lipschitzWith_dinkelbachValue`), surjective onto `ℝ`
     (`surjective_dinkelbachValue`), and admits a two-sided single-valued `γ_min⁻¹`-Lipschitz
     inverse (`abs_sub_le_inv_mul_abs_dinkelbachValue_sub`,
     `exists_lipschitz_inverse_dinkelbachValue`);
   - `ψ` has a unique root `ρ⋆ = inf_{x ∈ X} N(x) / D(x)` (`existsUnique_dinkelbachValue_eq_zero`);
   - **Danskin / Envelope differentiability**: whenever the inner minimizer `x(ρ)` is unique on
     compact `X`, `ψ` is differentiable at `ρ` with `HasDerivAt ψ (-D(x(ρ))) ρ`
     (`hasDerivAt_dinkelbachValue_of_unique_minimizer`), and when locally unique near `ρ₀`,
     `deriv ψ` is continuous at `ρ₀` (`continuousAt_deriv_dinkelbachValue_of_locally_unique`).
   - **Nonsingular non-uniqueness counterexample
     (`exists_nonsingular_nonunique_dinkelbach_minimizer`)**:
     `\label{app:proofs}` states that non-uniqueness occurs only where `det M_i(ρ) = 0`; we prove
     that a nonsingular `M(ρ)` (`det M(ρ) ≠ 0`) on a compact convex nonnegative polytope `[0, 1]`
     can still admit multiple global minimizers (`x = 0` and `x = 1` for `-x² + x - 2`).
2. **Global and local convergence of the Dinkelbach loop (`\label{thm:dink-rate}`)**:
   - Part (a): for exact inner minimizers `x_k ∈ argmin_{x ∈ X} (N(x) - ρ_k D(x))` with
     `ρ_{k+1} = N(x_k) / D(x_k)`, `ρ_k` is monotonically non-increasing (`ρ_{k+1} ≤ ρ_k`),
     coincides with the Newton update `ρ_{k+1} = ρ_k - ψ(ρ_k) / (-D(x_k))`, and converges globally
     to `ρ⋆` (`dinkelbach_global_monotone_convergence`), staying in the exact SOCP regime
     whenever `∀ j, ρ_0 ≤ λ_j` (`dinkelbach_exact_along_socp_exact`).
   - Part (b): under the hypotheses of Part (a) alone (without assuming uniqueness at `ρ⋆`), the
     exact Dinkelbach sequence converges `Q`-superlinearly
     (`(ρ_{k+1} - ρ⋆) / (ρ_k - ρ⋆) → 0`, `dinkelbach_q_superlinear_convergence`) and contracts
     linearly at any rate `q ∈ (0, 1)` (`dinkelbach_exact_linear_contraction`); if in addition the
     inner minimizer is locally unique and `ψ'` is locally Lipschitz near `ρ⋆`, there exists `C > 0`
     with `0 ≤ ρ_{k+1} - ρ⋆ ≤ C * (ρ_k - ρ⋆)²` for all `k` (`dinkelbach_q_quadratic_bound`,
     `dinkelbach_q_quadratic_convergence`).
   - Part (c): for the inexact-Newton / relaxed Dinkelbach update obeying the relative forcing
     condition `0 ≤ ψ(ρ_k) - ψ^R(ρ_k) ≤ κ |ψ(ρ_k)|` with `0 ≤ κ < 1`, local `R`-linear convergence
     holds with `|ρ_k - ρ⋆| ≤ ((κ + 1) / 2)^k |ρ_0 - ρ⋆|` and
     `limsup |ρ_{k+1} - ρ⋆| / |ρ_k - ρ⋆| ≤ κ` (`inexact_dinkelbach_local_convergence_and_limsup`,
     `dinkelbach_inexact_linear_contraction`), and we witness that the residual inexact Newton
     formula in `\label{app:proofs}` differs from HSDI's primal ratio update
     `N(T y_k) / D(T y_k)` when the relaxation is strictly inexact
     (`exists_primal_ratio_ne_inexact_newton_step`).

(See `Complexity.lean` for `\label{prop:complexity}` and `\label{cor:total-complexity}`.)

## Main declarations

- Regularity of `ψ`: `dinkelbachValue_eq_of_isMinOn`, `concaveOn_dinkelbachValue`,
  `dinkelbachValue_sub_bounds`, `strictAnti_dinkelbachValue`, `lipschitzWith_dinkelbachValue`,
  `exists_lipschitzWith_dinkelbachValue`, `surjective_dinkelbachValue`,
  `abs_sub_le_inv_mul_abs_dinkelbachValue_sub`, `exists_lipschitz_inverse_dinkelbachValue`,
  `existsUnique_dinkelbachValue_eq_zero`, `hasDerivAt_dinkelbachValue_of_unique_minimizer`,
  `continuousAt_deriv_dinkelbachValue_of_locally_unique`,
  `exists_nonsingular_nonunique_dinkelbach_minimizer`.
- Exact & inexact Dinkelbach convergence: `IsExactDinkelbachSeq`, `dinkelbach_newton_update_eq`,
  `dinkelbach_global_monotone_convergence`, `dinkelbach_exact_along_socp_exact`,
  `dinkelbach_q_superlinear_convergence`, `dinkelbach_exact_linear_contraction`,
  `dinkelbach_q_quadratic_bound`, `dinkelbach_q_quadratic_convergence`, `IsInexactDinkelbachSeq`,
  `inexact_dinkelbach_local_convergence_and_limsup`, `dinkelbach_inexact_linear_contraction`,
  `exists_primal_ratio_ne_inexact_newton_step`.

## Source correspondence

- `\label{lem:psi-reg}`: `concaveOn_dinkelbachValue`, `strictAnti_dinkelbachValue`,
  `lipschitzWith_dinkelbachValue`, `exists_lipschitzWith_dinkelbachValue`,
  `surjective_dinkelbachValue`, `abs_sub_le_inv_mul_abs_dinkelbachValue_sub`,
  `exists_lipschitz_inverse_dinkelbachValue`, `existsUnique_dinkelbachValue_eq_zero`,
  `hasDerivAt_dinkelbachValue_of_unique_minimizer`,
  `continuousAt_deriv_dinkelbachValue_of_locally_unique`.
- `\label{cor:exact-regime}`: `dinkelbach_exact_along_socp_exact`.
- `\label{thm:dink-rate}`: `dinkelbach_newton_update_eq`,
  `dinkelbach_global_monotone_convergence`, `dinkelbach_q_superlinear_convergence`,
  `dinkelbach_exact_linear_contraction`, `dinkelbach_q_quadratic_bound`,
  `dinkelbach_q_quadratic_convergence`, `inexact_dinkelbach_local_convergence_and_limsup`,
  `dinkelbach_inexact_linear_contraction`, `exists_primal_ratio_ne_inexact_newton_step`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_36350

noncomputable section

/-! ### Regularity and Envelope Differentiability of `ψ` (`\label{lem:psi-reg}`) -/

section DinkelbachRegularity

variable {d : ℕ} (p : AgentParams d)

/-- On a compact nonempty set `p.feasible`, the Dinkelbach inner problem attains its minimum. -/
theorem exists_dinkelbach_minimizer (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty)
    (ρ : ℝ) : ∃ x ∈ p.feasible, IsMinOn (p.dinkelbachObjective ρ) p.feasible x :=
  hcomp.exists_isMinOn hne (p.continuous_dinkelbachObjective ρ).continuousOn

/-- At any minimizer `x` of `p.dinkelbachObjective ρ` over `p.feasible`,
`dinkelbachValue p ρ = N(x) - ρ D(x)` (`\label{lem:psi-reg}`). -/
theorem dinkelbachValue_eq_of_isMinOn {ρ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ p.feasible) (hmin : IsMinOn (p.dinkelbachObjective ρ) p.feasible x) :
    dinkelbachValue p ρ = p.dinkelbachObjective ρ x := by
  apply le_antisymm
  · exact csInf_le ⟨p.dinkelbachObjective ρ x, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
      ⟨x, hx, rfl⟩
  · exact le_csInf ⟨p.dinkelbachObjective ρ x, x, hx, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy)

/-- `dinkelbachValue p ρ ≤ p.dinkelbachObjective ρ x` for every `x ∈ p.feasible` when the image
is bounded below (in particular whenever `p.feasible` is compact). -/
theorem dinkelbachValue_le_of_mem {ρ : ℝ} (hcomp : IsCompact p.feasible)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ p.feasible) :
    dinkelbachValue p ρ ≤ p.dinkelbachObjective ρ x := by
  have hbdd : BddBelow (p.dinkelbachObjective ρ '' p.feasible) :=
    (hcomp.image (p.continuous_dinkelbachObjective ρ)).bddBelow
  exact csInf_le hbdd ⟨x, hx, rfl⟩

/-- **Concavity of `ψ` (`\label{lem:psi-reg}`)**: as a pointwise infimum of affine functions of
`ρ`, `dinkelbachValue p` is concave on `ℝ`. -/
theorem concaveOn_dinkelbachValue (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty) :
    ConcaveOn ℝ Set.univ (dinkelbachValue p) := by
  refine ⟨convex_univ, fun ρ₁ _ ρ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain ⟨x, hx, hmin⟩ := exists_dinkelbach_minimizer p hcomp hne (a * ρ₁ + b * ρ₂)
  rw [dinkelbachValue_eq_of_isMinOn p hx hmin]
  have h1 : dinkelbachValue p ρ₁ ≤ p.dinkelbachObjective ρ₁ x :=
    dinkelbachValue_le_of_mem p hcomp hx
  have h2 : dinkelbachValue p ρ₂ ≤ p.dinkelbachObjective ρ₂ x :=
    dinkelbachValue_le_of_mem p hcomp hx
  have haff : p.dinkelbachObjective (a * ρ₁ + b * ρ₂) x =
      a * p.dinkelbachObjective ρ₁ x + b * p.dinkelbachObjective ρ₂ x := by
    simp only [AgentParams.dinkelbachObjective_apply]
    have hN : a * p.riskNumerator x + b * p.riskNumerator x = p.riskNumerator x := by
      rw [← add_mul, hab, one_mul]
    linarith
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Quantitative two-sided slope bounds for `ψ`: if `γMin ≤ D(x) ≤ DMax` for all `x ∈ p.feasible`,
then for `ρ₁ ≤ ρ₂`:
`-DMax * (ρ₂ - ρ₁) ≤ ψ(ρ₂) - ψ(ρ₁) ≤ -γMin * (ρ₂ - ρ₁)` (`\label{lem:psi-reg}`). -/
theorem dinkelbachValue_sub_bounds (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty)
    {γMin DMax : ℝ} (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x)
    (hhi : ∀ x ∈ p.feasible, p.costDenominator x ≤ DMax) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    -DMax * (ρ₂ - ρ₁) ≤ dinkelbachValue p ρ₂ - dinkelbachValue p ρ₁ ∧
      dinkelbachValue p ρ₂ - dinkelbachValue p ρ₁ ≤ -γMin * (ρ₂ - ρ₁) := by
  obtain ⟨x₁, hx₁, hmin₁⟩ := exists_dinkelbach_minimizer p hcomp hne ρ₁
  obtain ⟨x₂, hx₂, hmin₂⟩ := exists_dinkelbach_minimizer p hcomp hne ρ₂
  have hψ₁ := dinkelbachValue_eq_of_isMinOn p hx₁ hmin₁
  have hψ₂ := dinkelbachValue_eq_of_isMinOn p hx₂ hmin₂
  have hle₂ : dinkelbachValue p ρ₂ ≤ p.dinkelbachObjective ρ₂ x₁ :=
    dinkelbachValue_le_of_mem p hcomp hx₁
  have hle₁ : dinkelbachValue p ρ₁ ≤ p.dinkelbachObjective ρ₁ x₂ :=
    dinkelbachValue_le_of_mem p hcomp hx₂
  have hdiff₁ : p.dinkelbachObjective ρ₂ x₁ - p.dinkelbachObjective ρ₁ x₁ =
      -(p.costDenominator x₁) * (ρ₂ - ρ₁) := by
    simp only [AgentParams.dinkelbachObjective_apply]; ring
  have hdiff₂ : p.dinkelbachObjective ρ₂ x₂ - p.dinkelbachObjective ρ₁ x₂ =
      -(p.costDenominator x₂) * (ρ₂ - ρ₁) := by
    simp only [AgentParams.dinkelbachObjective_apply]; ring
  have hsub : 0 ≤ ρ₂ - ρ₁ := sub_nonneg.mpr hρ
  constructor
  · have h1 : -DMax * (ρ₂ - ρ₁) ≤ -(p.costDenominator x₂) * (ρ₂ - ρ₁) :=
      mul_le_mul_of_nonneg_right (neg_le_neg (hhi x₂ hx₂)) hsub
    linarith
  · have h2 : -(p.costDenominator x₁) * (ρ₂ - ρ₁) ≤ -γMin * (ρ₂ - ρ₁) :=
      mul_le_mul_of_nonneg_right (neg_le_neg (hlo x₁ hx₁)) hsub
    linarith

/-- **Strict monotonicity of `ψ` (`\label{lem:psi-reg}`)**: when `0 < γMin ≤ D(x)` on compact
nonempty `p.feasible`, `dinkelbachValue p` is strictly decreasing. -/
theorem strictAnti_dinkelbachValue (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty)
    {γMin : ℝ} (hγ : 0 < γMin) (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) :
    StrictAnti (dinkelbachValue p) := by
  intro ρ₁ ρ₂ hlt
  obtain ⟨x₁, hx₁, hmin₁⟩ := exists_dinkelbach_minimizer p hcomp hne ρ₁
  have hψ₁ := dinkelbachValue_eq_of_isMinOn p hx₁ hmin₁
  have hle₂ := dinkelbachValue_le_of_mem p hcomp hx₁ (ρ := ρ₂)
  have hD : 0 < p.costDenominator x₁ := lt_of_lt_of_le hγ (hlo x₁ hx₁)
  have hstr : p.dinkelbachObjective ρ₂ x₁ < p.dinkelbachObjective ρ₁ x₁ := by
    simp only [AgentParams.dinkelbachObjective_apply]
    nlinarith
  linarith

/-- **Lipschitz continuity of `ψ` (`\label{lem:psi-reg}`)**: `ψ` is globally `DMax`-Lipschitz
(hence Lipschitz on every bounded interval) when `0 ≤ D(x) ≤ DMax` on compact nonempty `X`. -/
theorem lipschitzWith_dinkelbachValue (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty)
    {DMax : ℝ≥0} (hlo : ∀ x ∈ p.feasible, 0 ≤ p.costDenominator x)
    (hhi : ∀ x ∈ p.feasible, p.costDenominator x ≤ DMax) :
    LipschitzWith DMax (dinkelbachValue p) := by
  refine LipschitzWith.of_dist_le_mul fun ρ₁ ρ₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total ρ₁ ρ₂ with hle | hle
  · obtain ⟨h1, h2⟩ := dinkelbachValue_sub_bounds p hcomp hne hlo hhi hle
    rw [abs_sub_comm (dinkelbachValue p ρ₁), abs_of_nonpos (by linarith),
      abs_sub_comm ρ₁ ρ₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · obtain ⟨h1, h2⟩ := dinkelbachValue_sub_bounds p hcomp hne hlo hhi hle
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

/-- **Compactness-derived Lipschitz regularity of `ψ` (`\label{lem:psi-reg}`)**:
on any nonempty compact `p.feasible` with `0 ≤ D(x)`, `dinkelbachValue p` is globally Lipschitz
with constant derived directly from compactness of `p.feasible`. -/
theorem exists_lipschitzWith_dinkelbachValue (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) (hlo : ∀ x ∈ p.feasible, 0 ≤ p.costDenominator x) :
    ∃ L : ℝ≥0, LipschitzWith L (dinkelbachValue p) := by
  obtain ⟨DMax, hDMax⟩ := (hcomp.image p.continuous_costDenominator).bddAbove
  have ⟨x₀, hx₀⟩ := hne
  have hDMax_nn : 0 ≤ DMax := (hlo x₀ hx₀).trans (hDMax ⟨x₀, hx₀, rfl⟩)
  exact ⟨⟨DMax, hDMax_nn⟩,
    lipschitzWith_dinkelbachValue p hcomp hne hlo fun x hx ↦ hDMax ⟨x, hx, rfl⟩⟩

/-- **Surjectivity of `ψ` (`\label{lem:psi-reg}`)**:
when `0 < γMin ≤ D(x)` on nonempty compact `p.feasible`, `dinkelbachValue p : ℝ → ℝ` is
surjective. -/
theorem surjective_dinkelbachValue (hcomp : IsCompact p.feasible) (hne : p.feasible.Nonempty)
    {γMin : ℝ} (hγ : 0 < γMin) (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) :
    Function.Surjective (dinkelbachValue p) := by
  intro v
  obtain ⟨DMax, hDMax⟩ := (hcomp.image p.continuous_costDenominator).bddAbove
  have hhi : ∀ x ∈ p.feasible, p.costDenominator x ≤ DMax := fun x hx ↦ hDMax ⟨x, hx, rfl⟩
  obtain ⟨L, hL⟩ :=
    exists_lipschitzWith_dinkelbachValue p hcomp hne fun x hx ↦ hγ.le.trans (hlo x hx)
  set ρ₁ : ℝ := min 0 ((dinkelbachValue p 0 - v) / γMin)
  set ρ₂ : ℝ := max 0 ((dinkelbachValue p 0 - v) / γMin)
  have hρ₁_le0 : ρ₁ ≤ 0 := min_le_left _ _
  have hρ₂_ge0 : 0 ≤ ρ₂ := le_max_left _ _
  have hb₁ := (dinkelbachValue_sub_bounds p hcomp hne hlo hhi hρ₁_le0).2
  have hb₂ := (dinkelbachValue_sub_bounds p hcomp hne hlo hhi hρ₂_ge0).2
  have hv_le : v ≤ dinkelbachValue p ρ₁ := by
    have hmul : γMin * ρ₁ ≤ dinkelbachValue p 0 - v := by
      have hle : ρ₁ ≤ (dinkelbachValue p 0 - v) / γMin := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hle hγ.le
      rwa [mul_div_cancel₀ _ hγ.ne'] at this
    linarith
  have hv_ge : dinkelbachValue p ρ₂ ≤ v := by
    have hmul : dinkelbachValue p 0 - v ≤ γMin * ρ₂ := by
      have hge : (dinkelbachValue p 0 - v) / γMin ≤ ρ₂ := le_max_right _ _
      have := mul_le_mul_of_nonneg_left hge hγ.le
      rwa [mul_div_cancel₀ _ hγ.ne'] at this
    linarith
  obtain ⟨ρ, _, hρv⟩ :=
    intermediate_value_Icc' (hρ₁_le0.trans hρ₂_ge0) hL.continuous.continuousOn ⟨hv_ge, hv_le⟩
  exact ⟨ρ, hρv⟩

/-- **Single-valued Lipschitz inverse bound (`\label{lem:psi-reg}`)**:
for all `ρ₁, ρ₂ ∈ ℝ`, `|ρ₁ - ρ₂| ≤ γMin⁻¹ * |ψ(ρ₁) - ψ(ρ₂)|`. -/
theorem abs_sub_le_inv_mul_abs_dinkelbachValue_sub (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) (ρ₁ ρ₂ : ℝ) :
    |ρ₁ - ρ₂| ≤ γMin⁻¹ * |dinkelbachValue p ρ₁ - dinkelbachValue p ρ₂| := by
  obtain ⟨DMax, hDMax⟩ := (hcomp.image p.continuous_costDenominator).bddAbove
  have hhi : ∀ x ∈ p.feasible, p.costDenominator x ≤ DMax := fun x hx ↦ hDMax ⟨x, hx, rfl⟩
  have hmul : γMin * |ρ₁ - ρ₂| ≤ |dinkelbachValue p ρ₁ - dinkelbachValue p ρ₂| := by
    rcases le_total ρ₁ ρ₂ with hle | hle
    · have h2 := (dinkelbachValue_sub_bounds p hcomp hne hlo hhi hle).2
      have hnn : 0 ≤ γMin * (ρ₂ - ρ₁) := mul_nonneg hγ.le (sub_nonneg.mpr hle)
      rw [abs_sub_comm ρ₁ ρ₂, abs_of_nonneg (sub_nonneg.mpr hle),
        abs_of_nonneg (by linarith : 0 ≤ dinkelbachValue p ρ₁ - dinkelbachValue p ρ₂)]
      linarith
    · have h2 := (dinkelbachValue_sub_bounds p hcomp hne hlo hhi hle).2
      have hnn : 0 ≤ γMin * (ρ₁ - ρ₂) := mul_nonneg hγ.le (sub_nonneg.mpr hle)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm (dinkelbachValue p ρ₁),
        abs_of_nonneg (by linarith : 0 ≤ dinkelbachValue p ρ₂ - dinkelbachValue p ρ₁)]
      linarith
  calc |ρ₁ - ρ₂| = γMin⁻¹ * (γMin * |ρ₁ - ρ₂|) := by field_simp [hγ.ne']
    _ ≤ γMin⁻¹ * |dinkelbachValue p ρ₁ - dinkelbachValue p ρ₂| :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hγ.le)

/-- **Existence of a global two-sided `γMin⁻¹`-Lipschitz inverse of `ψ` (`\label{lem:psi-reg}`)**:
under `0 < γMin ≤ D(x)` on nonempty compact `p.feasible`, `dinkelbachValue p` admits a two-sided
inverse `ψInv : ℝ → ℝ` satisfying `|ψInv v₁ - ψInv v₂| ≤ γMin⁻¹ * |v₁ - v₂|` for all `v₁, v₂`. -/
theorem exists_lipschitz_inverse_dinkelbachValue (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) :
    ∃ ψInv : ℝ → ℝ,
      Function.LeftInverse ψInv (dinkelbachValue p) ∧
      Function.RightInverse ψInv (dinkelbachValue p) ∧
      ∀ v₁ v₂ : ℝ, |ψInv v₁ - ψInv v₂| ≤ γMin⁻¹ * |v₁ - v₂| := by
  let e := Equiv.ofBijective (dinkelbachValue p)
    ⟨(strictAnti_dinkelbachValue p hcomp hne hγ hlo).injective,
      surjective_dinkelbachValue p hcomp hne hγ hlo⟩
  refine ⟨e.symm, e.left_inv, e.right_inv, fun v₁ v₂ ↦ ?_⟩
  have hb := abs_sub_le_inv_mul_abs_dinkelbachValue_sub p hcomp hne hγ hlo (e.symm v₁) (e.symm v₂)
  have hr₁ : dinkelbachValue p (e.symm v₁) = v₁ := e.right_inv v₁
  have hr₂ : dinkelbachValue p (e.symm v₂) = v₂ := e.right_inv v₂
  rwa [hr₁, hr₂] at hb

/-- **Unique root of `ψ` (`\label{eq:dink-master}`, `\label{eq:dink-i}`)**: on compact nonempty
`p.feasible` with `0 < γMin ≤ D(x)`, `ρ⋆ = min_{x ∈ X} N(x)/D(x)` is the unique real root of
`dinkelbachValue p ρ = 0`. -/
theorem existsUnique_dinkelbachValue_eq_zero (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) :
    ∃! ρStar : ℝ, dinkelbachValue p ρStar = 0 := by
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x hx ↦
    lt_of_lt_of_le hγ (hlo x hx)
  have hcont_eff : ContinuousOn p.efficiency p.feasible :=
    p.continuousOn_efficiency fun x hx ↦ (hDpos x hx).ne'
  obtain ⟨xStar, hxStar, hmin_eff⟩ := hcomp.exists_isMinOn hne hcont_eff
  set ρStar := p.efficiency xStar
  have hmin_dink : IsMinOn (p.dinkelbachObjective ρStar) p.feasible xStar := by
    intro x hx
    change p.dinkelbachObjective ρStar xStar ≤ p.dinkelbachObjective ρStar x
    have hD1 : 0 < p.costDenominator xStar := hDpos xStar hxStar
    have hD2 : 0 < p.costDenominator x := hDpos x hx
    have h0 : p.dinkelbachObjective ρStar xStar = 0 := by
      simp only [AgentParams.dinkelbachObjective_apply, ρStar, AgentParams.efficiency_apply]
      field_simp [hD1.ne']
      ring
    have hge : 0 ≤ p.dinkelbachObjective ρStar x := by
      have hle : ρStar ≤ p.riskNumerator x / p.costDenominator x := hmin_eff hx
      have hmul := (le_div_iff₀ hD2).mp hle
      simp only [AgentParams.dinkelbachObjective_apply]
      linarith
    linarith
  have hroot : dinkelbachValue p ρStar = 0 := by
    rw [dinkelbachValue_eq_of_isMinOn p hxStar hmin_dink]
    have hD1 : 0 < p.costDenominator xStar := hDpos xStar hxStar
    simp only [AgentParams.dinkelbachObjective_apply, ρStar, AgentParams.efficiency_apply]
    field_simp [hD1.ne']
    ring
  refine ⟨ρStar, hroot, fun ρ hρ ↦ ?_⟩
  exact (strictAnti_dinkelbachValue p hcomp hne hγ hlo).injective (hρ.trans hroot.symm)

private lemma minimizer_tendsto_of_unique {d : ℕ} (p : AgentParams d)
    (hcomp : IsCompact p.feasible) {ρ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (huniq : ∀ x ∈ p.feasible, IsMinOn (p.dinkelbachObjective ρ₀) p.feasible x → x = x₀)
    (xSel : ℝ → EuclideanSpace ℝ (Fin d))
    (hxSel : ∀ ρ, xSel ρ ∈ p.feasible ∧ IsMinOn (p.dinkelbachObjective ρ) p.feasible (xSel ρ)) :
    Tendsto xSel (𝓝 ρ₀) (𝓝 x₀) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ ρ : ℝ, dist ρ ρ₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (xSel ρ) x₀ :=
    fun n ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose ρseq hρdist hxdist using hex
  have hρlim : Tendsto ρseq atTop (𝓝 ρ₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ (hρdist n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
  obtain ⟨xLim, hxLim_mem, φ, hφ_mono, hxLim_tendsto⟩ :=
    hcomp.tendsto_subseq (fun n ↦ (hxSel (ρseq n)).1)
  have hρ_sub : Tendsto (ρseq ∘ φ) atTop (𝓝 ρ₀) := hρlim.comp hφ_mono.tendsto_atTop
  have hmin_lim : IsMinOn (p.dinkelbachObjective ρ₀) p.feasible xLim := by
    intro y hy
    have hle_n : ∀ n, p.dinkelbachObjective (ρseq (φ n)) (xSel (ρseq (φ n))) ≤
        p.dinkelbachObjective (ρseq (φ n)) y := fun n ↦ (hxSel (ρseq (φ n))).2 hy
    have hlhs : Tendsto (fun n ↦ p.dinkelbachObjective (ρseq (φ n)) (xSel (ρseq (φ n))))
        atTop (𝓝 (p.dinkelbachObjective ρ₀ xLim)) := by
      simp only [AgentParams.dinkelbachObjective_apply]
      exact (p.continuous_riskNumerator.continuousAt.tendsto.comp hxLim_tendsto).sub
        (hρ_sub.mul (p.continuous_costDenominator.continuousAt.tendsto.comp hxLim_tendsto))
    have hrhs : Tendsto (fun n ↦ p.dinkelbachObjective (ρseq (φ n)) y)
        atTop (𝓝 (p.dinkelbachObjective ρ₀ y)) := by
      simp only [AgentParams.dinkelbachObjective_apply]
      exact tendsto_const_nhds.sub (hρ_sub.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle_n)
  have heq : xLim = x₀ := huniq xLim hxLim_mem hmin_lim
  have hdist_lim : Tendsto (fun n ↦ dist (xSel (ρseq (φ n))) x₀) atTop (𝓝 0) := by
    rw [← dist_self x₀]
    exact (hxLim_tendsto.congr (fun _ ↦ rfl)).dist tendsto_const_nhds |>.trans (by rw [heq])
  have hge : ε ≤ 0 := ge_of_tendsto' hdist_lim fun n ↦ hxdist (φ n)
  linarith

/-- **Danskin / Envelope differentiability (`\label{lem:psi-reg}`)**: if `x₀ ∈ p.feasible` is the
unique global minimizer of `p.dinkelbachObjective ρ₀` over compact `p.feasible`, then
`dinkelbachValue p` is differentiable at `ρ₀` with derivative `-p.costDenominator x₀`. -/
theorem hasDerivAt_dinkelbachValue_of_unique_minimizer (hcomp : IsCompact p.feasible)
    {ρ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ p.feasible)
    (hmin₀ : IsMinOn (p.dinkelbachObjective ρ₀) p.feasible x₀)
    (huniq : ∀ x ∈ p.feasible, IsMinOn (p.dinkelbachObjective ρ₀) p.feasible x → x = x₀) :
    HasDerivAt (dinkelbachValue p) (-p.costDenominator x₀) ρ₀ := by
  have hne : p.feasible.Nonempty := ⟨x₀, hx₀⟩
  have hexSel : ∀ ρ, ∃ x, x ∈ p.feasible ∧ IsMinOn (p.dinkelbachObjective ρ) p.feasible x :=
    fun ρ ↦ exists_dinkelbach_minimizer p hcomp hne ρ
  choose xSel hxSel using hexSel
  have hxSel_tendsto : Tendsto xSel (𝓝 ρ₀) (𝓝 x₀) :=
    minimizer_tendsto_of_unique p hcomp huniq xSel hxSel
  have hD_tendsto : Tendsto (fun ρ ↦ p.costDenominator (xSel ρ)) (𝓝 ρ₀)
      (𝓝 (p.costDenominator x₀)) :=
    p.continuous_costDenominator.continuousAt.tendsto.comp hxSel_tendsto
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hψ₀ : dinkelbachValue p ρ₀ = p.dinkelbachObjective ρ₀ x₀ :=
    dinkelbachValue_eq_of_isMinOn p hx₀ hmin₀
  have hbound : ∀ t ≠ 0,
      |t⁻¹ * (dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀) - (-p.costDenominator x₀)| ≤
        |p.costDenominator (xSel (ρ₀ + t)) - p.costDenominator x₀| := by
    intro t ht
    have hψt : dinkelbachValue p (ρ₀ + t) = p.dinkelbachObjective (ρ₀ + t) (xSel (ρ₀ + t)) :=
      dinkelbachValue_eq_of_isMinOn p (hxSel (ρ₀ + t)).1 (hxSel (ρ₀ + t)).2
    have hup : dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀ ≤
        -t * p.costDenominator x₀ := by
      have hle : dinkelbachValue p (ρ₀ + t) ≤ p.dinkelbachObjective (ρ₀ + t) x₀ :=
        dinkelbachValue_le_of_mem p hcomp hx₀
      simp only [AgentParams.dinkelbachObjective_apply] at hψ₀ hle
      linarith
    have hlo : -t * p.costDenominator (xSel (ρ₀ + t)) ≤
        dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀ := by
      have hle : dinkelbachValue p ρ₀ ≤ p.dinkelbachObjective ρ₀ (xSel (ρ₀ + t)) :=
        dinkelbachValue_le_of_mem p hcomp (hxSel (ρ₀ + t)).1
      simp only [AgentParams.dinkelbachObjective_apply] at hψt hle
      linarith
    have heq : t⁻¹ * (dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀) -
        (-p.costDenominator x₀) =
        t⁻¹ * ((dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀) +
          t * p.costDenominator x₀) := by field_simp [ht]; ring
    have hnonpos : (dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀) +
        t * p.costDenominator x₀ ≤ 0 := by linarith
    have habs_num : |(dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀) +
        t * p.costDenominator x₀| ≤
        |t| * |p.costDenominator (xSel (ρ₀ + t)) - p.costDenominator x₀| := by
      rw [abs_of_nonpos hnonpos]
      calc -((dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀) + t * p.costDenominator x₀)
          ≤ t * (p.costDenominator (xSel (ρ₀ + t)) - p.costDenominator x₀) := by linarith
        _ ≤ |t * (p.costDenominator (xSel (ρ₀ + t)) - p.costDenominator x₀)| := le_abs_self _
        _ = |t| * |p.costDenominator (xSel (ρ₀ + t)) - p.costDenominator x₀| := abs_mul _ _
    rw [heq, abs_mul, abs_inv]
    calc |t|⁻¹ * |(dinkelbachValue p (ρ₀ + t) - dinkelbachValue p ρ₀) + t * p.costDenominator x₀|
        ≤ |t|⁻¹ * (|t| * |p.costDenominator (xSel (ρ₀ + t)) - p.costDenominator x₀|) :=
          mul_le_mul_of_nonneg_left habs_num (inv_nonneg.mpr (abs_nonneg t))
      _ = |p.costDenominator (xSel (ρ₀ + t)) - p.costDenominator x₀| :=
          inv_mul_cancel_left₀ (abs_ne_zero.mpr ht) _
  have hzero : Tendsto (fun t : ℝ ↦ |p.costDenominator (xSel (ρ₀ + t)) - p.costDenominator x₀|)
      (𝓝[≠] 0) (𝓝 0) := by
    have hadd : Tendsto (fun t : ℝ ↦ ρ₀ + t) (𝓝[≠] 0) (𝓝 ρ₀) := by
      have h0 : Tendsto (fun t : ℝ ↦ ρ₀ + t) (𝓝 0) (𝓝 (ρ₀ + 0)) :=
        continuous_const.add continuous_id |>.continuousAt
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hsub := ((hD_tendsto.comp hadd).sub (tendsto_const_nhds (x := p.costDenominator x₀))).abs
    simpa [sub_self] using hsub
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [smul_eq_mul, Real.norm_eq_abs, abs_abs] using hbound t ht

/-- **Local `C¹` regularity of `ψ` (`\label{lem:psi-reg}`)**: if `p.feasible` is compact and the
inner Dinkelbach minimizer is unique on an open ball `Metric.ball ρ₀ δ` (`δ > 0`), then `ψ` is
differentiable at `ρ₀` with derivative `-p.costDenominator x₀` and `deriv (dinkelbachValue p)` is
continuous at `ρ₀`. -/
theorem continuousAt_deriv_dinkelbachValue_of_locally_unique (hcomp : IsCompact p.feasible)
    {ρ₀ δ : ℝ} (hδ : 0 < δ)
    (huniq_loc : ∀ r ∈ Metric.ball ρ₀ δ,
      ∃! y, y ∈ p.feasible ∧ IsMinOn (p.dinkelbachObjective r) p.feasible y) :
    ∃ x₀ ∈ p.feasible,
      IsMinOn (p.dinkelbachObjective ρ₀) p.feasible x₀ ∧
      HasDerivAt (dinkelbachValue p) (-p.costDenominator x₀) ρ₀ ∧
      deriv (dinkelbachValue p) ρ₀ = -p.costDenominator x₀ ∧
      ContinuousAt (deriv (dinkelbachValue p)) ρ₀ := by
  obtain ⟨x₀, ⟨hx₀_mem, hx₀_min⟩, hx₀_uniq⟩ := huniq_loc ρ₀ (Metric.mem_ball_self hδ)
  have hne : p.feasible.Nonempty := ⟨x₀, hx₀_mem⟩
  have hexSel : ∀ r, ∃ x, x ∈ p.feasible ∧ IsMinOn (p.dinkelbachObjective r) p.feasible x :=
    fun r ↦ exists_dinkelbach_minimizer p hcomp hne r
  choose xSel hxSel using hexSel
  have hderiv₀ : HasDerivAt (dinkelbachValue p) (-p.costDenominator x₀) ρ₀ :=
    hasDerivAt_dinkelbachValue_of_unique_minimizer p hcomp hx₀_mem hx₀_min
      fun y hy hm ↦ hx₀_uniq y ⟨hy, hm⟩
  have hderiv_ball : ∀ r ∈ Metric.ball ρ₀ δ,
      deriv (dinkelbachValue p) r = -p.costDenominator (xSel r) := fun r hr ↦ by
    obtain ⟨yr, ⟨hyr_mem, hyr_min⟩, hyr_uniq⟩ := huniq_loc r hr
    have hx_eq : xSel r = yr := hyr_uniq (xSel r) (hxSel r)
    have hd := hasDerivAt_dinkelbachValue_of_unique_minimizer p hcomp hyr_mem hyr_min
      fun y hy hm ↦ hyr_uniq y ⟨hy, hm⟩
    rw [hx_eq, hd.deriv]
  have hxSel_tendsto : Tendsto xSel (𝓝 ρ₀) (𝓝 x₀) :=
    minimizer_tendsto_of_unique p hcomp (fun y hy hm ↦ hx₀_uniq y ⟨hy, hm⟩) xSel hxSel
  have hD_tendsto : Tendsto (fun r ↦ -p.costDenominator (xSel r)) (𝓝 ρ₀)
      (𝓝 (-p.costDenominator x₀)) :=
    p.continuous_costDenominator.neg.continuousAt.tendsto.comp hxSel_tendsto
  have hcont : ContinuousAt (deriv (dinkelbachValue p)) ρ₀ := by
    rw [ContinuousAt, hderiv₀.deriv]
    refine hD_tendsto.congr' ?_
    filter_upwards [Metric.ball_mem_nhds ρ₀ hδ] with r hr
    exact (hderiv_ball r hr).symm
  exact ⟨x₀, hx₀_mem, hx₀_min, hderiv₀, hderiv₀.deriv, hcont⟩

private lemma oneFactor_half_eq_one_dink :
    oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2] = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi; subst hj
  simp only [oneFactorRiskMatrix_apply, Matrix.cons_val_zero,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
  have hsq : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  linarith

private lemma oneFactor_unit_agent_props_dink {q : AgentParams 1}
    (hSig : q.sigma = oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2])
    (hH : q.costMat = Matrix.diagonal ![1]) :
    q.sigma.PosDef ∧ q.IsRegular ∧ q.sigma = 1 ∧ q.costMat = 1 := by
  have hSig_pd : q.sigma.PosDef := by
    rw [hSig]
    exact oneFactorRiskMatrix_posDef _ fun j ↦ by fin_cases j; norm_num
  have hH_pd : q.costMat.PosDef := by
    rw [hH, Matrix.posDef_diagonal_iff]
    intro j; fin_cases j; norm_num
  have hreg : q.IsRegular :=
    ⟨hH_pd, ![Real.sqrt (1 / 2)], ![1 / 2], fun j ↦ by fin_cases j; norm_num, hSig⟩
  have hH1 : q.costMat = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [hH]
  exact ⟨hSig_pd, hreg, hSig.trans oneFactor_half_eq_one_dink, hH1⟩

/-- **Counterexample for nonsingular non-unique minimizers (`\label{lem:psi-reg}`,
`\label{app:proofs}`)**: non-uniqueness of the inner Dinkelbach minimizer on a compact convex
nonnegative polytope with strictly positive denominator can occur even when `det M(ρ) ≠ 0`. For
`d = 1` with `Σ = b bᵀ + diag(1/2) = I₁` (`b = ![√(1/2)] ≠ 0`), `H = I₁`, `a = 1`, `α = 0`,
`c = 0`, `γ = 1`, `X = polyhedralBox ![1]`, at `ρ = 2` we have `M(2) = -I₁` (nonsingular:
`det M(2) = -1 ≠ 0`), while `N(x) - 2 D(x) = -x² + x - 2` attains its minimum `-2` at both `x = 0`
and `x = 1`. -/
theorem exists_nonsingular_nonunique_dinkelbach_minimizer :
    ∃ (p : AgentParams 1) (ρ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin 1)),
      p.IsRegular ∧ p.sigma.PosDef ∧ (p.dinkelbachMatrix ρ).det ≠ 0 ∧
      p.feasible.Nonempty ∧ IsCompact p.feasible ∧ Convex ℝ p.feasible ∧
      (∀ x ∈ p.feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ x ∈ p.feasible, 0 < p.costDenominator x) ∧
      x₁ ∈ p.feasible ∧ x₂ ∈ p.feasible ∧ x₁ ≠ x₂ ∧
      IsMinOn (p.dinkelbachObjective ρ) p.feasible x₁ ∧
      IsMinOn (p.dinkelbachObjective ρ) p.feasible x₂ := by
  let p : AgentParams 1 :=
    { sigma := oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2]
      costMat := Matrix.diagonal ![1]
      numLin := WithLp.toLp 2 ![1]
      numConst := 0
      denLin := WithLp.toLp 2 ![0]
      denConst := 1
      feasible := polyhedralBox ![1] }
  obtain ⟨hSig_pd, hreg, hSig1, hH1⟩ := oneFactor_unit_agent_props_dink (q := p) rfl rfl
  have hdet : (p.dinkelbachMatrix 2).det ≠ 0 := by
    rw [AgentParams.dinkelbachMatrix_def, hSig1, hH1, Matrix.det_fin_one]
    simp [Matrix.sub_apply, Matrix.smul_apply]
    norm_num
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x _ ↦ by
    have hDeq : p.costDenominator x = (x.ofLp 0) ^ 2 + 1 := by
      rw [AgentParams.costDenominator_apply, hH1, quadForm_one, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_one]
      simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
        Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      ring
    rw [hDeq]; positivity
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0]
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hne : x₁ ≠ x₂ := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h
    simp [x₁, x₂] at h0
  have heval : ∀ x : EuclideanSpace ℝ (Fin 1),
      p.dinkelbachObjective 2 x = -(x.ofLp 0) ^ 2 + x.ofLp 0 - 2 := fun x ↦ by
    rw [AgentParams.dinkelbachObjective_apply, AgentParams.riskNumerator_apply,
      AgentParams.costDenominator_apply, hSig1, hH1, quadForm_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨p, 2, x₁, x₂, hreg, hSig_pd, hdet,
    nonempty_polyhedralBox (fun j ↦ by fin_cases j; norm_num),
    isCompact_polyhedralBox _, convex_polyhedralBox _,
    fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j, hDpos,
    mem_polyhedralBox_iff.mpr ⟨fun j ↦ by fin_cases j; norm_num [x₁],
      fun j ↦ by fin_cases j; norm_num [x₁]⟩,
    mem_polyhedralBox_iff.mpr ⟨fun j ↦ by fin_cases j; norm_num [x₂],
      fun j ↦ by fin_cases j; norm_num [x₂]⟩,
    hne, ?_, ?_⟩
  · intro x hx
    change p.dinkelbachObjective 2 x₁ ≤ p.dinkelbachObjective 2 x
    rw [heval, heval]
    have hx_box := mem_polyhedralBox_iff.mp hx
    have hx1 : x.ofLp 0 ≤ 1 := by simpa using hx_box.2 0
    have h0 : x₁.ofLp 0 = 0 := rfl
    rw [h0]
    nlinarith [hx_box.1 0, hx1]
  · intro x hx
    change p.dinkelbachObjective 2 x₂ ≤ p.dinkelbachObjective 2 x
    rw [heval, heval]
    have hx_box := mem_polyhedralBox_iff.mp hx
    have hx1 : x.ofLp 0 ≤ 1 := by simpa using hx_box.2 0
    have h1 : x₂.ofLp 0 = 1 := rfl
    rw [h1]
    nlinarith [hx_box.1 0, hx1]

end DinkelbachRegularity

/-! ### Global, Superlinear, Quadratic, and R-Linear Rates (`\label{thm:dink-rate}`) -/

section DinkelbachConvergence

variable {d : ℕ} (p : AgentParams d)

/-- Predicate characterizing an exact Dinkelbach sequence `(ρ, x)` generated by HSDI
(`\label{ssec:complexity}`) when every inner subproblem is solved to global optimality
(`\label{thm:dink-rate}(a)`): `x_k ∈ X` minimizes `N(x) - ρ_k D(x)` over `X`, and
`ρ_{k+1} = N(x_k) / D(x_k)`. -/
def IsExactDinkelbachSeq (ρ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k, x k ∈ p.feasible ∧ IsMinOn (p.dinkelbachObjective (ρ k)) p.feasible (x k)) ∧
    (∀ k, ρ (k + 1) = p.efficiency (x k))

/-- Definitional unfolding of `IsExactDinkelbachSeq`. -/
lemma isExactDinkelbachSeq_def (ρ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsExactDinkelbachSeq p ρ x =
      ((∀ k, x k ∈ p.feasible ∧ IsMinOn (p.dinkelbachObjective (ρ k)) p.feasible (x k)) ∧
        (∀ k, ρ (k + 1) = p.efficiency (x k))) := rfl

/-- **Newton-step identity (`\label{thm:dink-rate}(a)`)**: along any exact Dinkelbach sequence
with positive denominator, the update satisfies
`ρ_{k+1} = ρ_k - ψ(ρ_k) / (-D(x_k)) = ρ_k + ψ(ρ_k) / D(x_k)`. -/
theorem dinkelbach_newton_update_eq {ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsExactDinkelbachSeq p ρ x) (k : ℕ) (hD : p.costDenominator (x k) ≠ 0) :
    ρ (k + 1) = ρ k - dinkelbachValue p (ρ k) / (-p.costDenominator (x k)) := by
  rw [hseq.2 k, AgentParams.efficiency_apply,
    dinkelbachValue_eq_of_isMinOn p (hseq.1 k).1 (hseq.1 k).2,
    AgentParams.dinkelbachObjective_apply]
  field_simp [hD]
  ring

/-- **Global monotone convergence (`\label{thm:dink-rate}(a)`)**:
if `p.feasible` is compact and nonempty, `0 < γMin ≤ D(x)` on `p.feasible`, `ψ(ρ⋆) = 0`, and
`(ρ, x)` is an exact Dinkelbach sequence with `ρ⋆ ≤ ρ_0`, then:
1. `ρ⋆ ≤ ρ k` for all `k`;
2. `ρ (k + 1) ≤ ρ k` for all `k` (`Antitone ρ`, monotone decreasing);
3. `Tendsto ρ atTop (𝓝 ρ⋆)`. -/
theorem dinkelbach_global_monotone_convergence (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) {ρStar : ℝ}
    (hroot : dinkelbachValue p ρStar = 0)
    {ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsExactDinkelbachSeq p ρ x) (hinit : ρStar ≤ ρ 0) :
    (∀ k, ρStar ≤ ρ k) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 ρStar) := by
  have hDpos : ∀ y ∈ p.feasible, 0 < p.costDenominator y := fun y hy ↦
    lt_of_lt_of_le hγ (hlo y hy)
  have hge_star : ∀ y ∈ p.feasible, ρStar ≤ p.efficiency y := fun y hy ↦ by
    have hψ : dinkelbachValue p ρStar ≤ p.dinkelbachObjective ρStar y :=
      dinkelbachValue_le_of_mem p hcomp hy
    rw [hroot, AgentParams.dinkelbachObjective_apply] at hψ
    rw [AgentParams.efficiency_apply, le_div_iff₀ (hDpos y hy)]
    linarith
  have hbound_star : ∀ k, ρStar ≤ ρ k := fun k ↦ by
    cases k with
    | zero => exact hinit
    | succ m =>
      rw [hseq.2 m]
      exact hge_star (x m) (hseq.1 m).1
  have hstep_le : ∀ k, ρ (k + 1) ≤ ρ k := fun k ↦ by
    have hψ_nonpos : dinkelbachValue p (ρ k) ≤ 0 := by
      rw [← hroot]
      exact (strictAnti_dinkelbachValue p hcomp hne hγ hlo).antitone (hbound_star k)
    rw [dinkelbach_newton_update_eq p hseq k (hDpos (x k) (hseq.1 k).1).ne']
    have hdiv : dinkelbachValue p (ρ k) / p.costDenominator (x k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hψ_nonpos (hDpos (x k) (hseq.1 k).1).le
    rw [div_neg, sub_neg_eq_add]
    linarith
  have hanti : Antitone ρ := antitone_nat_of_succ_le hstep_le
  have hbdd : BddBelow (Set.range ρ) := ⟨ρStar, by rintro _ ⟨k, rfl⟩; exact hbound_star k⟩
  obtain ⟨L, hL⟩ : ∃ L, Tendsto ρ atTop (𝓝 L) := ⟨⨅ k, ρ k, tendsto_atTop_ciInf hanti hbdd⟩
  obtain ⟨DMax, hDMax⟩ := (hcomp.image p.continuous_costDenominator).bddAbove
  obtain ⟨Llip, hLlip⟩ :=
    exists_lipschitzWith_dinkelbachValue p hcomp hne fun y hy ↦ (hDpos y hy).le
  have hψ_lim : Tendsto (fun k ↦ dinkelbachValue p (ρ k)) atTop (𝓝 (dinkelbachValue p L)) :=
    hLlip.continuous.continuousAt.tendsto.comp hL
  have hdiff_lim : Tendsto (fun k ↦ ρ (k + 1) - ρ k) atTop (𝓝 0) := by
    simpa [sub_self] using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have hψ_zero : dinkelbachValue p L = 0 := by
    have hL_ge : ρStar ≤ L := ge_of_tendsto' hL hbound_star
    have hψL_nonpos : dinkelbachValue p L ≤ 0 := by
      rw [← hroot]
      exact (strictAnti_dinkelbachValue p hcomp hne hγ hlo).antitone hL_ge
    have hψL_nonneg : 0 ≤ dinkelbachValue p L := by
      have hle_k : ∀ k, DMax * (ρ (k + 1) - ρ k) ≤ dinkelbachValue p (ρ k) := fun k ↦ by
        have hnewt := dinkelbach_newton_update_eq p hseq k (hDpos (x k) (hseq.1 k).1).ne'
        rw [div_neg, sub_neg_eq_add] at hnewt
        have hψ_nonpos : dinkelbachValue p (ρ k) ≤ 0 := by
          rw [← hroot]
          exact (strictAnti_dinkelbachValue p hcomp hne hγ hlo).antitone (hbound_star k)
        have hdiff_eq : ρ (k + 1) - ρ k = dinkelbachValue p (ρ k) / p.costDenominator (x k) := by
          linarith
        rw [hdiff_eq]
        have hDk_pos : 0 < p.costDenominator (x k) := hDpos (x k) (hseq.1 k).1
        have hDk_le : p.costDenominator (x k) ≤ DMax := hDMax ⟨x k, (hseq.1 k).1, rfl⟩
        have hmul_le : DMax * dinkelbachValue p (ρ k) ≤
            p.costDenominator (x k) * dinkelbachValue p (ρ k) :=
          mul_le_mul_of_nonpos_right hDk_le hψ_nonpos
        calc DMax * (dinkelbachValue p (ρ k) / p.costDenominator (x k))
            = (DMax * dinkelbachValue p (ρ k)) / p.costDenominator (x k) := by ring
          _ ≤ (p.costDenominator (x k) * dinkelbachValue p (ρ k)) / p.costDenominator (x k) :=
              div_le_div_of_nonneg_right hmul_le hDk_pos.le
          _ = dinkelbachValue p (ρ k) := by field_simp [hDk_pos.ne']
      have hlim_lhs : Tendsto (fun k ↦ DMax * (ρ (k + 1) - ρ k)) atTop (𝓝 0) := by
        simpa [mul_zero] using tendsto_const_nhds.mul hdiff_lim
      exact le_of_tendsto_of_tendsto hlim_lhs hψ_lim (Eventually.of_forall hle_k)
    exact le_antisymm hψL_nonpos hψL_nonneg
  have hLeq : L = ρStar :=
    (strictAnti_dinkelbachValue p hcomp hne hγ hlo).injective (hψ_zero.trans hroot.symm)
  exact ⟨hbound_star, hanti, hLeq ▸ hL⟩

/-- **Exact SOCP relaxation along the Dinkelbach loop (`\label{cor:exact-regime}` combined with
`\label{thm:socp-exact}(a)` and `\label{thm:dink-rate}(a)`)**: along any exact Dinkelbach
sequence `(ρ, x)` with `ρ⋆ ≤ ρ 0` and `∀ j, ρ 0 ≤ D.eigenvalues j`, every iterate `ρ k`
remains in the exact regime `ρ k ≤ D.eigenvalues j`, so every optimal solution of the SOCP
relaxation `socpFeasibleSet p D` recovers the exact Dinkelbach minimum `dinkelbachValue p (ρ k)`
and converges monotonically to `ρ⋆`. -/
theorem dinkelbach_exact_along_socp_exact (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) {ρStar : ℝ}
    (hroot : dinkelbachValue p ρStar = 0)
    {ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsExactDinkelbachSeq p ρ x) (hinit : ρStar ≤ ρ 0)
    (D : CholeskySpectralDiag d p.sigma p.costMat) (hD_init : ∀ j : Fin d, ρ 0 ≤ D.eigenvalues j) :
    (∀ k, ρStar ≤ ρ k) ∧ Antitone ρ ∧ Tendsto ρ atTop (𝓝 ρStar) ∧
      (∀ (k : ℕ) (j : Fin d), ρ k ≤ D.eigenvalues j) ∧
      (∀ k (yzStar : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ)),
        yzStar ∈ socpFeasibleSet p D →
        IsMinOn (socpRelaxObjective p D (ρ k)) (socpFeasibleSet p D) yzStar →
        D.toOrig yzStar.1 ∈ p.feasible ∧
          IsMinOn (p.dinkelbachObjective (ρ k)) p.feasible (D.toOrig yzStar.1) ∧
          socpRelaxObjective p D (ρ k) yzStar = dinkelbachValue p (ρ k) ∧
          (∀ j : Fin d, ρ k < D.eigenvalues j → yzStar.2 j = (yzStar.1.ofLp j) ^ 2) ∧
          (yzStar.1, fun j ↦ (yzStar.1.ofLp j) ^ 2) ∈ socpFeasibleSet p D ∧
          IsMinOn (socpRelaxObjective p D (ρ k)) (socpFeasibleSet p D)
            (yzStar.1, fun j ↦ (yzStar.1.ofLp j) ^ 2)) := by
  obtain ⟨hge, hanti, hlim⟩ :=
    dinkelbach_global_monotone_convergence p hcomp hne hγ hlo hroot hseq hinit
  have hregime : ∀ (k : ℕ) (j : Fin d), ρ k ≤ D.eigenvalues j := fun k ↦
    socp_exact_along_dinkelbach_of_init_le p D hanti hD_init k
  refine ⟨hge, hanti, hlim, hregime, fun k yzStar hfeas hmin ↦ ?_⟩
  obtain ⟨hmem, hmin_dink, heq_obj, htight, htight_feas, htight_min⟩ :=
    socp_relaxation_exact_of_ge p D (hregime k) hfeas hmin
  refine ⟨hmem, hmin_dink, ?_, htight, htight_feas, htight_min⟩
  rw [heq_obj, dinkelbachValue_eq_of_isMinOn p hmem hmin_dink]

/-- **`Q`-superlinear convergence (`\label{thm:dink-rate}(b)`, first clause)**:
under the hypotheses of `\label{thm:dink-rate}(a)` alone (without requiring uniqueness of the
minimizer at `ρ⋆`), the exact Dinkelbach sequence satisfies
`(ρ (k + 1) - ρ⋆) / (ρ k - ρ⋆) → 0`. -/
theorem dinkelbach_q_superlinear_convergence (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) {ρStar : ℝ}
    (hroot : dinkelbachValue p ρStar = 0)
    {ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsExactDinkelbachSeq p ρ x) (hinit : ρStar ≤ ρ 0) :
    Tendsto (fun k ↦ (ρ (k + 1) - ρStar) / (ρ k - ρStar)) atTop (𝓝 0) := by
  obtain ⟨hge, _, hlim⟩ :=
    dinkelbach_global_monotone_convergence p hcomp hne hγ hlo hroot hseq hinit
  have hDpos : ∀ y ∈ p.feasible, 0 < p.costDenominator y := fun y hy ↦
    lt_of_lt_of_le hγ (hlo y hy)
  let Xstar : Set (EuclideanSpace ℝ (Fin d)) :=
    {y ∈ p.feasible | p.dinkelbachObjective ρStar y = 0}
  have hXstar_comp : IsCompact Xstar :=
    hcomp.inter_right (isClosed_eq (p.continuous_dinkelbachObjective ρStar) continuous_const)
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := exists_dinkelbach_minimizer p hcomp hne ρStar
  have hy₀_zero : p.dinkelbachObjective ρStar y₀ = 0 := by
    rw [← dinkelbachValue_eq_of_isMinOn p hy₀_mem hy₀_min, hroot]
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ :=
    hXstar_comp.exists_isMaxOn ⟨y₀, hy₀_mem, hy₀_zero⟩ p.continuous_costDenominator.continuousOn
  set Dstar : ℝ := p.costDenominator yStar
  obtain ⟨Llip, hLlip⟩ :=
    exists_lipschitzWith_dinkelbachValue p hcomp hne fun y hy ↦ (hDpos y hy).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hγε : 0 < γMin * ε := mul_pos hγ hε
  have hev : ∃ N : ℕ, ∀ k ≥ N, p.costDenominator (x k) - Dstar < γMin * ε := by
    by_contra hnot
    push Not at hnot
    choose sub hsub_ge hsub_D using hnot
    have hsub_atTop : Tendsto sub atTop atTop := tendsto_atTop_mono hsub_ge tendsto_id
    obtain ⟨xLim, hxLim_mem, φ, hφ_mono, hxLim_tendsto⟩ :=
      hcomp.tendsto_subseq (fun m ↦ (hseq.1 (sub m)).1)
    have hρ_sub : Tendsto (fun m ↦ ρ (sub (φ m))) atTop (𝓝 ρStar) :=
      hlim.comp (hsub_atTop.comp hφ_mono.tendsto_atTop)
    have hobj_lim1 :
        Tendsto (fun m ↦ p.dinkelbachObjective (ρ (sub (φ m))) (x (sub (φ m))))
          atTop (𝓝 (p.dinkelbachObjective ρStar xLim)) := by
      simp only [AgentParams.dinkelbachObjective_apply]
      exact (p.continuous_riskNumerator.continuousAt.tendsto.comp hxLim_tendsto).sub
        (hρ_sub.mul (p.continuous_costDenominator.continuousAt.tendsto.comp hxLim_tendsto))
    have hobj_lim2 :
        Tendsto (fun m ↦ p.dinkelbachObjective (ρ (sub (φ m))) (x (sub (φ m))))
          atTop (𝓝 0) := by
      have heq : (fun m ↦ p.dinkelbachObjective (ρ (sub (φ m))) (x (sub (φ m)))) =
          fun m ↦ dinkelbachValue p (ρ (sub (φ m))) := funext fun m ↦
        (dinkelbachValue_eq_of_isMinOn p (hseq.1 (sub (φ m))).1 (hseq.1 (sub (φ m))).2).symm
      rw [heq, ← hroot]
      exact hLlip.continuous.continuousAt.tendsto.comp hρ_sub
    have hxLim_zero : p.dinkelbachObjective ρStar xLim = 0 :=
      tendsto_nhds_unique hobj_lim1 hobj_lim2
    have hxLim_le : p.costDenominator xLim ≤ Dstar := hyStar_max ⟨hxLim_mem, hxLim_zero⟩
    have hD_lim : Tendsto (fun m ↦ p.costDenominator (x (sub (φ m))) - Dstar)
        atTop (𝓝 (p.costDenominator xLim - Dstar)) :=
      (p.continuous_costDenominator.continuousAt.tendsto.comp hxLim_tendsto).sub tendsto_const_nhds
    have hge_lim : γMin * ε ≤ p.costDenominator xLim - Dstar :=
      ge_of_tendsto' hD_lim fun m ↦ hsub_D (φ m)
    linarith
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_cases hterm : ρ k = ρStar
  · simp [hterm, hε]
  · have hgt : ρStar < ρ k := lt_of_le_of_ne (hge k) (Ne.symm hterm)
    have hsub_pos : 0 < ρ k - ρStar := sub_pos.mpr hgt
    have hDk_ge : γMin ≤ p.costDenominator (x k) := hlo (x k) (hseq.1 k).1
    have hDk_pos : 0 < p.costDenominator (x k) := lt_of_lt_of_le hγ hDk_ge
    have hnewt := dinkelbach_newton_update_eq p hseq k hDk_pos.ne'
    rw [div_neg, sub_neg_eq_add] at hnewt
    have hψ_le : dinkelbachValue p (ρ k) ≤ -(ρ k - ρStar) * Dstar := by
      rw [dinkelbachValue_eq_of_isMinOn p (hseq.1 k).1 (hseq.1 k).2]
      have hmin_y : p.dinkelbachObjective (ρ k) (x k) ≤ p.dinkelbachObjective (ρ k) yStar :=
        (hseq.1 k).2 hyStar_mem.1
      have hy_eq : p.dinkelbachObjective (ρ k) yStar = -(ρ k - ρStar) * Dstar := by
        have h0 := hyStar_mem.2
        simp only [AgentParams.dinkelbachObjective_apply, Dstar] at h0 ⊢
        linarith
      linarith
    have hprod_le : p.costDenominator (x k) * (ρ (k + 1) - ρStar) ≤
        (p.costDenominator (x k) - Dstar) * (ρ k - ρStar) := by
      have hident : p.costDenominator (x k) * (ρ (k + 1) - ρStar) =
          p.costDenominator (x k) * (ρ k - ρStar) + dinkelbachValue p (ρ k) := by
        rw [hnewt]; field_simp [hDk_pos.ne']; ring
      linarith
    have hnext_nn : 0 ≤ ρ (k + 1) - ρStar := sub_nonneg.mpr (hge (k + 1))
    have hratio_nn : 0 ≤ (ρ (k + 1) - ρStar) / (ρ k - ρStar) :=
      div_nonneg hnext_nn hsub_pos.le
    have hdiff_nn : 0 ≤ p.costDenominator (x k) - Dstar := by
      have hnn : 0 ≤ p.costDenominator (x k) * (ρ (k + 1) - ρStar) :=
        mul_nonneg hDk_pos.le hnext_nn
      nlinarith
    have hratio_le : (ρ (k + 1) - ρStar) / (ρ k - ρStar) ≤
        (p.costDenominator (x k) - Dstar) / γMin := by
      have h1 : (ρ (k + 1) - ρStar) / (ρ k - ρStar) ≤
          (p.costDenominator (x k) - Dstar) / p.costDenominator (x k) := by
        rw [div_le_div_iff₀ hsub_pos hDk_pos]
        linarith
      exact h1.trans (div_le_div_of_nonneg_left hdiff_nn hγ hDk_ge)
    rw [abs_of_nonneg hratio_nn]
    calc (ρ (k + 1) - ρStar) / (ρ k - ρStar)
        ≤ (p.costDenominator (x k) - Dstar) / γMin := hratio_le
      _ < (γMin * ε) / γMin := div_lt_div_of_pos_right (hN k hk) hγ
      _ = ε := by field_simp [hγ.ne']

/-- **Linear contraction bound along an exact Dinkelbach sequence (`\label{thm:dink-rate}(b)`,
`\label{prop:complexity}`)**: under the hypotheses of `\label{thm:dink-rate}(a)`, for any target
contraction rate `q ∈ (0, 1)` there exists `e₀ > 0` such that `|ρ k - ρ⋆| ≤ q ^ k * e₀` for
every `k : ℕ`. -/
theorem dinkelbach_exact_linear_contraction (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) {ρStar : ℝ}
    (hroot : dinkelbachValue p ρStar = 0)
    {ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsExactDinkelbachSeq p ρ x) (hinit : ρStar ≤ ρ 0)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ e₀ > 0, ∀ k : ℕ, |ρ k - ρStar| ≤ q ^ k * e₀ := by
  obtain ⟨hge, hanti, _⟩ :=
    dinkelbach_global_monotone_convergence p hcomp hne hγ hlo hroot hseq hinit
  have hqsup := dinkelbach_q_superlinear_convergence p hcomp hne hγ hlo hroot hseq hinit
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hqsup q hq0
  have hstep : ∀ k ≥ N, ρ (k + 1) - ρStar ≤ q * (ρ k - ρStar) := fun k hk ↦ by
    by_cases hterm : ρ k = ρStar
    · have hle1 : ρ (k + 1) ≤ ρStar := hterm ▸ hanti (Nat.le_succ k)
      have heq1 : ρ (k + 1) = ρStar := le_antisymm hle1 (hge (k + 1))
      rw [hterm, heq1]; simp
    · have hsub_pos : 0 < ρ k - ρStar := sub_pos.mpr (lt_of_le_of_ne (hge k) (Ne.symm hterm))
      have hnext_nn : 0 ≤ ρ (k + 1) - ρStar := sub_nonneg.mpr (hge (k + 1))
      have hdist := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnext_nn hsub_pos.le)] at hdist
      exact ((div_lt_iff₀ hsub_pos).mp hdist).le
  set e₀ : ℝ := max 1 ((ρ 0 - ρStar) / q ^ N)
  have he₀_pos : 0 < e₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hqN_pos : 0 < q ^ N := pow_pos hq0 N
  have hpre : ∀ k ≤ N, ρ k - ρStar ≤ q ^ k * e₀ := fun k hk ↦ by
    have h1 : ρ k - ρStar ≤ ρ 0 - ρStar := sub_le_sub_right (hanti (Nat.zero_le k)) ρStar
    have h2 : ρ 0 - ρStar = q ^ N * ((ρ 0 - ρStar) / q ^ N) := by field_simp [hqN_pos.ne']
    have h3 : q ^ N * ((ρ 0 - ρStar) / q ^ N) ≤ q ^ N * e₀ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hqN_pos.le
    have h4 : q ^ N ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le hk
    have h5 : q ^ N * e₀ ≤ q ^ k * e₀ := mul_le_mul_of_nonneg_right h4 he₀_pos.le
    linarith
  have hpost : ∀ m : ℕ, ρ (N + m) - ρStar ≤ q ^ (N + m) * e₀ := fun m ↦ by
    induction m with
    | zero => simpa using hpre N le_rfl
    | succ m ih =>
      rw [← add_assoc]
      calc ρ (N + m + 1) - ρStar ≤ q * (ρ (N + m) - ρStar) := hstep (N + m) (Nat.le_add_right N m)
        _ ≤ q * (q ^ (N + m) * e₀) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (N + m + 1) * e₀ := by rw [pow_succ']; ring
  refine ⟨e₀, he₀_pos, fun k ↦ ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (hge k))]
  rcases le_or_gt k N with hk | hk
  · exact hpre k hk
  · rw [← Nat.add_sub_of_le hk.le]; exact hpost (k - N)

/-- **`Q`-quadratic one-step bound (`\label{thm:dink-rate}(b)`)**:
if `ψ` is differentiable on `[ρ⋆, ρ_k]` with derivative `ψ'` that is `ℓ`-Lipschitz on
`[ρ⋆, ρ_k]` and `ψ'(ρ_k) = -D(x_k) ≤ -γMin < 0`, then the exact Dinkelbach update satisfies
`0 ≤ ρ_{k+1} - ρ⋆ ≤ (ℓ / (2 * γMin)) * (ρ_k - ρ⋆)²`. -/
theorem dinkelbach_q_quadratic_bound (hcomp : IsCompact p.feasible)
    {γMin ℓ : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) {ρStar : ℝ}
    (hroot : dinkelbachValue p ρStar = 0)
    {ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsExactDinkelbachSeq p ρ x) {k : ℕ} (hge : ρStar ≤ ρ k)
    {ψ' : ℝ → ℝ}
    (hderiv : ∀ r ∈ Set.Icc ρStar (ρ k), HasDerivAt (dinkelbachValue p) (ψ' r) r)
    (hderiv_k : ψ' (ρ k) = -p.costDenominator (x k))
    (hlip : ∀ r₁ ∈ Set.Icc ρStar (ρ k), ∀ r₂ ∈ Set.Icc ρStar (ρ k),
      |ψ' r₁ - ψ' r₂| ≤ ℓ * |r₁ - r₂|) :
    0 ≤ ρ (k + 1) - ρStar ∧
      ρ (k + 1) - ρStar ≤ (ℓ / (2 * γMin)) * (ρ k - ρStar) ^ 2 := by
  have hDpos : ∀ y ∈ p.feasible, 0 < p.costDenominator y := fun y hy ↦
    lt_of_lt_of_le hγ (hlo y hy)
  have hDk_ge : γMin ≤ p.costDenominator (x k) := hlo (x k) (hseq.1 k).1
  have hDk_pos : 0 < p.costDenominator (x k) := hDpos (x k) (hseq.1 k).1
  have hge_next : ρStar ≤ ρ (k + 1) := by
    rw [hseq.2 k, AgentParams.efficiency_apply, le_div_iff₀ hDk_pos]
    have hψ := dinkelbachValue_le_of_mem p hcomp (hseq.1 k).1 (ρ := ρStar)
    rw [hroot, AgentParams.dinkelbachObjective_apply] at hψ
    linarith
  refine ⟨sub_nonneg.mpr hge_next, ?_⟩
  let g : ℝ → ℝ := fun t ↦
    (ℓ / 2) * (ρ k - t) ^ 2 -
      (dinkelbachValue p (ρ k) + ψ' (ρ k) * (t - ρ k) - dinkelbachValue p t)
  have hg_deriv : ∀ t ∈ Set.Icc ρStar (ρ k),
      HasDerivAt g (-ℓ * (ρ k - t) - ψ' (ρ k) + ψ' t) t := fun t ht ↦ by
    have ha1 : HasDerivAt (fun s : ℝ ↦ ρ k - s) (0 - 1) t :=
      (hasDerivAt_const t (ρ k)).sub (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun s : ℝ ↦ (ℓ / 2) * ((ρ k - s) * (ρ k - s))) (-ℓ * (ρ k - t)) t := by
      have hmul := (ha1.mul ha1).const_mul (ℓ / 2)
      convert hmul using 1
      ring
    have h1' : HasDerivAt (fun s : ℝ ↦ (ℓ / 2) * (ρ k - s) ^ 2) (-ℓ * (ρ k - t)) t := by
      simpa only [sq] using h1
    have ha2 : HasDerivAt (fun s : ℝ ↦ s - ρ k) (1 - 0) t :=
      (hasDerivAt_id' t).sub (hasDerivAt_const t (ρ k))
    have h2 : HasDerivAt (fun s : ℝ ↦ dinkelbachValue p (ρ k) + ψ' (ρ k) * (s - ρ k))
        (0 + ψ' (ρ k) * (1 - 0)) t :=
      (hasDerivAt_const t (dinkelbachValue p (ρ k))).add (ha2.const_mul (ψ' (ρ k)))
    have h3 := h1'.sub (h2.sub (hderiv t ht))
    convert h3 using 1
    ring
  have hg_nonpos : ∀ t ∈ Set.Icc ρStar (ρ k), -ℓ * (ρ k - t) - ψ' (ρ k) + ψ' t ≤ 0 :=
    fun t ht ↦ by
      have hlip_t := hlip t ht (ρ k) ⟨hge, le_rfl⟩
      rw [abs_sub_comm t (ρ k), abs_of_nonneg (sub_nonneg.mpr ht.2)] at hlip_t
      have hle := (abs_le.mp hlip_t).2
      linarith
  have hg_anti : AntitoneOn g (Set.Icc ρStar (ρ k)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hg_deriv t (interior_subset ht)).deriv]
    exact hg_nonpos t (interior_subset ht)
  have hg0 : g (ρ k) ≤ g ρStar := hg_anti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
  have hg_at_k : g (ρ k) = 0 := by simp [g]
  have herr_bound :
      dinkelbachValue p (ρ k) + ψ' (ρ k) * (ρStar - ρ k) ≤ (ℓ / 2) * (ρ k - ρStar) ^ 2 := by
    have : 0 ≤ g ρStar := hg_at_k ▸ hg0
    dsimp [g] at this
    rw [hroot] at this
    linarith
  have hnewt := dinkelbach_newton_update_eq p hseq k hDk_pos.ne'
  rw [div_neg, sub_neg_eq_add] at hnewt
  have hmul_eq : p.costDenominator (x k) * (ρ (k + 1) - ρStar) =
      dinkelbachValue p (ρ k) + ψ' (ρ k) * (ρStar - ρ k) := by
    rw [hnewt, hderiv_k]
    field_simp [hDk_pos.ne']
    ring
  have hle_prod : p.costDenominator (x k) * (ρ (k + 1) - ρStar) ≤ (ℓ / 2) * (ρ k - ρStar) ^ 2 :=
    hmul_eq ▸ herr_bound
  have hle_γ : γMin * (ρ (k + 1) - ρStar) ≤ (ℓ / 2) * (ρ k - ρStar) ^ 2 :=
    (mul_le_mul_of_nonneg_right hDk_ge (sub_nonneg.mpr hge_next)).trans hle_prod
  calc ρ (k + 1) - ρStar
      = (γMin * (ρ (k + 1) - ρStar)) / γMin := by field_simp [hγ.ne']
    _ ≤ ((ℓ / 2) * (ρ k - ρStar) ^ 2) / γMin := div_le_div_of_nonneg_right hle_γ hγ.le
    _ = (ℓ / (2 * γMin)) * (ρ k - ρStar) ^ 2 := by ring

/-- **Full-sequence `Q`-quadratic convergence (`\label{thm:dink-rate}(b)`, second clause)**:
if under the hypotheses of `\label{thm:dink-rate}(a)` the inner minimizer is locally unique near
`ρ⋆` and `deriv (dinkelbachValue p)` is locally Lipschitz near `ρ⋆`, then there exists `C > 0`
such that `0 ≤ ρ (k + 1) - ρ⋆ ≤ C * (ρ k - ρ⋆)²` for every `k : ℕ`. -/
theorem dinkelbach_q_quadratic_convergence (hcomp : IsCompact p.feasible)
    (hne : p.feasible.Nonempty) {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) {ρStar : ℝ}
    (hroot : dinkelbachValue p ρStar = 0)
    {ρ : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsExactDinkelbachSeq p ρ x) (hinit : ρStar ≤ ρ 0)
    (huniq_loc : ∃ δ > 0, ∀ r ∈ Metric.ball ρStar δ,
      ∃! y, y ∈ p.feasible ∧ IsMinOn (p.dinkelbachObjective r) p.feasible y)
    (hlip_loc : ∃ δ' > 0, ∃ ℓ ≥ 0,
      ∀ r₁ ∈ Metric.ball ρStar δ', ∀ r₂ ∈ Metric.ball ρStar δ',
        |deriv (dinkelbachValue p) r₁ - deriv (dinkelbachValue p) r₂| ≤ ℓ * |r₁ - r₂|) :
    ∃ C > 0, ∀ k : ℕ, 0 ≤ ρ (k + 1) - ρStar ∧ ρ (k + 1) - ρStar ≤ C * (ρ k - ρStar) ^ 2 := by
  obtain ⟨hge, hanti, hlim⟩ :=
    dinkelbach_global_monotone_convergence p hcomp hne hγ hlo hroot hseq hinit
  obtain ⟨δ, hδ, huniq⟩ := huniq_loc
  obtain ⟨δ', hδ', ℓ, _, hlip⟩ := hlip_loc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (min δ δ') (lt_min hδ hδ')
  let ratio : ℕ → ℝ := fun j ↦ (ρ (j + 1) - ρStar) / (ρ j - ρStar) ^ 2
  let C_pre : ℝ := ∑ j ∈ Finset.range N, ratio j
  let C : ℝ := max 1 (max (ℓ / (2 * γMin)) C_pre)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun k ↦ ⟨sub_nonneg.mpr (hge (k + 1)), ?_⟩⟩
  by_cases hk : N ≤ k
  · have hk_dist : dist (ρ k) ρStar < min δ δ' := hN k hk
    have hmem_balls : ∀ r ∈ Set.Icc ρStar (ρ k),
        r ∈ Metric.ball ρStar δ ∧ r ∈ Metric.ball ρStar δ' := fun r hr ↦ by
      have hr_dist : dist r ρStar ≤ dist (ρ k) ρStar := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1),
          abs_of_nonneg (sub_nonneg.mpr (hge k))]
        exact sub_le_sub_right hr.2 ρStar
      exact ⟨Metric.mem_ball.mpr (hr_dist.trans_lt (hk_dist.trans_le (min_le_left _ _))),
        Metric.mem_ball.mpr (hr_dist.trans_lt (hk_dist.trans_le (min_le_right _ _)))⟩
    have hderiv_Icc : ∀ r ∈ Set.Icc ρStar (ρ k),
        HasDerivAt (dinkelbachValue p) (deriv (dinkelbachValue p) r) r := fun r hr ↦ by
      obtain ⟨y₀, ⟨hy₀_mem, hy₀_min⟩, hy₀_uniq⟩ := huniq r (hmem_balls r hr).1
      have hd := hasDerivAt_dinkelbachValue_of_unique_minimizer p hcomp hy₀_mem hy₀_min
        fun y hy hmy ↦ hy₀_uniq y ⟨hy, hmy⟩
      exact hd.deriv.symm ▸ hd
    have hderiv_k : deriv (dinkelbachValue p) (ρ k) = -p.costDenominator (x k) := by
      have hk_ball := (hmem_balls (ρ k) ⟨hge k, le_rfl⟩).1
      obtain ⟨y₀, ⟨hy₀_mem, hy₀_min⟩, hy₀_uniq⟩ := huniq (ρ k) hk_ball
      have hx_eq : x k = y₀ := hy₀_uniq (x k) (hseq.1 k)
      have hd := hasDerivAt_dinkelbachValue_of_unique_minimizer p hcomp hy₀_mem hy₀_min
        fun y hy hmy ↦ hy₀_uniq y ⟨hy, hmy⟩
      rw [hx_eq, hd.deriv]
    have hquad := (dinkelbach_q_quadratic_bound p hcomp hγ hlo hroot hseq (hge k) hderiv_Icc
      hderiv_k fun r₁ hr₁ r₂ hr₂ ↦
        hlip r₁ (hmem_balls r₁ hr₁).2 r₂ (hmem_balls r₂ hr₂).2).2
    have hC_ge : ℓ / (2 * γMin) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact hquad.trans (mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _))
  · have hk_lt : k < N := Nat.lt_of_not_ge hk
    by_cases hterm : ρ k = ρStar
    · have hle_next : ρ (k + 1) ≤ ρStar := hterm ▸ hanti (Nat.le_succ k)
      have heq_next : ρ (k + 1) = ρStar := le_antisymm hle_next (hge (k + 1))
      simp [hterm, heq_next]
    · have hsq_pos : 0 < (ρ k - ρStar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hterm)
      have hratio_le : ratio k ≤ C_pre :=
        Finset.single_le_sum (f := ratio)
          (fun j _ ↦ div_nonneg (sub_nonneg.mpr (hge (j + 1))) (sq_nonneg _))
          (Finset.mem_range.mpr hk_lt)
      have hC_ge : C_pre ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      have h1 : (ρ (k + 1) - ρStar) / (ρ k - ρStar) ^ 2 ≤ C := hratio_le.trans hC_ge
      exact (div_le_iff₀ hsq_pos).mp h1

/-- Predicate for the inexact-Newton Dinkelbach iteration analyzed in `\label{thm:dink-rate}(c)`
and `\label{app:proofs}`:
`ψ^R(ρ_k) + ψ'(ρ_k) * (ρ_{k+1} - ρ_k) = 0` with `0 ≤ ψ(ρ_k) - ψ^R(ρ_k) ≤ κ * |ψ(ρ_k)|`. -/
def IsInexactDinkelbachSeq (ψ ψR ψ' : ℝ → ℝ) (κ : ℝ) (ρ : ℕ → ℝ) : Prop :=
  (∀ k, ψR (ρ k) + ψ' (ρ k) * (ρ (k + 1) - ρ k) = 0) ∧
    (∀ k, 0 ≤ ψ (ρ k) - ψR (ρ k) ∧ ψ (ρ k) - ψR (ρ k) ≤ κ * |ψ (ρ k)|)

/-- **`R`-linear convergence under inexact relaxation (`\label{thm:dink-rate}(c)`)**:
let `ψ` have root `ψ(ρ⋆) = 0`, `HasDerivAt ψ dStar ρ⋆` with `dStar ≠ 0`, and
let `ψ'` be continuous at `ρ⋆` with `ψ'(ρ⋆) = dStar`. For any initial iterate `ρ_0` in a
sufficiently small neighborhood of `ρ⋆`, any sequence `(ρ_k)` satisfying `IsInexactDinkelbachSeq`
with `0 ≤ κ < 1` satisfies:
1. `Tendsto ρ atTop (𝓝 ρ⋆)`;
2. for every `ε > 0`, eventually `|ρ_{k+1} - ρ⋆| ≤ (κ + ε) * |ρ_k - ρ⋆|`;
3. `Filter.limsup (fun k ↦ |ρ (k + 1) - ρ⋆| / |ρ k - ρ⋆|) atTop ≤ κ`. -/
theorem inexact_dinkelbach_local_convergence_and_limsup {ψ ψR ψ' : ℝ → ℝ} {ρStar dStar κ : ℝ}
    (hroot : ψ ρStar = 0) (hderiv : HasDerivAt ψ dStar ρStar) (hdStar : dStar ≠ 0)
    (hψ'_cont : ContinuousAt ψ' ρStar) (hψ'_eq : ψ' ρStar = dStar)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    ∃ δ > 0, ∀ ρ : ℕ → ℝ, IsInexactDinkelbachSeq ψ ψR ψ' κ ρ → |ρ 0 - ρStar| < δ →
      (∀ k, |ρ k - ρStar| ≤ ((κ + 1) / 2) ^ k * |ρ 0 - ρStar|) ∧
      Tendsto ρ atTop (𝓝 ρStar) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, |ρ (k + 1) - ρStar| ≤ (κ + ε) * |ρ k - ρStar|) ∧
      Filter.limsup (fun k ↦ |ρ (k + 1) - ρStar| / |ρ k - ρStar|) atTop ≤ κ := by
  have hdabs : 0 < |dStar| := abs_pos.mpr hdStar
  set q : ℝ := (κ + 1) / 2
  have hκq : κ < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hq0 : 0 < q := lt_of_le_of_lt hκ0 hκq
  have hstep_lem : ∀ η > 0, ∃ δ > 0, ∀ r r' : ℝ, |r - ρStar| < δ →
      ψR r + ψ' r * (r' - r) = 0 → |ψ r - ψR r| ≤ κ * |ψ r| →
      |r' - ρStar| ≤ (κ + η) * |r - ρStar| := by
    intro η hη
    set α : ℝ := min (|dStar| / 2) (η * |dStar| / (4 * (2 + 2 * κ) + 1))
    have hα_pos : 0 < α := lt_min (by positivity) (div_pos (mul_pos hη hdabs) (by linarith))
    have hα_half : α ≤ |dStar| / 2 := min_le_left _ _
    have hα_eta : α ≤ η * |dStar| / (4 * (2 + 2 * κ) + 1) := min_le_right _ _
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.eventually_nhds_iff.mp (hderiv.isLittleO.bound hα_pos)
    obtain ⟨δ₂, hδ₂, hδ₂_bound⟩ := Metric.continuousAt_iff.mp hψ'_cont α hα_pos
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r r' hr hstep hforce ↦ ?_⟩
    have hr1 : dist r ρStar < δ₁ := by
      simpa only [Real.dist_eq] using hr.trans_le (min_le_left _ _)
    have hr2 : dist r ρStar < δ₂ := by
      simpa only [Real.dist_eq] using hr.trans_le (min_le_right _ _)
    have hrem : |ψ r - dStar * (r - ρStar)| ≤ α * |r - ρStar| := by
      simpa only [hroot, sub_zero, Real.norm_eq_abs, smul_eq_mul, mul_comm dStar] using
        hδ₁_bound hr1
    have hψ'_diff : |ψ' r - dStar| < α := by
      simpa only [Real.dist_eq, hψ'_eq] using hδ₂_bound hr2
    have hψ'_low : |dStar| - α ≤ |ψ' r| := by
      have htri := abs_sub_abs_le_abs_sub dStar (ψ' r)
      rw [abs_sub_comm] at htri; linarith
    have hden_pos : 0 < |dStar| - α := by linarith
    have hψ'_abs_pos : 0 < |ψ' r| := lt_of_lt_of_le hden_pos hψ'_low
    have hψ_bound : |ψ r| ≤ (|dStar| + α) * |r - ρStar| := by
      calc |ψ r| = |dStar * (r - ρStar) + (ψ r - dStar * (r - ρStar))| := by ring_nf
        _ ≤ |dStar * (r - ρStar)| + |ψ r - dStar * (r - ρStar)| := abs_add_le _ _
        _ = |dStar| * |r - ρStar| + |ψ r - dStar * (r - ρStar)| := by rw [abs_mul]
        _ ≤ (|dStar| + α) * |r - ρStar| := by linarith
    have hident : ψ' r * (r' - ρStar) =
        (ψ' r - dStar) * (r - ρStar) - (ψ r - dStar * (r - ρStar)) + (ψ r - ψR r) := by linarith
    have hnum_bound : |ψ' r * (r' - ρStar)| ≤ (2 * α + κ * (|dStar| + α)) * |r - ρStar| := by
      rw [hident]
      have h1 : |(ψ' r - dStar) * (r - ρStar)| ≤ α * |r - ρStar| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hψ'_diff.le (abs_nonneg _)
      have h2 : |ψ r - ψR r| ≤ κ * (|dStar| + α) * |r - ρStar| :=
        hforce.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hψ_bound hκ0)
      calc |(ψ' r - dStar) * (r - ρStar) - (ψ r - dStar * (r - ρStar)) + (ψ r - ψR r)|
          ≤ |(ψ' r - dStar) * (r - ρStar) - (ψ r - dStar * (r - ρStar))| + |ψ r - ψR r| :=
            abs_add_le _ _
        _ ≤ |(ψ' r - dStar) * (r - ρStar)| + |ψ r - dStar * (r - ρStar)| + |ψ r - ψR r| := by
            gcongr; exact abs_sub _ _
        _ ≤ (2 * α + κ * (|dStar| + α)) * |r - ρStar| := by linarith
    have hcoef_le : (2 * α + κ * (|dStar| + α)) / (|dStar| - α) ≤ κ + η := by
      rw [div_le_iff₀ hden_pos]
      have hden_ge : |dStar| / 2 ≤ |dStar| - α := by linarith
      have h1 : α * (2 + 2 * κ) ≤ η * (|dStar| / 2) := by
        have hpos_d : 0 < 4 * (2 + 2 * κ) + 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hα_eta (by linarith : 0 ≤ 2 + 2 * κ)
        have h2 : (η * |dStar| / (4 * (2 + 2 * κ) + 1)) * (2 + 2 * κ) ≤ η * (|dStar| / 2) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos_d]
          nlinarith [mul_pos hη hdabs]
        exact hmul.trans h2
      nlinarith [mul_le_mul_of_nonneg_left hden_ge hη.le]
    rw [abs_mul] at hnum_bound
    have hdiv : |r' - ρStar| ≤ ((2 * α + κ * (|dStar| + α)) / |ψ' r|) * |r - ρStar| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hψ'_abs_pos, mul_comm]; exact hnum_bound
    have hmono : (2 * α + κ * (|dStar| + α)) / |ψ' r| ≤
        (2 * α + κ * (|dStar| + α)) / (|dStar| - α) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos hψ'_low
    exact hdiv.trans (mul_le_mul_of_nonneg_right (hmono.trans hcoef_le) (abs_nonneg _))
  obtain ⟨δ, hδ, hδ_step⟩ := hstep_lem (q - κ) (sub_pos.mpr hκq)
  refine ⟨δ, hδ, fun ρ hseq hinit ↦ ?_⟩
  have hind : ∀ k, |ρ k - ρStar| ≤ q ^ k * |ρ 0 - ρStar| := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_lt : |ρ m - ρStar| < δ := by
        have hqpow : q ^ m ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hle : q ^ m * |ρ 0 - ρStar| ≤ |ρ 0 - ρStar| := by
          simpa using mul_le_mul_of_nonneg_right hqpow (abs_nonneg (ρ 0 - ρStar))
        linarith
      have hforce_m : |ψ (ρ m) - ψR (ρ m)| ≤ κ * |ψ (ρ m)| := by
        rw [abs_of_nonneg (hseq.2 m).1]; exact (hseq.2 m).2
      have hstep_m := hδ_step (ρ m) (ρ (m + 1)) hm_lt (hseq.1 m) hforce_m
      rw [show κ + (q - κ) = q by ring] at hstep_m
      calc |ρ (m + 1) - ρStar| ≤ q * |ρ m - ρStar| := hstep_m
        _ ≤ q * (q ^ m * |ρ 0 - ρStar|) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (m + 1) * |ρ 0 - ρStar| := by rw [pow_succ']; ring
  have hlim : Tendsto ρ atTop (𝓝 ρStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hq_lim : Tendsto (fun k ↦ q ^ k * |ρ 0 - ρStar|) atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const _
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ by simpa [Real.norm_eq_abs] using hind k)
      hq_lim
  have hev_rate : ∀ ε > 0, ∀ᶠ k in atTop, |ρ (k + 1) - ρStar| ≤ (κ + ε) * |ρ k - ρStar| := by
    intro ε hε
    obtain ⟨δ', hδ', hδ'_step⟩ := hstep_lem ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ' hδ'
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hdist : |ρ k - ρStar| < δ' := by simpa only [Real.dist_eq] using hN k hk
    have hforce : |ψ (ρ k) - ψR (ρ k)| ≤ κ * |ψ (ρ k)| := by
      rw [abs_of_nonneg (hseq.2 k).1]; exact (hseq.2 k).2
    exact hδ'_step (ρ k) (ρ (k + 1)) hdist (hseq.1 k) hforce
  refine ⟨hind, hlim, hev_rate, ?_⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ |ρ (k + 1) - ρStar| / |ρ k - ρStar|) :=
    isCoboundedUnder_le_of_le atTop fun _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hle_eps : ∀ ε > 0,
      Filter.limsup (fun k ↦ |ρ (k + 1) - ρStar| / |ρ k - ρStar|) atTop ≤ κ + ε := fun ε hε ↦ by
    refine limsup_le_of_le hcobdd ?_
    filter_upwards [hev_rate ε hε] with k hk
    by_cases h0 : |ρ k - ρStar| = 0
    · rw [h0, div_zero]; linarith
    · exact (div_le_iff₀ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))).mpr hk
  by_contra hgt
  push Not at hgt
  set S := Filter.limsup (fun k ↦ |ρ (k + 1) - ρStar| / |ρ k - ρStar|) atTop
  linarith [hle_eps ((S - κ) / 2) (by linarith)]

/-- **Local `R`-linear contraction on `AgentParams` for inexact Dinkelbach
(`\label{thm:dink-rate}(c)`, `\label{prop:complexity}`)**: when `p.feasible` is nonempty compact
with `0 < γMin ≤ D(x)`, `ψ(ρ⋆) = 0`, and the inner minimizer is locally unique near `ρ⋆`, there
exists `δ > 0` such that every inexact-Newton sequence `(ρ_k)` obeying
`0 ≤ ψ(ρ_k) - ψ^R(ρ_k) ≤ κ |ψ(ρ_k)|` (`0 ≤ κ < 1`) started in `|ρ_0 - ρ⋆| < δ` contracts linearly
at rate `(κ + 1) / 2 ∈ (0, 1)`, converges to `ρ⋆`, and satisfies
`limsup |ρ_{k+1} - ρ⋆| / |ρ_k - ρ⋆| ≤ κ`. -/
theorem dinkelbach_inexact_linear_contraction (hcomp : IsCompact p.feasible)
    {γMin : ℝ} (hγ : 0 < γMin)
    (hlo : ∀ x ∈ p.feasible, γMin ≤ p.costDenominator x) {ρStar : ℝ}
    (hroot : dinkelbachValue p ρStar = 0)
    (huniq_loc : ∃ δ₀ > 0, ∀ r ∈ Metric.ball ρStar δ₀,
      ∃! y, y ∈ p.feasible ∧ IsMinOn (p.dinkelbachObjective r) p.feasible y)
    {ψR : ℝ → ℝ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) :
    ∃ δ > 0, ∀ ρ : ℕ → ℝ,
      IsInexactDinkelbachSeq (dinkelbachValue p) ψR (deriv (dinkelbachValue p)) κ ρ →
      |ρ 0 - ρStar| < δ →
      (∀ k, |ρ k - ρStar| ≤ ((κ + 1) / 2) ^ k * |ρ 0 - ρStar|) ∧
      Tendsto ρ atTop (𝓝 ρStar) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, |ρ (k + 1) - ρStar| ≤ (κ + ε) * |ρ k - ρStar|) ∧
      Filter.limsup (fun k ↦ |ρ (k + 1) - ρStar| / |ρ k - ρStar|) atTop ≤ κ := by
  obtain ⟨δ₀, hδ₀, huniq⟩ := huniq_loc
  obtain ⟨x₀, hx₀_mem, _, hderiv₀, hderiv_eq, hcont⟩ :=
    continuousAt_deriv_dinkelbachValue_of_locally_unique p hcomp hδ₀ huniq
  have hdStar : -p.costDenominator x₀ ≠ 0 := by
    linarith [lt_of_lt_of_le hγ (hlo x₀ hx₀_mem)]
  exact inexact_dinkelbach_local_convergence_and_limsup hroot hderiv₀ hdStar hcont hderiv_eq hκ0 hκ1

/-- **Primal ratio vs. residual inexact-Newton discrepancy (`\label{thm:dink-rate}(c)`)**:
HSDI (`\label{ssec:complexity}`) updates `ρ_{k+1} ← N(T y_k) / D(T y_k)` from an SOCP solution
`(y_k, z_k)`, whereas the proof of `\label{thm:dink-rate}(c)` in `\label{app:proofs}` solves
`ψ^R(ρ_k) + ψ'(ρ_k)(ρ_{k+1} - ρ_k) = 0`. On `d = 1` with `Σ = b bᵀ + diag(1/2) = I₁`
(`b = ![√(1/2)] ≠ 0`), `H = I₁`, `a = 3`, `α = 4`, `c = 0`, `γ = 1`, `X = polyhedralBox ![1]`
(compact convex, `0 < D(x)`), at `ρ = 2` (`λ_0 = 1 < 2`) and box bound `R_T = 1`, `x⋆ = 0` is
the unique exact Dinkelbach minimizer (`ψ(2) = 2`, `ψ'(2) = -1`), while `(y_0, z_0) = (0, 1)`
minimizes the box-bounded SOCP relaxation with `ψ^R(2) = 1 < 2 = ψ(2)` (obeying
`ψ(2) - ψ^R(2) ≤ (1/2)|ψ(2)|`), yet the primal ratio gives `N(0)/D(0) = 4` whereas the residual
inexact-Newton formula gives `2 - ψ^R(2) / ψ'(2) = 3 ≠ 4`. -/
theorem exists_primal_ratio_ne_inexact_newton_step :
    ∃ (p : AgentParams 1) (hreg : p.IsRegular) (ρ : ℝ)
      (yz : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ)),
      let D := choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef
      p.sigma.PosDef ∧ p.feasible.Nonempty ∧ IsCompact p.feasible ∧ Convex ℝ p.feasible ∧
      (∀ x ∈ p.feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      (∀ x ∈ p.feasible, 0 < p.costDenominator x) ∧
      (∀ x ∈ p.feasible, ∀ j : Fin 1, |(D.toDiag x).ofLp j| ≤ 1) ∧
      yz ∈ socpBoundedFeasibleSet p D 1 ∧
      IsMinOn (socpRelaxObjective p D ρ) (socpBoundedFeasibleSet p D 1) yz ∧
      socpBoundedValue p D 1 ρ < dinkelbachValue p ρ ∧
      (∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        dinkelbachValue p ρ - socpBoundedValue p D 1 ρ ≤ κ * |dinkelbachValue p ρ|) ∧
      ∃ xStar ∈ p.feasible,
        IsMinOn (p.dinkelbachObjective ρ) p.feasible xStar ∧
        HasDerivAt (dinkelbachValue p) (-p.costDenominator xStar) ρ ∧
        p.efficiency (D.toOrig yz.1) ≠
          ρ - socpBoundedValue p D 1 ρ / (-p.costDenominator xStar) := by
  let p : AgentParams 1 :=
    { sigma := oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2]
      costMat := Matrix.diagonal ![1]
      numLin := WithLp.toLp 2 ![3]
      numConst := 4
      denLin := 0
      denConst := 1
      feasible := polyhedralBox ![1] }
  obtain ⟨hSig_pd, hreg, hSig1, hH1⟩ := oneFactor_unit_agent_props_dink (q := p) rfl rfl
  let D := choleskySpectralDiag hreg.sigma_posSemidef hreg.costMat_posDef
  have hcomp : IsCompact p.feasible := isCompact_polyhedralBox _
  have hconv : Convex ℝ p.feasible := convex_polyhedralBox _
  have hlam0 : D.eigenvalues 0 = 1 := by
    have hcong : D.transformᵀ * p.sigma * D.transform = 1 := by
      calc D.transformᵀ * p.sigma * D.transform
          = D.transformᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * D.transform :=
            congrArg (fun M ↦ D.transformᵀ * M * D.transform) hSig1
        _ = D.transformᵀ * p.costMat * D.transform :=
            congrArg (fun M ↦ D.transformᵀ * M * D.transform) hH1.symm
        _ = 1 := D.congruence_cost
    have hdiag : Matrix.diagonal D.eigenvalues = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [← D.congruence_sigma, hcong]
    simpa using congrFun (congrFun hdiag 0) 0
  have hT_sq : ∀ x : EuclideanSpace ℝ (Fin 1), (D.toDiag x).ofLp 0 ^ 2 = x.ofLp 0 ^ 2 := by
    intro x
    have h1 := D.quadForm_cost_eq_norm_toDiag_sq x
    have h2 : quadForm p.costMat x = x.ofLp 0 ^ 2 := by
      rw [hH1, quadForm_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    rw [h2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
  have hRT : ∀ x ∈ p.feasible, ∀ j : Fin 1, |(D.toDiag x).ofLp j| ≤ 1 := by
    intro x hx j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hx_box := mem_polyhedralBox_iff.mp hx
    have hx1 : x.ofLp 0 ≤ 1 := by simpa using hx_box.2 0
    have hsq : (D.toDiag x).ofLp 0 ^ 2 ≤ 1 ^ 2 := by
      rw [hT_sq x]
      nlinarith [hx_box.1 0, hx1]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
  have hN_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      p.riskNumerator x = x.ofLp 0 ^ 2 + 3 * x.ofLp 0 + 4 := fun x ↦ by
    rw [AgentParams.riskNumerator_apply, hSig1, quadForm_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp only [p, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one,
      Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    ring
  have hD_eq : ∀ x : EuclideanSpace ℝ (Fin 1), p.costDenominator x = x.ofLp 0 ^ 2 + 1 := fun x ↦ by
    rw [AgentParams.costDenominator_apply, hH1, quadForm_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp [p, Real.norm_eq_abs, sq_abs]
  have hDpos : ∀ x ∈ p.feasible, 0 < p.costDenominator x := fun x _ ↦ by
    rw [hD_eq]; positivity
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      p.dinkelbachObjective 2 x = -(x.ofLp 0) ^ 2 + 3 * x.ofLp 0 + 2 := fun x ↦ by
    rw [AgentParams.dinkelbachObjective_apply, hN_eq, hD_eq]
    ring
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  have hxStar_val : xStar.ofLp 0 = 0 := rfl
  have hxStar_mem : xStar ∈ p.feasible :=
    mem_polyhedralBox_iff.mpr ⟨fun _ ↦ le_rfl, fun j ↦ by fin_cases j; norm_num [xStar]⟩
  have hxStar_min : IsMinOn (p.dinkelbachObjective 2) p.feasible xStar := by
    intro x hx
    change p.dinkelbachObjective 2 xStar ≤ p.dinkelbachObjective 2 x
    rw [hobj_eq, hobj_eq, hxStar_val]
    have hx_box := mem_polyhedralBox_iff.mp hx
    have hx1 : x.ofLp 0 ≤ 1 := by simpa using hx_box.2 0
    nlinarith [hx_box.1 0, hx1]
  have hxStar_uniq : ∀ x ∈ p.feasible, IsMinOn (p.dinkelbachObjective 2) p.feasible x →
      x = xStar := by
    intro x hx hmin
    have hle : p.dinkelbachObjective 2 x ≤ p.dinkelbachObjective 2 xStar := hmin hxStar_mem
    rw [hobj_eq, hobj_eq, hxStar_val] at hle
    have hx_box := mem_polyhedralBox_iff.mp hx
    have hx1 : x.ofLp 0 ≤ 1 := by simpa using hx_box.2 0
    have hx0' : x.ofLp 0 = 0 := by nlinarith [hx_box.1 0, hx1]
    ext j; fin_cases j; exact hx0'
  have hderiv : HasDerivAt (dinkelbachValue p) (-p.costDenominator xStar) 2 :=
    hasDerivAt_dinkelbachValue_of_unique_minimizer p hcomp hxStar_mem hxStar_min hxStar_uniq
  have hψ_val : dinkelbachValue p 2 = 2 := by
    rw [dinkelbachValue_eq_of_isMinOn p hxStar_mem hxStar_min, hobj_eq, hxStar_val]
    norm_num
  have hDstar_val : p.costDenominator xStar = 1 := by
    rw [hD_eq, hxStar_val]
    norm_num
  let yz : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) := (0, fun _ ↦ 1)
  have hyz_feas : yz ∈ socpBoundedFeasibleSet p D 1 :=
    mem_socpBoundedFeasibleSet_iff.mpr ⟨by simpa [yz] using hxStar_mem, fun _ ↦ by simp [yz]⟩
  have hsocp_eval : ∀ ab : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ),
      socpRelaxObjective p D 2 ab =
        -(((D.toOrig ab.1).ofLp 0) ^ 2) + 3 * (D.toOrig ab.1).ofLp 0 + 2 -
          (ab.2 0 - (ab.1.ofLp 0) ^ 2) := fun ab ↦ by
    have hdecomp : socpRelaxObjective p D 2 ab =
        p.dinkelbachObjective 2 (D.toOrig ab.1) +
          (D.eigenvalues 0 - 2) * (ab.2 0 - (ab.1.ofLp 0) ^ 2) := by
      rw [← socpRelaxObjective_sq_eq_dinkelbach p D 2 ab.1]
      simp only [socpRelaxObjective_apply, Fin.sum_univ_one]
      ring
    rw [hdecomp, hobj_eq, hlam0]
    ring
  have hyz_val : socpRelaxObjective p D 2 yz = 1 := by
    rw [hsocp_eval]; simp [yz]; norm_num
  have hyz_min : IsMinOn (socpRelaxObjective p D 2) (socpBoundedFeasibleSet p D 1) yz := by
    intro ab hab
    rw [mem_socpBoundedFeasibleSet_iff] at hab
    change socpRelaxObjective p D 2 yz ≤ socpRelaxObjective p D 2 ab
    rw [hyz_val, hsocp_eval]
    have hx_box := mem_polyhedralBox_iff.mp hab.1
    have hx1 : (D.toOrig ab.1).ofLp 0 ≤ 1 := by simpa using hx_box.2 0
    have hz_le : ab.2 0 ≤ 1 := by simpa using (hab.2 0).2
    nlinarith [hx_box.1 0, hx1, sq_nonneg (ab.1.ofLp 0)]
  have hψR_val : socpBoundedValue p D 1 2 = 1 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨1, by rintro _ ⟨ab, hab, rfl⟩; exact hyz_val ▸ hyz_min hab⟩
        ⟨yz, hyz_feas, hyz_val⟩
    · exact le_csInf ⟨1, yz, hyz_feas, hyz_val⟩
        (by rintro _ ⟨ab, hab, rfl⟩; exact hyz_val ▸ hyz_min hab)
  have hratio : p.efficiency (D.toOrig yz.1) = 4 := by
    simp only [yz, CholeskySpectralDiag.toOrig_zero, AgentParams.efficiency_apply, hN_eq,
      hD_eq, PiLp.zero_apply]
    norm_num
  refine ⟨p, hreg, 2, yz, hSig_pd, ⟨xStar, hxStar_mem⟩, hcomp, hconv,
    fun _ hx j ↦ (mem_polyhedralBox_iff.mp hx).1 j, hDpos, hRT, hyz_feas,
    hyz_min, by rw [hψR_val, hψ_val]; norm_num,
    ⟨1 / 2, by norm_num, by norm_num, by rw [hψ_val, hψR_val]; norm_num⟩,
    xStar, hxStar_mem, hxStar_min, hderiv, ?_⟩
  rw [hratio, hψR_val, hDstar_val]
  norm_num

end DinkelbachConvergence

end

end Papers.arxiv_2610_36350
