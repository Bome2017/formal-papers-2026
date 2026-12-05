module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Quenched
   Amplification and Tail Shaping in Networked Systems with Memory and Regime Switching",
   arXiv:2605.00750 (v1), https://arxiv.org/abs/2605.00750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2605_00750.Indicators

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Cone-Projected Amplification and Quenched Polynomial Tail Risk

Formalizes the quenched heavy-tail mechanism in an unfavorable regime `U` under normal mode:
the effective cone growth rate `γ_U^cone`, the alignment ratio `a(x)`, the susceptibility,
cone-alignment, and forcing-projection assumptions, exponential growth of the cone projection
and lifted norm along a single `U`-dwell, SOE memory domination `‖X(t)‖ ≤ R₀ + C_R B_T`, and the
quenched polynomial tail lower bound `ℙ(B_T > b) ≥ C_- b^(-λ_U / γ_U)` from exponential dwell
times `τ_U ~ Exp(λ_U)`.

## Main declarations

* `Papers.«arxiv-2605.00750».gammaUCone`, `alignmentRatio`, `SusceptibilityPos`, `ConeAlignedOn`,
  `ForcingInConeOn`: effective cone growth rate, alignment ratio, and cone/forcing assumptions.
* `orthogonal_perp_norm_le_of_cone`, `ae_deriv_cone_proj_ge`, `cone_projected_growth_solution`:
  cone-projected differential inequality and its Grönwall-integrating-factor solution.
* `norm_lower_cone`, `norm_lower_cone_simplified`: lifted norm exponential lower bound on a
  single `U`-dwell.
* `norm_le_memory_plus_mul_burstSize`, `norm_le_memory_plus_mul_burstSize_soe`: SOE memory
  domination of the lifted state norm by initial memory plus a multiple of `burstSize`.
* `measureReal_Ici_expMeasure`, `polynomial_tail_lower_bound_of_num_le`,
  `polynomial_tail_lower_bound`, `polynomial_tail_lower_bound_paper_const`,
  `polynomial_tail_lower_bound_soe`: quenched polynomial tail lower bounds under exponential
  regime dwell times.

## Source correspondence

* `arxiv_Physica_mathDS.tex` (`arXiv:2605.00750v1`):
  `\label{subsec:quenched_tails}`, `\label{ass:gammaU_positive_cone}`,
  `\label{ass:cone_condition}`, `\label{ass:forcing_in_cone}`, `\label{rem:cone_verification}`,
  `\label{eq:alignment_ratio_app}`, `\label{lem:cone_projected_growth}`,
  `\label{eq:gammaU_eff}`, `\label{eq:zeta_cone_ineq}`, `\label{eq:zeta_cone_solution}`,
  `\label{lem:norm_lower_cone}`, `\label{eq:norm_lower_cone}`,
  `\label{eq:norm_lower_cone_simplified}`, `\label{thm:poly_tail_cone}`,
  `\label{eq:log_condition_cone}`, `\label{eq:tail_lower_cone}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ENNReal

namespace Papers.arxiv_2605_00750

/-! ### 1. Effective Cone Growth Rate, Alignment Ratio, and Assumptions -/

section ConeAssumptions

/-- Effective cone growth rate `γ_U^cone := μ_2(A_U) - ‖A_U‖_2 * sqrt(1 - α^2) / α`. -/
noncomputable def gammaUCone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_U : Matrix ι ι ℝ) (α : ℝ) : ℝ :=
  susceptibility A_U - ‖Matrix.toLpCLM 2 A_U‖ * (Real.sqrt (1 - α ^ 2) / α)

/-- Definitional unfolding of `gammaUCone`. -/
theorem gammaUCone_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A_U : Matrix ι ι ℝ) (α : ℝ) :
    gammaUCone A_U α =
      susceptibility A_U - ‖Matrix.toLpCLM 2 A_U‖ * (Real.sqrt (1 - α ^ 2) / α) := by rfl

/-- Positivity of `gammaUCone A_U α` with `0 < α` implies positive susceptibility. -/
theorem susceptibility_pos_of_gammaUCone_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A_U : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (hγ : 0 < gammaUCone A_U α) :
    0 < susceptibility A_U := by
  rw [gammaUCone_def] at hγ
  have hnonneg : 0 ≤ ‖Matrix.toLpCLM 2 A_U‖ * (Real.sqrt (1 - α ^ 2) / α) :=
    mul_nonneg (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hα.le)
  linarith

/-- Empirical alignment ratio `a(x) := ⟪v, x⟫ / ‖x‖` (`0` when `x = 0`). -/
noncomputable def alignmentRatio {ι : Type*} [Fintype ι]
    (v x : EuclideanSpace ℝ ι) : ℝ := by
  classical
  exact if x = 0 then 0 else ⟪v, x⟫_ℝ / ‖x‖

/-- Definitional unfolding of `alignmentRatio`. -/
theorem alignmentRatio_def {ι : Type*} [Fintype ι] (v x : EuclideanSpace ℝ ι) :
    alignmentRatio v x = by classical exact if x = 0 then 0 else ⟪v, x⟫_ℝ / ‖x‖ := by rfl

@[simp]
theorem alignmentRatio_zero {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    alignmentRatio v 0 = 0 := by
  classical
  rw [alignmentRatio_def]
  simp

/-- Value of `alignmentRatio v x` away from zero. -/
theorem alignmentRatio_of_ne_zero {ι : Type*} [Fintype ι] {v x : EuclideanSpace ℝ ι}
    (hx : x ≠ 0) : alignmentRatio v x = ⟪v, x⟫_ℝ / ‖x‖ := by
  classical
  rw [alignmentRatio_def, ite_eq_right hx]

/-- For `‖v‖ ≤ 1`, the alignment ratio satisfies `|a(x)| ≤ 1`. -/
theorem abs_alignmentRatio_le_one {ι : Type*} [Fintype ι] {v x : EuclideanSpace ℝ ι}
    (hv : ‖v‖ ≤ 1) : |alignmentRatio v x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [alignmentRatio_of_ne_zero hx, abs_div, abs_of_pos (norm_pos_iff.mpr hx)]
    refine (div_le_one (norm_pos_iff.mpr hx)).mpr ?_
    calc |⟪v, x⟫_ℝ|
      _ ≤ ‖v‖ * ‖x‖ := abs_real_inner_le_norm v x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg x)
      _ = ‖x‖ := one_mul _

/-- Away from zero, the cone inequality `α * ‖x‖ ≤ ⟪v, x⟫` is equivalent to
`α ≤ alignmentRatio v x`. -/
theorem le_alignmentRatio_iff_cone {ι : Type*} [Fintype ι] {v x : EuclideanSpace ℝ ι}
    {α : ℝ} (hx : x ≠ 0) : α ≤ alignmentRatio v x ↔ α * ‖x‖ ≤ ⟪v, x⟫_ℝ := by
  rw [alignmentRatio_of_ne_zero hx, le_div_iff₀ (norm_pos_iff.mpr hx)]

/-- Positive unfavorable susceptibility `0 < susceptibility A_U`. -/
def SusceptibilityPos {ι : Type*} [Fintype ι] [DecidableEq ι] (A_U : Matrix ι ι ℝ) : Prop :=
  0 < susceptibility A_U

/-- Definitional unfolding of `SusceptibilityPos`. -/
theorem susceptibilityPos_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A_U : Matrix ι ι ℝ) :
    SusceptibilityPos A_U = (0 < susceptibility A_U) := by rfl

@[simp]
theorem susceptibilityPos_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A_U : Matrix ι ι ℝ) :
    SusceptibilityPos A_U ↔ 0 < susceptibility A_U := by rfl

/-- Cone alignment condition `α * ‖X(t)‖ ≤ ⟪v_U, X(t)⟫` on `[t₀, t₀ + τ]`. -/
def ConeAlignedOn {ι : Type*} [Fintype ι] (v_U : EuclideanSpace ℝ ι) (α : ℝ)
    (X : ℝ → EuclideanSpace ℝ ι) (t₀ τ : ℝ) : Prop :=
  ∀ t ∈ Icc t₀ (t₀ + τ), α * ‖X t‖ ≤ ⟪v_U, X t⟫_ℝ

/-- Definitional unfolding of `ConeAlignedOn`. -/
theorem coneAlignedOn_def {ι : Type*} [Fintype ι] (v_U : EuclideanSpace ℝ ι) (α : ℝ)
    (X : ℝ → EuclideanSpace ℝ ι) (t₀ τ : ℝ) :
    ConeAlignedOn v_U α X t₀ τ =
      (∀ t ∈ Icc t₀ (t₀ + τ), α * ‖X t‖ ≤ ⟪v_U, X t⟫_ℝ) := by rfl

@[simp]
theorem coneAlignedOn_iff {ι : Type*} [Fintype ι] (v_U : EuclideanSpace ℝ ι) (α : ℝ)
    (X : ℝ → EuclideanSpace ℝ ι) (t₀ τ : ℝ) :
    ConeAlignedOn v_U α X t₀ τ ↔
      ∀ t ∈ Icc t₀ (t₀ + τ), α * ‖X t‖ ≤ ⟪v_U, X t⟫_ℝ := by rfl

/-- Monotonicity of `ConeAlignedOn` to a subinterval `[t₀, t₀ + τ'] ⊆ [t₀, t₀ + τ]`. -/
theorem ConeAlignedOn.mono_right {ι : Type*} [Fintype ι] {v_U : EuclideanSpace ℝ ι} {α : ℝ}
    {X : ℝ → EuclideanSpace ℝ ι} {t₀ τ τ' : ℝ} (h : ConeAlignedOn v_U α X t₀ τ)
    (hτ : τ' ≤ τ) : ConeAlignedOn v_U α X t₀ τ' := fun t ht ↦
  h t ⟨ht.1, ht.2.trans (add_le_add_right hτ t₀)⟩

/-- Persistent forcing projection `c_f ≤ ⟪v_U, embedState (f t)⟫` a.e. on `[0, T₀]`. -/
def ForcingInConeOn {n K : ℕ} (v_U : EuclideanSpace ℝ (LiftedIdx n K))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (T₀ c_f : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T₀), c_f ≤ ⟪v_U, embedState (K := K) (f t)⟫_ℝ

/-- Definitional unfolding of `ForcingInConeOn`. -/
theorem forcingInConeOn_def {n K : ℕ} (v_U : EuclideanSpace ℝ (LiftedIdx n K))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (T₀ c_f : ℝ) :
    ForcingInConeOn v_U f T₀ c_f =
      (∀ᵐ t ∂volume.restrict (Icc 0 T₀), c_f ≤ ⟪v_U, embedState (K := K) (f t)⟫_ℝ) := by rfl

@[simp]
theorem forcingInConeOn_iff {n K : ℕ} (v_U : EuclideanSpace ℝ (LiftedIdx n K))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (T₀ c_f : ℝ) :
    ForcingInConeOn v_U f T₀ c_f ↔
      ∀ᵐ t ∂volume.restrict (Icc 0 T₀), c_f ≤ ⟪v_U, embedState (K := K) (f t)⟫_ℝ := by rfl

end ConeAssumptions

/-! ### 2. Cone-Projected Growth Inequality on a Single U-Dwell -/

section ConeGrowth

/-- Orthogonal-complement Pythagorean bound inside a cone: for unit `v`, `α ∈ (0, 1]`, and
`α * ‖x‖ ≤ ⟪v, x⟫`, writing `ζ := ⟪v, x⟫` and `w := x - ζ • v` yields orthogonality
`⟪v, w⟫ = 0`, `‖w‖^2 ≤ (1 - α^2) ‖x‖^2`, and `‖w‖ ≤ (sqrt(1 - α^2) / α) * ζ`. -/
theorem orthogonal_perp_norm_le_of_cone {ι : Type*} [Fintype ι]
    {v x : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hcone : α * ‖x‖ ≤ ⟪v, x⟫_ℝ) :
    let ζ := ⟪v, x⟫_ℝ
    let w := x - ζ • v
    ⟪v, w⟫_ℝ = 0 ∧ ‖w‖ ^ 2 ≤ (1 - α ^ 2) * ‖x‖ ^ 2 ∧
      ‖w‖ ≤ Real.sqrt (1 - α ^ 2) / α * ζ := by
  intro ζ w
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have horth : ⟪v, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, hvv, mul_one, ζ]
    ring
  have hpyth : ‖x‖ ^ 2 = ζ ^ 2 + ‖w‖ ^ 2 := by
    have hx_eq : x = ζ • v + w := by simp [w]
    have hinner : ⟪ζ • v, w⟫_ℝ = 0 := by
      rw [real_inner_smul_left, horth, mul_zero]
    calc ‖x‖ ^ 2
      _ = ‖ζ • v + w‖ ^ 2 := by rw [← hx_eq]
      _ = ‖ζ • v‖ ^ 2 + 2 * ⟪ζ • v, w⟫_ℝ + ‖w‖ ^ 2 := norm_add_sq_real (ζ • v) w
      _ = (|ζ| * ‖v‖) ^ 2 + ‖w‖ ^ 2 := by
          rw [hinner, mul_zero, add_zero, norm_smul, Real.norm_eq_abs]
      _ = ζ ^ 2 + ‖w‖ ^ 2 := by rw [hv, mul_one, sq_abs]
  have hζ_nonneg : 0 ≤ ζ := (mul_nonneg hα0.le (norm_nonneg x)).trans hcone
  have hsq_le : α ^ 2 * ‖x‖ ^ 2 ≤ ζ ^ 2 := by
    have h1 : (α * ‖x‖) ^ 2 ≤ ζ ^ 2 := by nlinarith [mul_nonneg hα0.le (norm_nonneg x)]
    linarith [show (α * ‖x‖) ^ 2 = α ^ 2 * ‖x‖ ^ 2 by ring]
  have hw_sq : ‖w‖ ^ 2 ≤ (1 - α ^ 2) * ‖x‖ ^ 2 := by linarith
  have h1mα : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hw_norm : ‖w‖ ≤ Real.sqrt (1 - α ^ 2) * ‖x‖ := by
    calc ‖w‖
      _ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
      _ ≤ Real.sqrt ((1 - α ^ 2) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hw_sq
      _ = Real.sqrt (1 - α ^ 2) * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul h1mα (‖x‖ ^ 2)
      _ = Real.sqrt (1 - α ^ 2) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
  have hw_zeta : ‖w‖ ≤ Real.sqrt (1 - α ^ 2) / α * ζ := by
    have hx_le : ‖x‖ ≤ ζ / α := (le_div_iff₀ hα0).mpr (by linarith)
    calc ‖w‖
      _ ≤ Real.sqrt (1 - α ^ 2) * ‖x‖ := hw_norm
      _ ≤ Real.sqrt (1 - α ^ 2) * (ζ / α) :=
          mul_le_mul_of_nonneg_left hx_le (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - α ^ 2) / α * ζ := by ring
  exact ⟨horth, hw_sq, hw_zeta⟩

/-- Almost-everywhere differential inequality `γ_U^cone ζ(t) + c_f ≤ ζ'(t)` on `[t₀, t₀ + τ]`. -/
theorem ae_deriv_cone_proj_ge {n K : ℕ}
    {A_U : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {v_U : EuclideanSpace ℝ (LiftedIdx n K)}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T T₀ t₀ τ α c_f : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hv_norm : ‖v_U‖ = 1)
    (hv_rayleigh : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht₀ : 0 ≤ t₀) (htτ : t₀ + τ ≤ T₀) (hT₀ : T₀ ≤ T)
    (hX : IsLiftedODESol Apath f T X₀ X)
    (hA : ∀ t ∈ Icc t₀ (t₀ + τ), Apath t = A_U)
    (hcone : ConeAlignedOn v_U α X t₀ τ)
    (hforcing : ForcingInConeOn v_U f T₀ c_f) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + τ)),
      gammaUCone A_U α * ⟪v_U, X t⟫_ℝ + c_f ≤ deriv (fun s ↦ ⟪v_U, X s⟫_ℝ) t := by
  have hsub_T₀ : Icc t₀ (t₀ + τ) ⊆ Icc 0 T₀ := Icc_subset_Icc ht₀ htτ
  have hsub_T : Icc t₀ (t₀ + τ) ⊆ Icc 0 T := hsub_T₀.trans (Icc_subset_Icc_right hT₀)
  have hX_ae := ae_restrict_of_ae_restrict_of_subset hsub_T hX.ae_hasDerivAt
  have hf_ae := ae_restrict_of_ae_restrict_of_subset hsub_T₀
    ((forcingInConeOn_iff _ _ _ _).mp hforcing)
  filter_upwards [hX_ae, hf_ae, ae_restrict_mem measurableSet_Icc] with t ht_deriv ht_f ht_mem
  have hζ_deriv : HasDerivAt (fun s ↦ ⟪v_U, X s⟫_ℝ)
      ⟪v_U, Matrix.toLpCLM 2 A_U (X t) + embedState (K := K) (f t)⟫_ℝ t := by
    have hd := (innerSL ℝ v_U).hasFDerivAt.comp_hasDerivAt t ht_deriv
    simpa only [Function.comp_def, innerSL_apply_apply, hA t ht_mem] using hd
  rw [hζ_deriv.deriv, inner_add_right]
  let ζ := ⟪v_U, X t⟫_ℝ
  let w := X t - ζ • v_U
  have hw_bound := (orthogonal_perp_norm_le_of_cone hv_norm hα0 hα1 (hcone t ht_mem)).2.2
  have hXt_eq : X t = ζ • v_U + w := by simp [w]
  have hquad : ⟪v_U, Matrix.toLpCLM 2 A_U (X t)⟫_ℝ =
      susceptibility A_U * ζ + ⟪v_U, Matrix.toLpCLM 2 A_U w⟫_ℝ := by
    conv_lhs => rw [hXt_eq, map_add, map_smul, inner_add_right, real_inner_smul_right, hv_rayleigh]
    ring
  have hcross_abs : |⟪v_U, Matrix.toLpCLM 2 A_U w⟫_ℝ| ≤
      ‖Matrix.toLpCLM 2 A_U‖ * (Real.sqrt (1 - α ^ 2) / α * ζ) := by
    calc |⟪v_U, Matrix.toLpCLM 2 A_U w⟫_ℝ|
      _ ≤ ‖v_U‖ * ‖Matrix.toLpCLM 2 A_U w‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (‖Matrix.toLpCLM 2 A_U‖ * ‖w‖) := by
          rw [hv_norm, one_mul, one_mul]; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toLpCLM 2 A_U‖ * ‖w‖ := one_mul _
      _ ≤ ‖Matrix.toLpCLM 2 A_U‖ * (Real.sqrt (1 - α ^ 2) / α * ζ) :=
          mul_le_mul_of_nonneg_left hw_bound (norm_nonneg _)
  have hcross_ge : -(‖Matrix.toLpCLM 2 A_U‖ * (Real.sqrt (1 - α ^ 2) / α) * ζ) ≤
      ⟪v_U, Matrix.toLpCLM 2 A_U w⟫_ℝ := by
    have h1 := neg_le_of_abs_le hcross_abs
    linarith
  rw [gammaUCone_def]
  linarith

/-- Exponential lower bound on the cone projection along a `U`-dwell via the integrating
factor `exp(-γ_U^cone (t - t₀)) (ζ(t) + c_f / γ_U^cone)`. -/
theorem cone_projected_growth_solution {n K : ℕ}
    {A_U : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {v_U : EuclideanSpace ℝ (LiftedIdx n K)}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T T₀ t₀ τ α c_f : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hv_norm : ‖v_U‖ = 1)
    (hv_rayleigh : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (htτ : t₀ + τ ≤ T₀) (hT₀ : T₀ ≤ T)
    (hγ : 0 < gammaUCone A_U α)
    (hX : IsLiftedODESol Apath f T X₀ X)
    (hA : ∀ t ∈ Icc t₀ (t₀ + τ), Apath t = A_U)
    (hcone : ConeAlignedOn v_U α X t₀ τ)
    (hforcing : ForcingInConeOn v_U f T₀ c_f) :
    ∀ s ∈ Icc 0 τ,
      Real.exp (gammaUCone A_U α * s) * ⟪v_U, X t₀⟫_ℝ +
        (c_f / gammaUCone A_U α) * (Real.exp (gammaUCone A_U α * s) - 1) ≤
          ⟪v_U, X (t₀ + s)⟫_ℝ := by
  let γ := gammaUCone A_U α
  have hγ_ne : γ ≠ 0 := hγ.ne'
  let g : ℝ → ℝ := fun t ↦ ⟪v_U, X t⟫_ℝ
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (-γ * (t - t₀)) * (g t + c_f / γ)
  have hsub_T₀ : Icc t₀ (t₀ + τ) ⊆ Icc 0 T₀ := Icc_subset_Icc ht₀ htτ
  have hsub_T : Icc t₀ (t₀ + τ) ⊆ Icc 0 T := hsub_T₀.trans (Icc_subset_Icc_right hT₀)
  have hX_ac : AbsolutelyContinuousOnInterval X t₀ (t₀ + τ) := by
    refine hX.ac.mono ?_
    rw [uIcc_of_le (by linarith), uIcc_of_le (ht₀.trans (by linarith))]
    exact hsub_T
  have hg_ac : AbsolutelyContinuousOnInterval g t₀ (t₀ + τ) := by
    simpa only [g, Function.comp_def, innerSL_apply_apply] using
      ((innerSL ℝ v_U).lipschitzWith).comp_absolutelyContinuousOnInterval hX_ac
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-γ * (t - t₀))) t₀ (t₀ + τ) :=
    ((Real.contDiff_exp.comp
      (contDiff_const.mul
        (contDiff_id.sub contDiff_const))).contDiffOn).absolutelyContinuousOnInterval
  have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c_f / γ) t₀ (t₀ + τ) :=
    (LipschitzWith.const (c_f / γ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t₀ (t₀ + τ) :=
    hexp_ac.mul (hg_ac.add hconst_ac)
  have hX_ae := ae_restrict_of_ae_restrict_of_subset hsub_T hX.ae_hasDerivAt
  have hdiff_ae := ae_deriv_cone_proj_ge hv_norm hv_rayleigh hα0 hα1 ht₀ htτ hT₀ hX hA
    hcone hforcing
  have hΦ_deriv_ae : ∀ᵐ t ∂volume.restrict (Icc t₀ (t₀ + τ)), 0 ≤ deriv Φ t := by
    filter_upwards [hX_ae, hdiff_ae] with t htX hdt
    have hg_d : HasDerivAt g (deriv g t) t := by
      have hd := (innerSL ℝ v_U).hasFDerivAt.comp_hasDerivAt t htX
      have hd' : HasDerivAt g
          ⟪v_U, Matrix.toLpCLM 2 (Apath t) (X t) + embedState (K := K) (f t)⟫_ℝ t := by
        simpa only [g, Function.comp_def, innerSL_apply_apply] using hd
      rw [hd'.deriv]
      exact hd'
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-γ * (r - t₀)))
        (-γ * Real.exp (-γ * (t - t₀))) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -γ * (r - t₀)) (-γ) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-γ)
      simpa [mul_comm] using hlin.exp
    have hΦ_d : HasDerivAt Φ (Real.exp (-γ * (t - t₀)) * (deriv g t - (γ * g t + c_f))) t := by
      refine (hexp_d.mul (hg_d.add_const (c_f / γ))).congr_deriv ?_
      field_simp [hγ_ne]
      ring
    rw [hΦ_d.deriv]
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hdt)
  intro s hs
  have ht₁_le : t₀ ≤ t₀ + s := by linarith [hs.1]
  have hsub_s : uIcc t₀ (t₀ + s) ⊆ uIcc t₀ (t₀ + τ) := by
    rw [uIcc_of_le ht₁_le, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_right (by linarith [hs.2])
  have hΦ_ac_s : AbsolutelyContinuousOnInterval Φ t₀ (t₀ + s) := hΦ_ac.mono hsub_s
  have hsub_Ioc : Ioc t₀ (t₀ + s) ⊆ Icc t₀ (t₀ + τ) :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [hs.2]))
  have hΦ_nonneg_s : ∀ᵐ t ∂volume.restrict (Ioc t₀ (t₀ + s)), 0 ≤ deriv Φ t :=
    ae_restrict_of_ae_restrict_of_subset hsub_Ioc hΦ_deriv_ae
  have hint_nonneg : 0 ≤ ∫ t in t₀..(t₀ + s), deriv Φ t := by
    rw [intervalIntegral.integral_of_le ht₁_le]
    exact integral_nonneg_of_ae hΦ_nonneg_s
  have hΦ_le : Φ t₀ ≤ Φ (t₀ + s) := by
    have hftc := hΦ_ac_s.integral_deriv_eq_sub
    linarith
  have hmul := mul_le_mul_of_nonneg_left hΦ_le (Real.exp_nonneg (γ * s))
  have hlhs : Real.exp (γ * s) * Φ t₀ = Real.exp (γ * s) * (g t₀ + c_f / γ) := by
    simp only [Φ, sub_self, mul_zero, Real.exp_zero, one_mul]
  have hrhs : Real.exp (γ * s) * Φ (t₀ + s) = g (t₀ + s) + c_f / γ := by
    simp only [Φ, add_sub_cancel_left, ← mul_assoc, ← Real.exp_add]
    rw [show γ * s + -γ * s = 0 by ring, Real.exp_zero, one_mul]
  rw [hlhs, hrhs] at hmul
  have halg : Real.exp (γ * s) * g t₀ + (c_f / γ) * (Real.exp (γ * s) - 1) ≤ g (t₀ + s) := by
    nlinarith [Real.exp_pos (γ * s)]
  exact halg

end ConeGrowth

/-! ### 3. Lifted Norm Lower Bound on a Single U-Dwell -/

section NormLowerBound

/-- Lifted norm lower bound `‖X(t₀ + s)‖ ≥ ζ(t₀ + s)` along a single `U`-dwell. -/
theorem norm_lower_cone {n K : ℕ}
    {A_U : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {v_U : EuclideanSpace ℝ (LiftedIdx n K)}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T T₀ t₀ τ α c_f : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hv_norm : ‖v_U‖ = 1)
    (hv_rayleigh : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (htτ : t₀ + τ ≤ T₀) (hT₀ : T₀ ≤ T)
    (hγ : 0 < gammaUCone A_U α)
    (hX : IsLiftedODESol Apath f T X₀ X)
    (hA : ∀ t ∈ Icc t₀ (t₀ + τ), Apath t = A_U)
    (hcone : ConeAlignedOn v_U α X t₀ τ)
    (hforcing : ForcingInConeOn v_U f T₀ c_f) :
    ∀ s ∈ Icc 0 τ,
      Real.exp (gammaUCone A_U α * s) * ⟪v_U, X t₀⟫_ℝ +
        (c_f / gammaUCone A_U α) * (Real.exp (gammaUCone A_U α * s) - 1) ≤
          ‖X (t₀ + s)‖ := by
  intro s hs
  have hproj := cone_projected_growth_solution hv_norm hv_rayleigh hα0 hα1 ht₀ hτ htτ hT₀ hγ
    hX hA hcone hforcing s hs
  have hnorm_ge : ⟪v_U, X (t₀ + s)⟫_ℝ ≤ ‖X (t₀ + s)‖ := by
    calc ⟪v_U, X (t₀ + s)⟫_ℝ
      _ ≤ ‖v_U‖ * ‖X (t₀ + s)‖ := real_inner_le_norm _ _
      _ = ‖X (t₀ + s)‖ := by rw [hv_norm, one_mul]
  exact hproj.trans hnorm_ge

/-- Simplified two-parameter exponential lower bound
`‖X(t₀ + s)‖ ≥ c₁ exp(γ_U^cone s) - c₂` with `c₁ := ⟪v_U, X t₀⟫ + c_f / γ_U^cone > 0` and
`c₂ := c_f / γ_U^cone > 0`. -/
theorem norm_lower_cone_simplified {n K : ℕ}
    {A_U : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {v_U : EuclideanSpace ℝ (LiftedIdx n K)}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T T₀ t₀ τ α c_f : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hv_norm : ‖v_U‖ = 1)
    (hv_rayleigh : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (htτ : t₀ + τ ≤ T₀) (hT₀ : T₀ ≤ T)
    (hγ : 0 < gammaUCone A_U α) (hcf : 0 < c_f)
    (hX : IsLiftedODESol Apath f T X₀ X)
    (hA : ∀ t ∈ Icc t₀ (t₀ + τ), Apath t = A_U)
    (hcone : ConeAlignedOn v_U α X t₀ τ)
    (hforcing : ForcingInConeOn v_U f T₀ c_f) :
    let c₁ := ⟪v_U, X t₀⟫_ℝ + c_f / gammaUCone A_U α
    let c₂ := c_f / gammaUCone A_U α
    0 < c₁ ∧ 0 < c₂ ∧
      ∀ s ∈ Icc 0 τ, c₁ * Real.exp (gammaUCone A_U α * s) - c₂ ≤ ‖X (t₀ + s)‖ := by
  intro c₁ c₂
  have hc₂ : 0 < c₂ := div_pos hcf hγ
  have hζ₀_nonneg : 0 ≤ ⟪v_U, X t₀⟫_ℝ :=
    (mul_nonneg hα0.le (norm_nonneg (X t₀))).trans (hcone t₀ ⟨le_rfl, by linarith⟩)
  have hc₁ : 0 < c₁ := by dsimp [c₁, c₂]; linarith
  refine ⟨hc₁, hc₂, fun s hs ↦ ?_⟩
  have hlow := norm_lower_cone hv_norm hv_rayleigh hα0 hα1 ht₀ hτ htτ hT₀ hγ hX hA
    hcone hforcing s hs
  have halg : c₁ * Real.exp (gammaUCone A_U α * s) - c₂ =
      Real.exp (gammaUCone A_U α * s) * ⟪v_U, X t₀⟫_ℝ +
        (c_f / gammaUCone A_U α) * (Real.exp (gammaUCone A_U α * s) - 1) := by
    dsimp [c₁, c₂]
    ring
  rw [halg]
  exact hlow

end NormLowerBound

/-! ### 4. SOE Memory Domination of the Lifted Norm by Burst Size -/

section SOEMemoryBound

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Block triangle inequality `‖X‖ ≤ ‖stateBlock X‖ + ∑ k, ‖memoryBlock X k‖`. -/
theorem norm_le_norm_stateBlock_add_sum_memoryBlock {n K : ℕ}
    (X : EuclideanSpace ℝ (LiftedIdx n K)) :
    ‖X‖ ≤ ‖stateBlock X‖ + ∑ k : Fin K, ‖memoryBlock X k‖ := by
  have hx0 : 0 ≤ ‖stateBlock X‖ := norm_nonneg _
  have hy0 : 0 ≤ ∑ k : Fin K, ‖memoryBlock X k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_sq : ∑ k : Fin K, ‖memoryBlock X k‖ ^ 2 ≤ (∑ k : Fin K, ‖memoryBlock X k‖) ^ 2 :=
    sum_sq_le_sq_sum Finset.univ fun k _ ↦ norm_nonneg _
  calc ‖X‖
    _ = Real.sqrt (‖X‖ ^ 2) := (Real.sqrt_sq (norm_nonneg X)).symm
    _ = Real.sqrt (‖stateBlock X‖ ^ 2 + ∑ k : Fin K, ‖memoryBlock X k‖ ^ 2) := by
        rw [norm_sq_eq_stateBlock_add_sum_memoryBlock]
    _ ≤ Real.sqrt ((‖stateBlock X‖ + ∑ k : Fin K, ‖memoryBlock X k‖) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith
    _ = ‖stateBlock X‖ + ∑ k : Fin K, ‖memoryBlock X k‖ :=
        Real.sqrt_sq (add_nonneg hx0 hy0)

/-- SOE memory domination: when `Apath(t) = liftedBlockMatrix (B t) (W t) r` with `r_k > 0`,
every solution satisfies `‖X(t)‖ ≤ ∑_k ‖y_k(0)‖ + (1 + ∑_k r_k⁻¹) B_T` for all `t ∈ [0, T]`. -/
theorem norm_le_memory_plus_mul_burstSize {n K : ℕ}
    {B : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin K → Matrix (Fin n) (Fin n) ℝ}
    {r : Fin K → ℝ} (hr : ∀ k : Fin K, 0 < r k)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ liftedBlockMatrix (B t) (W t) r) f T X₀ X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖X t‖ ≤ (∑ k : Fin K, ‖memoryBlock X₀ k‖) +
      (1 + ∑ k : Fin K, (r k)⁻¹) * burstSize X T := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hB_nonneg : 0 ≤ burstSize X T := burstSize_nonneg hT hX.continuousOn
  have hstate : ‖stateBlock (X t)‖ ≤ burstSize X T := by
    rw [← energy_def]
    exact energy_le_burstSize hX.continuousOn ht
  have hx_cont : ContinuousOn (fun s ↦ stateBlock (X s)) (Icc 0 t) :=
    (continuousOn_stateBlock hX.continuousOn).mono (Icc_subset_Icc_right ht.2)
  have hmem : ∀ k : Fin K,
      ‖memoryBlock (X t) k‖ ≤ ‖memoryBlock X₀ k‖ + (r k)⁻¹ * burstSize X T := by
    intro k
    have hrk : 0 < r k := hr k
    rw [memoryBlock_eq_integral_exp_of_isLiftedODESol hX k ht]
    have htri := norm_add_le (Real.exp (-r k * t) • memoryBlock X₀ k)
      (∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s)) • stateBlock (X s))
    have hterm1 : ‖Real.exp (-r k * t) • memoryBlock X₀ k‖ ≤ ‖memoryBlock X₀ k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-r k * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      exact mul_le_of_le_one_left (norm_nonneg _) hexp1
    have hint1 : IntervalIntegrable
        (fun s ↦ ‖Real.exp (-r k * (t - s)) • stateBlock (X s)‖) volume 0 t := by
      have hcont : ContinuousOn
          (fun s ↦ ‖Real.exp (-r k * (t - s)) • stateBlock (X s)‖) (Icc 0 t) :=
        (((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.smul
          hx_cont).norm)
      exact hcont.intervalIntegrable_of_Icc ht.1
    have hint2 : IntervalIntegrable
        (fun s ↦ Real.exp (-r k * (t - s)) * burstSize X T) volume 0 t := by
      have hcont : ContinuousOn (fun s ↦ Real.exp (-r k * (t - s)) * burstSize X T) (Icc 0 t) :=
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul
          continuousOn_const
      exact hcont.intervalIntegrable_of_Icc ht.1
    have hmono : ∫ s in (0 : ℝ)..t, ‖Real.exp (-r k * (t - s)) • stateBlock (X s)‖ ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s)) * burstSize X T := by
      refine intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun s hs ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [← energy_def]
      exact energy_le_burstSize hX.continuousOn ⟨hs.1, hs.2.trans ht.2⟩
    have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s)) =
        (1 - Real.exp (-r k * t)) / r k := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun τ ↦ Real.exp (-r k * (t - τ)) / r k)
            (Real.exp (-r k * (t - s))) s := by
        intro s _
        have hlin : HasDerivAt (fun τ ↦ -r k * (t - τ)) (r k) s := by
          have hd1 : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1) s :=
            (hasDerivAt_id s).const_sub t
          simpa [mul_neg, neg_mul, neg_neg] using hd1.const_mul (-r k)
        have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-r k * (t - τ)))
            (Real.exp (-r k * (t - s)) * r k) s := hlin.exp
        simpa [mul_div_cancel_right₀ _ hrk.ne'] using hexp_d.div_const (r k)
      have hint0 : IntervalIntegrable (fun s ↦ Real.exp (-r k * (t - s))) volume 0 t := by
        have hcont : ContinuousOn (fun s ↦ Real.exp (-r k * (t - s))) (Icc 0 t) :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
        exact hcont.intervalIntegrable_of_Icc ht.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint0]
      simp [sub_div]
    have hexp_bound : ∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s)) ≤ (r k)⁻¹ := by
      rw [hexp_int, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-r k * t)]) hrk.le
    have hterm2 : ‖∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s)) • stateBlock (X s)‖ ≤
        (r k)⁻¹ * burstSize X T := by
      calc ‖∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s)) • stateBlock (X s)‖
        _ ≤ ∫ s in (0 : ℝ)..t, ‖Real.exp (-r k * (t - s)) • stateBlock (X s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s)) * burstSize X T := hmono
        _ = (∫ s in (0 : ℝ)..t, Real.exp (-r k * (t - s))) * burstSize X T :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ (r k)⁻¹ * burstSize X T :=
            mul_le_mul_of_nonneg_right hexp_bound hB_nonneg
    linarith
  have hsum_mem : ∑ k : Fin K, ‖memoryBlock (X t) k‖ ≤
      (∑ k : Fin K, ‖memoryBlock X₀ k‖) + (∑ k : Fin K, (r k)⁻¹) * burstSize X T := by
    calc ∑ k : Fin K, ‖memoryBlock (X t) k‖
      _ ≤ ∑ k : Fin K, (‖memoryBlock X₀ k‖ + (r k)⁻¹ * burstSize X T) :=
          Finset.sum_le_sum fun k _ ↦ hmem k
      _ = (∑ k : Fin K, ‖memoryBlock X₀ k‖) + ∑ k : Fin K, (r k)⁻¹ * burstSize X T :=
          Finset.sum_add_distrib
      _ = (∑ k : Fin K, ‖memoryBlock X₀ k‖) + (∑ k : Fin K, (r k)⁻¹) * burstSize X T := by
          rw [Finset.sum_mul]
  calc ‖X t‖
    _ ≤ ‖stateBlock (X t)‖ + ∑ k : Fin K, ‖memoryBlock (X t) k‖ :=
        norm_le_norm_stateBlock_add_sum_memoryBlock (X t)
    _ ≤ burstSize X T +
          ((∑ k : Fin K, ‖memoryBlock X₀ k‖) + (∑ k : Fin K, (r k)⁻¹) * burstSize X T) := by
        linarith
    _ = (∑ k : Fin K, ‖memoryBlock X₀ k‖) +
          (1 + ∑ k : Fin K, (r k)⁻¹) * burstSize X T := by ring

/-- Nominal SOE specialization of `norm_le_memory_plus_mul_burstSize`. -/
theorem norm_le_memory_plus_mul_burstSize_soe {n K : ℕ}
    {B : ℝ → Matrix (Fin n) (Fin n) ℝ} {w r : Fin K → ℝ} (hr : ∀ k : Fin K, 0 < r k)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol (fun t ↦ soeNominalMatrix (B t) w r) f T X₀ X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖X t‖ ≤ (∑ k : Fin K, ‖memoryBlock X₀ k‖) +
      (1 + ∑ k : Fin K, (r k)⁻¹) * burstSize X T := by
  have hX' : IsLiftedODESol
      (fun t ↦ liftedBlockMatrix (B t) (fun k ↦ w k • (1 : Matrix (Fin n) (Fin n) ℝ)) r)
      f T X₀ X := by
    simpa only [soeNominalMatrix_def] using hX
  exact norm_le_memory_plus_mul_burstSize hr hX' ht

end SOEMemoryBound

/-! ### 5. Quenched Polynomial Tail Lower Bound -/

section QuenchedTail

/-- Real-valued closed-tail probability `(expMeasure r).real (Ici x)` for `0 < r`. -/
theorem measureReal_Ici_expMeasure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (ProbabilityTheory.expMeasure r).real (Ici x) =
      if 0 ≤ x then Real.exp (-(r * x)) else 1 := by
  have _ : NullSingletonClass (ProbabilityTheory.expMeasure r) :=
    TauCeti.Probability.nullSingletonClass_expMeasure r
  have hae : (Ioi x : Set ℝ) =ᵐ[ProbabilityTheory.expMeasure r] Ici x := Ioi_ae_eq_Ici
  rw [← measureReal_congr hae, TauCeti.Probability.measureReal_Ioi_expMeasure hr x]

/-- Core quenched polynomial tail lower bound parameterized by any linear growth envelope
`R₀ + C_R * b + c₂ + 1 ≤ K_num * b` for `b ≥ b₀`, ensuring `0 < τ_b ≤ T₀` and yielding
`P.real {ω | z ω 0 = U} * (c₁ / K_num) ^ (rate_U / γ) * b ^ (-rate_U / γ) ≤`
`P.real {ω | b < burstSize (X ω) T}`. -/
theorem polynomial_tail_lower_bound_of_num_le {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n K : ℕ}
    {A_U : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {v_U : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → 𝓩} {U : 𝓩} {τ_U : Ω → ℝ}
    {Apath : Ω → ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T T₀ α c_f rate_U R₀ C_R b₀ K_num : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hv_norm : ‖v_U‖ = 1)
    (hv_rayleigh : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT₀ : T₀ ≤ T)
    (hγ : 0 < gammaUCone A_U α) (hcf : 0 < c_f)
    (hR₀ : 0 ≤ R₀) (hCR : 0 < C_R)
    (hK_pos : 0 < K_num)
    (hU_meas : MeasurableSet {ω | z ω 0 = U})
    (hU_pos : 0 < P.real {ω | z ω 0 = U})
    (hτ_law : HasLaw τ_U (ProbabilityTheory.expMeasure rate_U) (P[|{ω | z ω 0 = U}]))
    (hforcing : ForcingInConeOn v_U f T₀ c_f)
    (hX_sol : ∀ ω, z ω 0 = U → IsLiftedODESol (Apath ω) f T X₀ (X ω))
    (h_dwell : ∀ ω, z ω 0 = U → ∀ τ, 0 < τ → τ ≤ τ_U ω → τ ≤ T₀ →
      (∀ t ∈ Icc 0 τ, Apath ω t = A_U) ∧ ConeAlignedOn v_U α (X ω) 0 τ)
    (h_mem_dom : ∀ ω, z ω 0 = U → ∀ t ∈ Icc 0 T,
      ‖X ω t‖ ≤ R₀ + C_R * burstSize (X ω) T)
    (hc₁_le_CRb₀ : ⟪v_U, X₀⟫_ℝ + c_f / gammaUCone A_U α ≤ C_R * b₀)
    (hc₁_large : R₀ + C_R + (c_f / gammaUCone A_U α) + 1 ≤
      ⟪v_U, X₀⟫_ℝ + c_f / gammaUCone A_U α)
    (hnum_env : ∀ b, b₀ ≤ b →
      R₀ + C_R * b + (c_f / gammaUCone A_U α) + 1 ≤ K_num * b) :
    let γ := gammaUCone A_U α
    let c₁ := ⟪v_U, X₀⟫_ℝ + c_f / γ
    let C_minus := P.real {ω | z ω 0 = U} * (c₁ / K_num) ^ (rate_U / γ)
    0 < C_minus ∧
      ∀ b, max 1 b₀ ≤ b → (1 / γ) * Real.log b ≤ T₀ →
        C_minus * b ^ (-rate_U / γ) ≤ P.real {ω | b < burstSize (X ω) T} := by
  intro γ c₁ C_minus
  have hU_ne_zero : P {ω | z ω 0 = U} ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hU_pos
    exact lt_irrefl 0 hU_pos
  have _ : IsProbabilityMeasure (P[|{ω | z ω 0 = U}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hU_ne_zero
  have hrate : 0 < rate_U := TauCeti.Probability.pos_of_hasLaw_expMeasure hτ_law
  let c₂ := c_f / γ
  have hc₂ : 0 < c₂ := div_pos hcf hγ
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hC_minus : 0 < C_minus :=
    mul_pos hU_pos (Real.rpow_pos_of_pos (div_pos hc₁ hK_pos) _)
  refine ⟨hC_minus, fun b hb hlogT₀ ↦ ?_⟩
  have hb1 : 1 ≤ b := (le_max_left 1 b₀).trans hb
  have hbb₀ : b₀ ≤ b := (le_max_right 1 b₀).trans hb
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  let num := R₀ + C_R * b + c₂ + 1
  have hnum_pos : 0 < num := by dsimp [num]; nlinarith
  have hc₁_lt_num : c₁ < num := by
    have hCRb : C_R * b₀ ≤ C_R * b := mul_le_mul_of_nonneg_left hbb₀ hCR.le
    have h1 : ⟪v_U, X₀⟫_ℝ + c_f / γ ≤ C_R * b₀ := hc₁_le_CRb₀
    dsimp [num, c₂, c₁] at hc₂ ⊢
    linarith
  have hnum_le_c₁b : num ≤ c₁ * b := by
    have h1 : R₀ + C_R * b + c₂ + 1 ≤ (R₀ + C_R + c₂ + 1) * b := by nlinarith
    have h2 : (R₀ + C_R + c₂ + 1) * b ≤ c₁ * b :=
      mul_le_mul_of_nonneg_right hc₁_large hb_pos.le
    exact h1.trans h2
  have hratio_gt_one : 1 < num / c₁ := (one_lt_div hc₁).mpr hc₁_lt_num
  have hratio_pos : 0 < num / c₁ := zero_lt_one.trans hratio_gt_one
  have hratio_le_b : num / c₁ ≤ b :=
    (div_le_iff₀ hc₁).mpr (by linarith [hnum_le_c₁b, show c₁ * b = b * c₁ by ring])
  let τ_b := (1 / γ) * Real.log (num / c₁)
  have hτ_b_pos : 0 < τ_b :=
    mul_pos (one_div_pos.mpr hγ) (Real.log_pos hratio_gt_one)
  have hτ_b_le_T₀ : τ_b ≤ T₀ := by
    have hlog_le : Real.log (num / c₁) ≤ Real.log b := Real.log_le_log hratio_pos hratio_le_b
    exact (mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hγ.le)).trans hlogT₀
  have hτ_b_le_T : τ_b ≤ T := hτ_b_le_T₀.trans hT₀
  have hident : c₁ * Real.exp (γ * τ_b) - c₂ = R₀ + C_R * b + 1 := by
    have harg : γ * τ_b = Real.log (num / c₁) := by
      dsimp [τ_b]; rw [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul]
    rw [harg, Real.exp_log hratio_pos, mul_div_cancel₀ _ hc₁.ne']
    dsimp [num]; ring
  have hsubset : {ω | z ω 0 = U} ∩ {ω | τ_b ≤ τ_U ω} ⊆ {ω | b < burstSize (X ω) T} := by
    intro ω ⟨hωU, hωτ⟩
    have hsol := hX_sol ω hωU
    obtain ⟨hA_dwell, hcone_dwell⟩ := h_dwell ω hωU τ_b hτ_b_pos hωτ hτ_b_le_T₀
    have hlow := (norm_lower_cone_simplified hv_norm hv_rayleigh hα0 hα1 le_rfl hτ_b_pos
      (by simpa using hτ_b_le_T₀) hT₀ hγ hcf hsol (by simpa using hA_dwell) hcone_dwell
      hforcing).2.2 τ_b ⟨hτ_b_pos.le, le_rfl⟩
    rw [zero_add, hsol.initial] at hlow
    have hmem_τ := h_mem_dom ω hωU τ_b ⟨hτ_b_pos.le, hτ_b_le_T⟩
    have hlt : R₀ + C_R * b < R₀ + C_R * burstSize (X ω) T := by
      dsimp [c₁, c₂, γ] at hident; linarith
    have hCR_lt : C_R * b < C_R * burstSize (X ω) T := by linarith
    exact lt_of_mul_lt_mul_left hCR_lt hCR.le
  have hmeas_le : P.real ({ω | z ω 0 = U} ∩ {ω | τ_b ≤ τ_U ω}) ≤
      P.real {ω | b < burstSize (X ω) T} :=
    measureReal_mono hsubset
  have hcond_eq : P.real ({ω | z ω 0 = U} ∩ {ω | τ_b ≤ τ_U ω}) =
      (P[|{ω | z ω 0 = U}]).real {ω | τ_b ≤ τ_U ω} * P.real {ω | z ω 0 = U} := by
    have h1 := ProbabilityTheory.cond_mul_eq_inter hU_meas {ω | τ_b ≤ τ_U ω} P
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul] at h2
    exact h2.symm
  have hlaw_eq : (P[|{ω | z ω 0 = U}]).real {ω | τ_b ≤ τ_U ω} =
      (ProbabilityTheory.expMeasure rate_U).real (Ici τ_b) :=
    hτ_law.measureReal_eq (p := fun t ↦ τ_b ≤ t) measurableSet_Ici
  have hexp_tail : (ProbabilityTheory.expMeasure rate_U).real (Ici τ_b) =
      Real.exp (-(rate_U * τ_b)) := by
    rw [measureReal_Ici_expMeasure hrate τ_b, ite_eq_left hτ_b_pos.le]
  have hexp_rpow : Real.exp (-(rate_U * τ_b)) = (c₁ / num) ^ (rate_U / γ) := by
    have harg : -(rate_U * τ_b) = Real.log (c₁ / num) * (rate_U / γ) := by
      dsimp [τ_b]
      rw [Real.log_div hc₁.ne' hnum_pos.ne', Real.log_div hnum_pos.ne' hc₁.ne']
      ring
    rw [harg, ← Real.rpow_def_of_pos (div_pos hc₁ hnum_pos)]
  have hnum_le_Kb : num ≤ K_num * b := hnum_env b hbb₀
  have hbase_le : c₁ / (K_num * b) ≤ c₁ / num :=
    div_le_div_of_nonneg_left hc₁.le hnum_pos hnum_le_Kb
  have hrpow_le : (c₁ / (K_num * b)) ^ (rate_U / γ) ≤ (c₁ / num) ^ (rate_U / γ) :=
    Real.rpow_le_rpow (div_nonneg hc₁.le (mul_nonneg hK_pos.le hb_pos.le))
      hbase_le (div_nonneg hrate.le hγ.le)
  have hsplit : (c₁ / (K_num * b)) ^ (rate_U / γ) =
      (c₁ / K_num) ^ (rate_U / γ) * b ^ (-rate_U / γ) := by
    rw [show c₁ / (K_num * b) = (c₁ / K_num) * b⁻¹ by
        rw [div_mul_eq_div_div, div_eq_mul_inv],
      Real.mul_rpow (div_nonneg hc₁.le hK_pos.le) (inv_nonneg.mpr hb_pos.le),
      ← Real.rpow_neg_eq_inv_rpow, neg_div]
  calc C_minus * b ^ (-rate_U / γ)
    _ = P.real {ω | z ω 0 = U} * ((c₁ / K_num) ^ (rate_U / γ) * b ^ (-rate_U / γ)) := by
        dsimp [C_minus]; ring
    _ = P.real {ω | z ω 0 = U} * (c₁ / (K_num * b)) ^ (rate_U / γ) := by rw [← hsplit]
    _ ≤ P.real {ω | z ω 0 = U} * (c₁ / num) ^ (rate_U / γ) :=
        mul_le_mul_of_nonneg_left hrpow_le hU_pos.le
    _ = Real.exp (-(rate_U * τ_b)) * P.real {ω | z ω 0 = U} := by rw [← hexp_rpow, mul_comm]
    _ = (ProbabilityTheory.expMeasure rate_U).real (Ici τ_b) * P.real {ω | z ω 0 = U} := by
        rw [hexp_tail]
    _ = P.real ({ω | z ω 0 = U} ∩ {ω | τ_b ≤ τ_U ω}) := by rw [← hlaw_eq, ← hcond_eq]
    _ ≤ P.real {ω | b < burstSize (X ω) T} := hmeas_le

/-- General quenched polynomial tail lower bound: for `b₀ := max 1 (max (R₀ + c₂ + 1) (c₁ / C_R))`
and `C_- := P.real {ω | z ω 0 = U} * (c₁ / (2 + C_R)) ^ (rate_U / γ_U^cone) > 0`, every `b ≥ b₀`
satisfying `(1 / γ_U^cone) * log b ≤ T₀` obeys
`C_- * b ^ (-rate_U / γ_U^cone) ≤ P.real {ω | b < burstSize (X ω) T}`. -/
theorem polynomial_tail_lower_bound {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n K : ℕ}
    {A_U : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {v_U : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → 𝓩} {U : 𝓩} {τ_U : Ω → ℝ}
    {Apath : Ω → ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T T₀ α c_f rate_U R₀ C_R : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hv_norm : ‖v_U‖ = 1)
    (hv_rayleigh : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT₀ : T₀ ≤ T)
    (hγ : 0 < gammaUCone A_U α) (hcf : 0 < c_f)
    (hR₀ : 0 ≤ R₀) (hCR : 0 < C_R)
    (hU_meas : MeasurableSet {ω | z ω 0 = U})
    (hU_pos : 0 < P.real {ω | z ω 0 = U})
    (hτ_law : HasLaw τ_U (ProbabilityTheory.expMeasure rate_U) (P[|{ω | z ω 0 = U}]))
    (hforcing : ForcingInConeOn v_U f T₀ c_f)
    (hX_sol : ∀ ω, z ω 0 = U → IsLiftedODESol (Apath ω) f T X₀ (X ω))
    (h_dwell : ∀ ω, z ω 0 = U → ∀ τ, 0 < τ → τ ≤ τ_U ω → τ ≤ T₀ →
      (∀ t ∈ Icc 0 τ, Apath ω t = A_U) ∧ ConeAlignedOn v_U α (X ω) 0 τ)
    (h_mem_dom : ∀ ω, z ω 0 = U → ∀ t ∈ Icc 0 T,
      ‖X ω t‖ ≤ R₀ + C_R * burstSize (X ω) T)
    (hc₁_large : R₀ + C_R + (c_f / gammaUCone A_U α) + 1 ≤
      ⟪v_U, X₀⟫_ℝ + c_f / gammaUCone A_U α) :
    let γ := gammaUCone A_U α
    let c₁ := ⟪v_U, X₀⟫_ℝ + c_f / γ
    let c₂ := c_f / γ
    let b₀ := max 1 (max (R₀ + c₂ + 1) (c₁ / C_R))
    let C_minus := P.real {ω | z ω 0 = U} * (c₁ / (2 + C_R)) ^ (rate_U / γ)
    0 < b₀ ∧ 0 < C_minus ∧
      ∀ b, b₀ ≤ b → (1 / γ) * Real.log b ≤ T₀ →
        C_minus * b ^ (-rate_U / γ) ≤ P.real {ω | b < burstSize (X ω) T} := by
  intro γ c₁ c₂ b₀ C_minus
  have hc₂ : 0 < c₂ := div_pos hcf hγ
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₁_le : c₁ ≤ C_R * max (R₀ + c₂ + 1) (c₁ / C_R) :=
    (div_le_iff₀' hCR).mp (le_max_right _ _)
  have hmain := polynomial_tail_lower_bound_of_num_le (b₀ := max (R₀ + c₂ + 1) (c₁ / C_R))
    (K_num := 2 + C_R) hv_norm hv_rayleigh hα0 hα1 hT₀ hγ hcf hR₀ hCR (by linarith)
    hU_meas hU_pos hτ_law hforcing hX_sol h_dwell h_mem_dom
    hc₁_le hc₁_large fun b hb ↦ by
      have hb1 : R₀ + c₂ + 1 ≤ b := (le_max_left _ _).trans hb
      nlinarith
  exact ⟨hb₀_pos, hmain.1, fun b hb hlog ↦ hmain.2 b hb hlog⟩

/-- Paper-constant specialization (`R₀ = 0`, `C_R = 1`, `1 ≤ c₁`): recovers the exact prefactor
`C_- = P.real {ω | z ω 0 = U} * c₁ ^ (rate_U / γ_U^cone) * 2 ^ (-rate_U / γ_U^cone)`. -/
theorem polynomial_tail_lower_bound_paper_const {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n K : ℕ}
    {A_U : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {v_U : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → 𝓩} {U : 𝓩} {τ_U : Ω → ℝ}
    {Apath : Ω → ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T T₀ α c_f rate_U : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hv_norm : ‖v_U‖ = 1)
    (hv_rayleigh : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT₀ : T₀ ≤ T)
    (hγ : 0 < gammaUCone A_U α) (hcf : 0 < c_f)
    (hU_meas : MeasurableSet {ω | z ω 0 = U})
    (hU_pos : 0 < P.real {ω | z ω 0 = U})
    (hτ_law : HasLaw τ_U (ProbabilityTheory.expMeasure rate_U) (P[|{ω | z ω 0 = U}]))
    (hforcing : ForcingInConeOn v_U f T₀ c_f)
    (hX_sol : ∀ ω, z ω 0 = U → IsLiftedODESol (Apath ω) f T X₀ (X ω))
    (h_dwell : ∀ ω, z ω 0 = U → ∀ τ, 0 < τ → τ ≤ τ_U ω → τ ≤ T₀ →
      (∀ t ∈ Icc 0 τ, Apath ω t = A_U) ∧ ConeAlignedOn v_U α (X ω) 0 τ)
    (h_norm_le : ∀ ω, z ω 0 = U → ∀ t ∈ Icc 0 T, ‖X ω t‖ ≤ burstSize (X ω) T)
    (hc₁_large : 1 + (c_f / gammaUCone A_U α) + 1 ≤
      ⟪v_U, X₀⟫_ℝ + c_f / gammaUCone A_U α) :
    let γ := gammaUCone A_U α
    let c₁ := ⟪v_U, X₀⟫_ℝ + c_f / γ
    let c₂ := c_f / γ
    let b₀ := max 1 (max (c₂ + 1) c₁)
    let C_minus := P.real {ω | z ω 0 = U} * c₁ ^ (rate_U / γ) * (2 : ℝ) ^ (-rate_U / γ)
    0 < b₀ ∧ 0 < C_minus ∧
      ∀ b, b₀ ≤ b → (1 / γ) * Real.log b ≤ T₀ →
        C_minus * b ^ (-rate_U / γ) ≤ P.real {ω | b < burstSize (X ω) T} := by
  intro γ c₁ c₂ b₀ C_minus
  have hc₂ : 0 < c₂ := div_pos hcf hγ
  have hc₁ : 0 < c₁ := by dsimp [c₁, c₂] at hc₁_large ⊢; linarith
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmain := polynomial_tail_lower_bound_of_num_le (R₀ := 0) (C_R := 1)
    (b₀ := max (c₂ + 1) c₁) (K_num := 2) hv_norm hv_rayleigh hα0 hα1 hT₀ hγ hcf
    le_rfl zero_lt_one zero_lt_two
    hU_meas hU_pos hτ_law hforcing hX_sol h_dwell
    (fun ω hω t ht ↦ by simpa using h_norm_le ω hω t ht)
    (by rw [one_mul]; exact le_max_right (c₂ + 1) c₁) (by simpa using hc₁_large) fun b hb ↦ by
      have hb1 : c₂ + 1 ≤ b := (le_max_left _ _).trans hb
      linarith
  have hC_eq : P.real {ω | z ω 0 = U} * (c₁ / 2) ^ (rate_U / γ) = C_minus := by
    dsimp [C_minus]
    rw [div_eq_mul_inv, Real.mul_rpow hc₁.le (inv_nonneg.mpr zero_le_two),
      ← Real.rpow_neg_eq_inv_rpow, ← mul_assoc, neg_div]
  refine ⟨hb₀_pos, hC_eq ▸ hmain.1, fun b hb hlog ↦ ?_⟩
  rw [← hC_eq]
  exact hmain.2 b hb hlog

/-- End-to-end quenched polynomial tail bound for an SOE-structured switched system, obtaining
the memory domination constants `R₀ = ∑_k ‖memoryBlock X₀ k‖` and `C_R = 1 + ∑_k r_k⁻¹` directly
from `norm_le_memory_plus_mul_burstSize`. -/
theorem polynomial_tail_lower_bound_soe {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n K : ℕ}
    {A_U : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {v_U : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → 𝓩} {U : 𝓩} {τ_U : Ω → ℝ}
    {B : Ω → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {W : Ω → ℝ → Fin K → Matrix (Fin n) (Fin n) ℝ}
    {r : Fin K → ℝ} (hr : ∀ k : Fin K, 0 < r k)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T T₀ α c_f rate_U : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hv_norm : ‖v_U‖ = 1)
    (hv_rayleigh : ⟪v_U, Matrix.toLpCLM 2 A_U v_U⟫_ℝ = susceptibility A_U)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT₀ : T₀ ≤ T)
    (hγ : 0 < gammaUCone A_U α) (hcf : 0 < c_f)
    (hU_meas : MeasurableSet {ω | z ω 0 = U})
    (hU_pos : 0 < P.real {ω | z ω 0 = U})
    (hτ_law : HasLaw τ_U (ProbabilityTheory.expMeasure rate_U) (P[|{ω | z ω 0 = U}]))
    (hforcing : ForcingInConeOn v_U f T₀ c_f)
    (hX_sol : ∀ ω, z ω 0 = U →
      IsLiftedODESol (fun t ↦ liftedBlockMatrix (B ω t) (W ω t) r) f T X₀ (X ω))
    (h_dwell : ∀ ω, z ω 0 = U → ∀ τ, 0 < τ → τ ≤ τ_U ω → τ ≤ T₀ →
      (∀ t ∈ Icc 0 τ, liftedBlockMatrix (B ω t) (W ω t) r = A_U) ∧
        ConeAlignedOn v_U α (X ω) 0 τ)
    (hc₁_large : (∑ k : Fin K, ‖memoryBlock X₀ k‖) + (1 + ∑ k : Fin K, (r k)⁻¹) +
        (c_f / gammaUCone A_U α) + 1 ≤
      ⟪v_U, X₀⟫_ℝ + c_f / gammaUCone A_U α) :
    let γ := gammaUCone A_U α
    let R₀ := ∑ k : Fin K, ‖memoryBlock X₀ k‖
    let C_R := 1 + ∑ k : Fin K, (r k)⁻¹
    let c₁ := ⟪v_U, X₀⟫_ℝ + c_f / γ
    let c₂ := c_f / γ
    let b₀ := max 1 (max (R₀ + c₂ + 1) (c₁ / C_R))
    let C_minus := P.real {ω | z ω 0 = U} * (c₁ / (2 + C_R)) ^ (rate_U / γ)
    0 < b₀ ∧ 0 < C_minus ∧
      ∀ b, b₀ ≤ b → (1 / γ) * Real.log b ≤ T₀ →
        C_minus * b ^ (-rate_U / γ) ≤ P.real {ω | b < burstSize (X ω) T} := by
  have hR₀ : 0 ≤ ∑ k : Fin K, ‖memoryBlock X₀ k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCR : 0 < 1 + ∑ k : Fin K, (r k)⁻¹ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hr k).le)
  exact polynomial_tail_lower_bound hv_norm hv_rayleigh hα0 hα1 hT₀ hγ hcf
    hR₀ hCR hU_meas hU_pos hτ_law hforcing hX_sol h_dwell
    (fun ω hω _ ht ↦ norm_le_memory_plus_mul_burstSize hr (hX_sol ω hω) ht) hc₁_large

end QuenchedTail

end Papers.arxiv_2605_00750
