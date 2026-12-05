module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantari Ghosh, Saumik Bhattacharya,
   Partha Pratim Chakrabarti, "Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping
   Points in Networked Langevin Dynamics AI Sycophancy", arXiv:2607.24304 (v1),
   https://arxiv.org/abs/2607.24304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2607_24304.SaddleNodeTipping
public import Papers.arxiv_2607_24304.ScaleFreeTopology
import PaperLib.Analysis.SpecialFunctions.Arcosh

/-!
# Intervention Budget Optimization and Joint Non-Vacuity Benchmarks

This module formalizes Section 2.5 (*Optimization for The Intervention Budget Constraint*) and
Section 3–4 optimization conclusions of Sayantari Ghosh, Saumik Bhattacharya, and Partha Pratim
Chakrabarti, *"Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping Points in
Networked Langevin Dynamics AI Sycophancy"* (`arXiv:2607.24304v1`), together with concrete
intended-domain joint non-vacuity benchmarks on asymmetric scale-free and finite `SimpleGraph`
networks.

## Main declarations

* `Papers.arxiv_2607_24304.budgetVelocity`, `phiHyperbolic`, `tcBudget`: fixed-budget driving
  speed `v = B / ω`, auxiliary nonlinear hyperbolic function `Φ(C)`, and single-variable budget
  objective `t_c(ω)`.
* `Papers.arxiv_2607_24304.hasDerivAt_phiHyperbolic`, `hasDerivAt_resilienceConst`,
  `hasDerivAt_tcBudget`, `deriv_tcBudget`, `deriv_tcBudget_eq_of_criticalState_eq`: exact
  analytical derivatives `dΦ / dC = m_R*(ω)`, `dC / dω = -J ⟨k⟩ / (2 √(r₁ r₂))`, cancelled
  gradient `dt_c / dω = (H_A(0) - m_R*(ω)) / B`, and parameter-decoupling congruence.
* `Papers.arxiv_2607_24304.strictAntiOn_criticalState`, `strictConvexOn_tcBudget`,
  `strictMonoOn_tcBudget`, `strictAntiOn_tcBudget`, `strictAntiOn_tcBudget_budget`,
  `concentrated_fast_strictly_outperforms_distributed_slow`, `tendsto_tcBudget_nhdsGT_zero`:
  strict decrease of `m_R*(ω)`, strict convexity, sharp sign-dependent monotonicity of `t_c(ω)`,
  budget-tier monotonicity, strict dominance of concentrated high-velocity interventions, and
  exact `ω → 0⁺` infimum limit.
* `Papers.arxiv_2607_24304.hubNetwork`, `nonvacuous_finiteGraph_hub_witness`,
  `nonvacuous_asymmetric_scaleFree_benchmark`: concrete intended-domain witnesses jointly
  satisfying all standing and local hypotheses of the paper.

## Source correspondence

* Fixed intervention budget `B = ω v` and velocity substitution `v = B / ω`: `main.tex` L641–645.
* Budget-constrained objective `t_c(ω)` and `Φ(C)`:
  `main.tex` L650–658.
* Chain-rule differentiation, `dΦ / dC = m_R*(ω)`,
  `dC / dω`, and exact cancelled gradient:
  `main.tex` L661–687.
* Sign criterion `H_A(0) > m_R*(ω) ⇒ dt_c / dω > 0`, strict monotonicity, parameter cancellation,
  multi-budget comparison, and optimality of concentrated high-velocity hub interventions:
  `main.tex` L47, L701–703, L710, L716.

## Formalization Notes

None in the equations formalized by this module.
-/

public section

namespace Papers.arxiv_2607_24304

open Real Set Filter
open scoped Topology BigOperators

/-! ### Fixed-Budget Objective Function and Exact Analytical Gradient -/

section BudgetGradient

/-- Driving velocity `v = B / ω` determined by a fixed intervention budget `B = ω v`. -/
noncomputable def budgetVelocity (B ω : ℝ) : ℝ :=
  B / ω

lemma budgetVelocity_def (B ω : ℝ) : budgetVelocity B ω = B / ω := by rfl

/-- Iso-cost relation `B = ω v ↔ v = B / ω` for positive topological weight `ω > 0`. -/
theorem budget_eq_mul_iff_budgetVelocity {B ω v : ℝ} (hω : 0 < ω) :
    B = ω * v ↔ v = budgetVelocity B ω := by
  rw [budgetVelocity_def, eq_div_iff hω.ne']
  constructor <;> intro h <;> linarith

/-- Auxiliary nonlinear hyperbolic function
`Φ(C) = C arcosh(C) - C ln(√(r₂ / r₁)) - √(C² - 1)`. -/
noncomputable def phiHyperbolic (r₁ r₂ C : ℝ) : ℝ :=
  C * Real.arcosh C - C * Real.log (√(r₂ / r₁)) - √(C ^ 2 - 1)

lemma phiHyperbolic_def (r₁ r₂ C : ℝ) :
    phiHyperbolic r₁ r₂ C =
      C * Real.arcosh C - C * Real.log (√(r₂ / r₁)) - √(C ^ 2 - 1) := by rfl

/-- `phiHyperbolic r₁ r₂` is continuous on `[1, ∞)`. -/
theorem continuousOn_phiHyperbolic (r₁ r₂ : ℝ) :
    ContinuousOn (phiHyperbolic r₁ r₂) (Ici 1) := by
  have hfun : phiHyperbolic r₁ r₂ =
      fun C ↦ C * Real.arcosh C - C * Real.log (√(r₂ / r₁)) - √(C ^ 2 - 1) :=
    funext (phiHyperbolic_def r₁ r₂)
  rw [hfun]
  refine ((continuousOn_id.mul Real.continuousOn_arcosh).sub
    (continuousOn_id.mul continuousOn_const)).sub ?_
  exact Real.continuous_sqrt.comp_continuousOn
    ((continuousOn_id.pow 2).sub continuousOn_const)

/-- Budget-constrained critical tipping time objective:
`t_c(ω) = (2 √(r₁ r₂) / (J ⟨k⟩ B)) Φ(C(ω)) - (k_s μ + (r₂ - r₁)) / (J ⟨k⟩ B) + (H_A(0) / B) ω`. -/
noncomputable def tcBudget (a k_s μ r₁ r₂ J kAvg H_A0 B ω : ℝ) : ℝ :=
  (2 * √(r₁ * r₂)) / (J * kAvg * B) *
      phiHyperbolic r₁ r₂ (resilienceConst a J kAvg r₁ r₂ ω) -
    (k_s * μ + (r₂ - r₁)) / (J * kAvg * B) + (H_A0 / B) * ω

lemma tcBudget_def (a k_s μ r₁ r₂ J kAvg H_A0 B ω : ℝ) :
    tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B ω =
      (2 * √(r₁ * r₂)) / (J * kAvg * B) *
          phiHyperbolic r₁ r₂ (resilienceConst a J kAvg r₁ r₂ ω) -
        (k_s * μ + (r₂ - r₁)) / (J * kAvg * B) + (H_A0 / B) * ω := by rfl

/-- Substituting `v = B / ω` into `criticalTippingTime` yields `tcBudget` whenever `ω ≠ 0` and
`B ≠ 0`. -/
theorem criticalTippingTime_budgetVelocity_eq_tcBudget
    (a k_s μ r₁ r₂ J kAvg H_A0 : ℝ) {B ω : ℝ} (hB : B ≠ 0) (hω : ω ≠ 0) :
    criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω (budgetVelocity B ω) =
      tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B ω := by
  rw [criticalTippingTime_def, budgetVelocity_def, tcBudget_def, phiHyperbolic_def]
  have hprod : J * kAvg * ω * (B / ω) = J * kAvg * B := by
    field_simp [hω]
  have hterm : H_A0 / (B / ω) = H_A0 / B * ω := by
    field_simp [hB, hω]
  rw [hprod, hterm]

/-- Exact derivative of `Φ(C)` for `1 < C` and `r₁, r₂ > 0`: the singular `C / √(C² - 1)` terms
cancel identically, leaving `dΦ / dC = arcosh(C) - (1 / 2) ln(r₂ / r₁)`. -/
theorem hasDerivAt_phiHyperbolic {r₁ r₂ C : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hC : 1 < C) :
    HasDerivAt (phiHyperbolic r₁ r₂) (Real.arcosh C - phaseShift r₁ r₂) C := by
  have hsq_pos : 0 < C ^ 2 - 1 := by nlinarith
  have hsqrt_ne : √(C ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.arcosh x)
      (1 * Real.arcosh C + C * (√(C ^ 2 - 1))⁻¹) C :=
    (hasDerivAt_id C).mul (Real.hasDerivAt_arcosh hC)
  have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.log (√(r₂ / r₁)))
      (Real.log (√(r₂ / r₁))) C := by
    simpa using (hasDerivAt_id C).mul_const (Real.log (√(r₂ / r₁)))
  have h3 : HasDerivAt (fun x : ℝ ↦ √(x ^ 2 - 1)) (C / √(C ^ 2 - 1)) C := by
    have hcomp := (Real.hasDerivAt_sinh (Real.arcosh C)).comp C (Real.hasDerivAt_arcosh hC)
    have hcongr : HasDerivAt (fun x : ℝ ↦ √(x ^ 2 - 1))
        (Real.cosh (Real.arcosh C) * (√(C ^ 2 - 1))⁻¹) C := by
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hC] with x hx
      exact (Real.sinh_arcosh hx.le).symm
    convert hcongr using 1
    rw [Real.cosh_arcosh hC.le, div_eq_mul_inv]
  have hd : HasDerivAt (phiHyperbolic r₁ r₂)
      ((1 * Real.arcosh C + C * (√(C ^ 2 - 1))⁻¹) - Real.log (√(r₂ / r₁)) -
        C / √(C ^ 2 - 1)) C :=
    ((h1.sub h2).sub h3).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]
      rw [phiHyperbolic_def])
  convert hd using 1
  rw [← phaseShift_eq_log_sqrt hr₁ hr₂]
  field_simp [hsqrt_ne]
  ring

/-- Evaluated at `C(ω)` (`1 < C(ω)`), `dΦ / dC` coincides with the saddle-node critical state
`m_R*(ω)`. -/
theorem deriv_phiHyperbolic_at_resilienceConst {r₁ r₂ a J kAvg ω : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω) :
    deriv (phiHyperbolic r₁ r₂) (resilienceConst a J kAvg r₁ r₂ ω) =
      criticalState a J kAvg r₁ r₂ ω := by
  rw [(hasDerivAt_phiHyperbolic hr₁ hr₂ hC).deriv, criticalState_def]

/-- Exact derivative of the resilience constant `C(ω)` with respect to `ω`:
`dC / dω = -(J ⟨k⟩) / (2 √(r₁ r₂))`. -/
theorem hasDerivAt_resilienceConst (a J kAvg r₁ r₂ ω : ℝ) :
    HasDerivAt (resilienceConst a J kAvg r₁ r₂) (-(J * kAvg) / (2 * √(r₁ * r₂))) ω := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a - J * kAvg * x) (-(J * kAvg)) ω := by
    have h := (hasDerivAt_const ω a).sub ((hasDerivAt_id ω).const_mul (J * kAvg))
    simpa using h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
  exact (hlin.div_const (2 * √(r₁ * r₂))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by simp [resilienceConst_def])

@[simp]
theorem deriv_resilienceConst (a J kAvg r₁ r₂ ω : ℝ) :
    deriv (resilienceConst a J kAvg r₁ r₂) ω = -(J * kAvg) / (2 * √(r₁ * r₂)) :=
  (hasDerivAt_resilienceConst a J kAvg r₁ r₂ ω).deriv

/-- Exact analytical gradient of the budget-constrained tipping time `t_c(ω)` for `1 < C(ω)`:
all network-coupling and barrier prefactors `(J, ⟨k⟩, r₁, r₂)` cancel out, leaving
`dt_c / dω = (H_A(0) - m_R*(ω)) / B`. -/
theorem hasDerivAt_tcBudget {a k_s μ r₁ r₂ J kAvg H_A0 B ω : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : J * kAvg ≠ 0) (hB : B ≠ 0)
    (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω) :
    HasDerivAt (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B)
      ((H_A0 - criticalState a J kAvg r₁ r₂ ω) / B) ω := by
  have hchain : HasDerivAt
      (fun x ↦ phiHyperbolic r₁ r₂ (resilienceConst a J kAvg r₁ r₂ x))
      (criticalState a J kAvg r₁ r₂ ω * (-(J * kAvg) / (2 * √(r₁ * r₂)))) ω := by
    rw [criticalState_def]
    exact (hasDerivAt_phiHyperbolic hr₁ hr₂ hC).comp ω
      (hasDerivAt_resilienceConst a J kAvg r₁ r₂ ω)
  have h1 := (hchain.const_mul ((2 * √(r₁ * r₂)) / (J * kAvg * B))).sub_const
    ((k_s * μ + (r₂ - r₁)) / (J * kAvg * B))
  have h2 : HasDerivAt (fun x : ℝ ↦ (H_A0 / B) * x) (H_A0 / B) ω := by
    simpa using (hasDerivAt_id ω).const_mul (H_A0 / B)
  have hd : HasDerivAt (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B)
      ((2 * √(r₁ * r₂)) / (J * kAvg * B) *
        (criticalState a J kAvg r₁ r₂ ω * (-(J * kAvg) / (2 * √(r₁ * r₂)))) +
        H_A0 / B) ω :=
    (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]
      rw [tcBudget_def])
  convert hd using 1
  have hr_ne : 2 * √(r₁ * r₂) ≠ 0 := by positivity
  rcases mul_ne_zero_iff.mp hJk with ⟨hJ_ne, hk_ne⟩
  field_simp [hJ_ne, hk_ne, hB, hr_ne]
  ring

/-- Derivative formula `deriv (tcBudget ...) ω = (H_A(0) - m_R*(ω)) / B` for `1 < C(ω)`. -/
theorem deriv_tcBudget {a k_s μ r₁ r₂ J kAvg H_A0 B ω : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : J * kAvg ≠ 0) (hB : B ≠ 0)
    (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω) :
    deriv (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) ω =
      (H_A0 - criticalState a J kAvg r₁ r₂ ω) / B :=
  (hasDerivAt_tcBudget hr₁ hr₂ hJk hB hC).deriv

/-- Positive-gradient sign criterion: for `B > 0` and `1 < C(ω)`, `dt_c / dω > 0` iff
`m_R*(ω) < H_A(0)`. -/
theorem deriv_tcBudget_pos_iff {a k_s μ r₁ r₂ J kAvg H_A0 B ω : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : J * kAvg ≠ 0) (hB : 0 < B)
    (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω) :
    0 < deriv (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) ω ↔
      criticalState a J kAvg r₁ r₂ ω < H_A0 := by
  rw [deriv_tcBudget hr₁ hr₂ hJk hB.ne' hC, div_pos_iff_of_pos_right hB, sub_pos]

/-- Opposite-sign sharpness criterion: when the aware hubs start below the critical delusion state
(`H_A(0) < m_R*(ω)`), the budget gradient is strictly negative (`dt_c / dω < 0`). -/
theorem deriv_tcBudget_neg_iff {a k_s μ r₁ r₂ J kAvg H_A0 B ω : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : J * kAvg ≠ 0) (hB : 0 < B)
    (hC : 1 < resilienceConst a J kAvg r₁ r₂ ω) :
    deriv (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) ω < 0 ↔
      H_A0 < criticalState a J kAvg r₁ r₂ ω := by
  rw [deriv_tcBudget hr₁ hr₂ hJk hB.ne' hC, div_neg_iff]
  constructor
  · rintro (⟨_, hB_neg⟩ | ⟨hsub, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inr ⟨sub_neg.mpr hlt, hB⟩

/-- Exact parameter decoupling of `dt_c / dω`: any two networks and intrinsic-barrier configurations
attaining the same critical state `m_R*(ω)` have identical marginal topology cost under fixed
`(H_A(0), B)`, regardless of `(J, ⟨k⟩, r₁, r₂, k_s, μ)`. -/
theorem deriv_tcBudget_eq_of_criticalState_eq
    {a₁ k_s₁ μ₁ r₁₁ r₂₁ J₁ kAvg₁ a₂ k_s₂ μ₂ r₁₂ r₂₂ J₂ kAvg₂ H_A0 B ω : ℝ}
    (hr₁₁ : 0 < r₁₁) (hr₂₁ : 0 < r₂₁) (hJk₁ : J₁ * kAvg₁ ≠ 0)
    (hC₁ : 1 < resilienceConst a₁ J₁ kAvg₁ r₁₁ r₂₁ ω)
    (hr₁₂ : 0 < r₁₂) (hr₂₂ : 0 < r₂₂) (hJk₂ : J₂ * kAvg₂ ≠ 0)
    (hC₂ : 1 < resilienceConst a₂ J₂ kAvg₂ r₁₂ r₂₂ ω)
    (hB : B ≠ 0)
    (hm : criticalState a₁ J₁ kAvg₁ r₁₁ r₂₁ ω = criticalState a₂ J₂ kAvg₂ r₁₂ r₂₂ ω) :
    deriv (tcBudget a₁ k_s₁ μ₁ r₁₁ r₂₁ J₁ kAvg₁ H_A0 B) ω =
      deriv (tcBudget a₂ k_s₂ μ₂ r₁₂ r₂₂ J₂ kAvg₂ H_A0 B) ω := by
  rw [deriv_tcBudget hr₁₁ hr₂₁ hJk₁ hB hC₁, deriv_tcBudget hr₁₂ hr₂₂ hJk₂ hB hC₂, hm]

end BudgetGradient

/-! ### Monotonicity, Convexity, and Optimality of Concentrated Fast Interventions -/

section BudgetOptimality

/-- Upper topological-weight boundary `ω_max = (a - 2 √(r₁ r₂)) / (J ⟨k⟩)` at which `C(ω) = 1`. -/
noncomputable def maxSaddleNodeWeight (a J kAvg r₁ r₂ : ℝ) : ℝ :=
  (a - 2 * √(r₁ * r₂)) / (J * kAvg)

lemma maxSaddleNodeWeight_def (a J kAvg r₁ r₂ : ℝ) :
    maxSaddleNodeWeight a J kAvg r₁ r₂ = (a - 2 * √(r₁ * r₂)) / (J * kAvg) := by rfl

/-- Characterization of the saddle-node regime `1 ≤ C(ω)` and `1 < C(ω)` in terms of
`maxSaddleNodeWeight` when `J ⟨k⟩ > 0` and `r₁, r₂ > 0`. -/
theorem one_le_resilienceConst_iff {a J kAvg r₁ r₂ ω : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) :
    1 ≤ resilienceConst a J kAvg r₁ r₂ ω ↔ ω ≤ maxSaddleNodeWeight a J kAvg r₁ r₂ := by
  have hden : 0 < 2 * √(r₁ * r₂) := by positivity
  rw [resilienceConst_def, maxSaddleNodeWeight_def, one_le_div hden, le_div_iff₀ hJk]
  constructor <;> intro h <;> nlinarith

theorem one_lt_resilienceConst_iff {a J kAvg r₁ r₂ ω : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) :
    1 < resilienceConst a J kAvg r₁ r₂ ω ↔ ω < maxSaddleNodeWeight a J kAvg r₁ r₂ := by
  have hden : 0 < 2 * √(r₁ * r₂) := by positivity
  rw [resilienceConst_def, maxSaddleNodeWeight_def, one_lt_div hden, lt_div_iff₀ hJk]
  constructor <;> intro h <;> nlinarith

/-- On `(-∞, ω_max]`, the critical state `m_R*(ω)` is strictly decreasing in `ω` (`J ⟨k⟩ > 0`), so
`m_R*(0) ≤ H_A(0)` implies `m_R*(ω) < H_A(0)` for every `ω ∈ (0, ω_max]`. -/
theorem strictAntiOn_criticalState {a J kAvg r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) :
    StrictAntiOn (criticalState a J kAvg r₁ r₂)
      (Iic (maxSaddleNodeWeight a J kAvg r₁ r₂)) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  rw [criticalState_def, criticalState_def]
  have hC₁ : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω₁ :=
    (one_le_resilienceConst_iff hr₁ hr₂ hJk).mpr (lt_of_lt_of_le hlt hω₂).le
  have hC₂ : 1 ≤ resilienceConst a J kAvg r₁ r₂ ω₂ :=
    (one_le_resilienceConst_iff hr₁ hr₂ hJk).mpr hω₂
  have hden : 0 < 2 * √(r₁ * r₂) := by positivity
  have hC_gt : resilienceConst a J kAvg r₁ r₂ ω₂ < resilienceConst a J kAvg r₁ r₂ ω₁ := by
    rw [resilienceConst_def, resilienceConst_def]
    apply div_lt_div_of_pos_right _ hden
    nlinarith
  linarith [Real.strictMonoOn_arcosh_Ici hC₂ hC₁ hC_gt]

/-- `tcBudget` is continuous on the entire closed saddle-node domain `(-∞, ω_max]`. -/
theorem continuousOn_tcBudget {a k_s μ r₁ r₂ J kAvg H_A0 B : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) :
    ContinuousOn (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B)
      (Iic (maxSaddleNodeWeight a J kAvg r₁ r₂)) := by
  have hfun : tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B =
      fun ω ↦ (2 * √(r₁ * r₂)) / (J * kAvg * B) *
          phiHyperbolic r₁ r₂ (resilienceConst a J kAvg r₁ r₂ ω) -
        (k_s * μ + (r₂ - r₁)) / (J * kAvg * B) + (H_A0 / B) * ω :=
    funext (tcBudget_def a k_s μ r₁ r₂ J kAvg H_A0 B)
  rw [hfun]
  have hC_cont : Continuous (resilienceConst a J kAvg r₁ r₂) := by
    rw [funext (resilienceConst_def a J kAvg r₁ r₂)]
    fun_prop
  have hmaps : MapsTo (resilienceConst a J kAvg r₁ r₂)
      (Iic (maxSaddleNodeWeight a J kAvg r₁ r₂)) (Ici 1) :=
    fun _ hω ↦ (one_le_resilienceConst_iff hr₁ hr₂ hJk).mpr hω
  exact (((continuousOn_const.mul
      ((continuousOn_phiHyperbolic r₁ r₂).comp hC_cont.continuousOn hmaps)).sub
    continuousOn_const).add (continuousOn_const.mul continuousOn_id))

/-- Because `m_R*(ω)` is strictly decreasing and `dt_c / dω = (H_A(0) - m_R*(ω)) / B`, `tcBudget`
is strictly convex on `(-∞, ω_max]` for `B > 0`, `J ⟨k⟩ > 0`, and `r₁, r₂ > 0`. -/
theorem strictConvexOn_tcBudget {a k_s μ r₁ r₂ J kAvg H_A0 B : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) (hB : 0 < B) :
    StrictConvexOn ℝ (Iic (maxSaddleNodeWeight a J kAvg r₁ r₂))
      (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iic _)
    (continuousOn_tcBudget hr₁ hr₂ hJk) ?_
  intro ω₁ hω₁ ω₂ hω₂ hlt
  rw [interior_Iic, mem_Iio] at hω₁ hω₂
  have hC₁ : 1 < resilienceConst a J kAvg r₁ r₂ ω₁ :=
    (one_lt_resilienceConst_iff hr₁ hr₂ hJk).mpr hω₁
  have hC₂ : 1 < resilienceConst a J kAvg r₁ r₂ ω₂ :=
    (one_lt_resilienceConst_iff hr₁ hr₂ hJk).mpr hω₂
  rw [deriv_tcBudget hr₁ hr₂ hJk.ne' hB.ne' hC₁, deriv_tcBudget hr₁ hr₂ hJk.ne' hB.ne' hC₂]
  apply div_lt_div_of_pos_right _ hB
  have hm_gt := strictAntiOn_criticalState hr₁ hr₂ hJk hω₁.le hω₂.le hlt
  linarith

/-- Strict monotonicity of `tcBudget` on any convex subset `S ⊆ (-∞, ω_max]` whenever
`m_R*(ω) < H_A(0)` throughout `interior S`. -/
theorem strictMonoOn_tcBudget {a k_s μ r₁ r₂ J kAvg H_A0 B : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) (hB : 0 < B)
    {S : Set ℝ} (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ Iic (maxSaddleNodeWeight a J kAvg r₁ r₂))
    (hH : ∀ ω ∈ interior S, criticalState a J kAvg r₁ r₂ ω < H_A0) :
    StrictMonoOn (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) S := by
  apply strictMonoOn_of_deriv_pos hS_conv ((continuousOn_tcBudget hr₁ hr₂ hJk).mono hS_sub)
  intro ω hω
  have hω_lt : ω < maxSaddleNodeWeight a J kAvg r₁ r₂ := by
    have hmem : ω ∈ interior (Iic (maxSaddleNodeWeight a J kAvg r₁ r₂)) :=
      interior_mono hS_sub hω
    simpa [interior_Iic] using hmem
  have hC : 1 < resilienceConst a J kAvg r₁ r₂ ω :=
    (one_lt_resilienceConst_iff hr₁ hr₂ hJk).mpr hω_lt
  exact (deriv_tcBudget_pos_iff hr₁ hr₂ hJk.ne' hB hC).mpr (hH ω hω)

/-- Global strict monotonicity of `tcBudget` across `[0, ω_max]` whenever the initial aware-node
delusion level satisfies `m_R*(0) ≤ H_A(0)` (with `0 ≤ ω_max`). -/
theorem strictMonoOn_tcBudget_Icc_of_le_initial {a k_s μ r₁ r₂ J kAvg H_A0 B : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) (hB : 0 < B)
    (hmax : 0 ≤ maxSaddleNodeWeight a J kAvg r₁ r₂)
    (hinit : criticalState a J kAvg r₁ r₂ 0 ≤ H_A0) :
    StrictMonoOn (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B)
      (Icc 0 (maxSaddleNodeWeight a J kAvg r₁ r₂)) := by
  refine strictMonoOn_tcBudget hr₁ hr₂ hJk hB (convex_Icc _ _) Icc_subset_Iic_self ?_
  intro ω hω
  rw [interior_Icc, mem_Ioo] at hω
  have hm_lt : criticalState a J kAvg r₁ r₂ ω < criticalState a J kAvg r₁ r₂ 0 :=
    strictAntiOn_criticalState hr₁ hr₂ hJk hmax hω.2.le hω.1
  exact lt_of_lt_of_le hm_lt hinit

/-- Concentrated, high-velocity hub interventions strictly outperform distributed, slow
interventions under a fixed budget `B > 0`: for `0 < ω₁ < ω₂ ≤ ω_max` with `m_R*(ω) < H_A(0)` on
`(ω₁, ω₂)`, setting `v_i = B / ω_i` satisfies `ω₁ v₁ = ω₂ v₂ = B`, `v₂ < v₁`, and
`t_c(ω₁, v₁) < t_c(ω₂, v₂)`. -/
theorem concentrated_fast_strictly_outperforms_distributed_slow
    {a k_s μ r₁ r₂ J kAvg H_A0 B ω₁ ω₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) (hB : 0 < B)
    (hω₁ : 0 < ω₁) (hω_lt : ω₁ < ω₂)
    (hω₂ : ω₂ ≤ maxSaddleNodeWeight a J kAvg r₁ r₂)
    (hH : ∀ ω ∈ Ioo ω₁ ω₂, criticalState a J kAvg r₁ r₂ ω < H_A0) :
    let v₁ := budgetVelocity B ω₁
    let v₂ := budgetVelocity B ω₂
    ω₁ * v₁ = B ∧ ω₂ * v₂ = B ∧ v₂ < v₁ ∧
      criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω₁ v₁ <
        criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω₂ v₂ := by
  have hω₂_pos : 0 < ω₂ := lt_trans hω₁ hω_lt
  refine ⟨mul_div_cancel₀ B hω₁.ne', mul_div_cancel₀ B hω₂_pos.ne',
    div_lt_div_of_pos_left hB hω₁ hω_lt, ?_⟩
  rw [criticalTippingTime_budgetVelocity_eq_tcBudget a k_s μ r₁ r₂ J kAvg H_A0 hB.ne' hω₁.ne',
    criticalTippingTime_budgetVelocity_eq_tcBudget a k_s μ r₁ r₂ J kAvg H_A0 hB.ne' hω₂_pos.ne']
  have hmono : StrictMonoOn (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) (Icc ω₁ ω₂) := by
    refine strictMonoOn_tcBudget hr₁ hr₂ hJk hB (convex_Icc _ _)
      (fun x hx ↦ hx.2.trans hω₂) ?_
    intro ω hω
    rw [interior_Icc] at hω
    exact hH ω hω
  exact hmono ⟨le_rfl, hω_lt.le⟩ ⟨hω_lt.le, le_rfl⟩ hω_lt

/-- Concentrated zero-footprint limit: as `ω → 0⁺` with fixed budget `B > 0` (`0 < ω_max`), the
driving velocity `v(ω) = B / ω` diverges to `+∞` while `t_c(ω, B / ω)` converges to the strict
infimum `tcBudget ... 0`. -/
theorem tendsto_tcBudget_nhdsGT_zero {a k_s μ r₁ r₂ J kAvg H_A0 B : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) (hB : 0 < B)
    (hmax : 0 < maxSaddleNodeWeight a J kAvg r₁ r₂) :
    Tendsto (fun ω ↦ criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω (budgetVelocity B ω))
      (𝓝[>] 0) (𝓝 (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B 0)) ∧
    Tendsto (budgetVelocity B) (𝓝[>] 0) atTop := by
  constructor
  · have hcont : ContinuousWithinAt (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) (Ioi 0) 0 := by
      have hc := (continuousOn_tcBudget (a := a) (k_s := k_s) (μ := μ) (H_A0 := H_A0) (B := B)
        hr₁ hr₂ hJk) 0 hmax.le
      have hnhds : Iic (maxSaddleNodeWeight a J kAvg r₁ r₂) ∈ 𝓝 0 := Iic_mem_nhds hmax
      exact (hc.continuousAt hnhds).continuousWithinAt
    refine hcont.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    exact (criticalTippingTime_budgetVelocity_eq_tcBudget
      a k_s μ r₁ r₂ J kAvg H_A0 hB.ne' (mem_Ioi.mp hω).ne').symm
  · have hfun : budgetVelocity B = fun ω : ℝ ↦ B * ω⁻¹ := by
      ext ω
      rw [budgetVelocity_def, div_eq_mul_inv]
    rw [hfun]
    exact Tendsto.const_mul_atTop hB tendsto_inv_nhdsGT_zero

/-- Sharpness of the initial-state hypothesis `m_R*(ω) < H_A(0)`: when `H_A(0) < m_R*(ω)` across
`interior S` for a convex subset `S ⊆ (-∞, ω_max]`, `tcBudget` is strictly decreasing in `ω`. -/
theorem strictAntiOn_tcBudget {a k_s μ r₁ r₂ J kAvg H_A0 B : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hJk : 0 < J * kAvg) (hB : 0 < B)
    {S : Set ℝ} (hS_conv : Convex ℝ S)
    (hS_sub : S ⊆ Iic (maxSaddleNodeWeight a J kAvg r₁ r₂))
    (hH : ∀ ω ∈ interior S, H_A0 < criticalState a J kAvg r₁ r₂ ω) :
    StrictAntiOn (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) S := by
  apply strictAntiOn_of_deriv_neg hS_conv ((continuousOn_tcBudget hr₁ hr₂ hJk).mono hS_sub)
  intro ω hω
  have hω_lt : ω < maxSaddleNodeWeight a J kAvg r₁ r₂ := by
    have hmem : ω ∈ interior (Iic (maxSaddleNodeWeight a J kAvg r₁ r₂)) :=
      interior_mono hS_sub hω
    simpa [interior_Iic] using hmem
  have hC : 1 < resilienceConst a J kAvg r₁ r₂ ω :=
    (one_lt_resilienceConst_iff hr₁ hr₂ hJk).mpr hω_lt
  exact (deriv_tcBudget_neg_iff hr₁ hr₂ hJk.ne' hB hC).mpr (hH ω hω)

/-- Monotonicity across budget tiers (`B₁ < B₂`): whenever the unit-budget tipping time is positive
(`0 < tcBudget ... 1 ω` and `J ⟨k⟩ ≠ 0`), increasing the intervention budget `B > 0` strictly
reduces `tcBudget`. -/
theorem strictAntiOn_tcBudget_budget {a k_s μ r₁ r₂ J kAvg H_A0 ω : ℝ}
    (hJk : J * kAvg ≠ 0)
    (hpos : 0 < tcBudget a k_s μ r₁ r₂ J kAvg H_A0 1 ω) :
    StrictAntiOn (fun B ↦ tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B ω) (Ioi 0) := by
  have hscale : ∀ {B : ℝ}, B ≠ 0 →
      tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B ω =
        tcBudget a k_s μ r₁ r₂ J kAvg H_A0 1 ω / B := by
    intro B hB
    rw [tcBudget_def, tcBudget_def]
    rcases mul_ne_zero_iff.mp hJk with ⟨hJ, hk⟩
    field_simp [hJ, hk, hB]
  intro B₁ hB₁ B₂ hB₂ hlt
  rw [mem_Ioi] at hB₁ hB₂
  dsimp only
  rw [hscale hB₁.ne', hscale hB₂.ne']
  exact div_lt_div_of_pos_left hpos hB₁ hlt

end BudgetOptimality

/-! ### Intended-Domain Joint Non-Vacuity Benchmarks -/

section NonVacuity

/-- Adjacency predicate of the 6-vertex benchmark network `hubNetwork`: vertex `0` connects to all
other vertices `1..5`, with regular-to-regular edges `{1, 2}` and `{3, 4}`. -/
abbrev hubAdj (u w : Fin 6) : Prop :=
  u ≠ w ∧ (u = 0 ∨ w = 0 ∨ (u = 1 ∧ w = 2) ∨ (u = 2 ∧ w = 1) ∨
    (u = 3 ∧ w = 4) ∨ (u = 4 ∧ w = 3))

/-- Concrete 6-vertex undirected hub-and-regular network: vertex `0` is a degree-`5` hub connected
to every regular node `1..5`, with additional regular-to-regular edges `{1, 2}` and `{3, 4}`. -/
@[expose]
def hubNetwork : SimpleGraph (Fin 6) where
  Adj := hubAdj
  symm := ⟨fun u w h ↦ by
    rcases h with ⟨hne, h0 | h0 | h12 | h21 | h34 | h43⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h0)⟩
    · exact ⟨hne.symm, Or.inl h0⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨h12.2, h12.1⟩)))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h21.2, h21.1⟩))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h34.2, h34.1⟩))))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h43.2, h43.1⟩))))⟩⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Decidability of the adjacency relation on `hubNetwork`. -/
local instance instDecidableRelHubNetworkAdj : DecidableRel hubNetwork.Adj := by
  intro u w
  change Decidable (hubAdj u w)
  infer_instance

/-- Concrete finite-graph and stochastic-noise witness verifying `SimpleGraph` partition,
`topologicalFraction = 1 / 6`, `avgDegree = 7 / 3`, `awareAvgDegree = 5 > avgDegree`,
disproportionate hub edge weight `graphEdgeWeight = 5 / 14 > topologicalFraction`, and
`1 / |S_R| = 1 / 5` ensemble variance suppression on `piGluedWienerProcess (Fin 6)`. -/
theorem nonvacuous_finiteGraph_hub_witness :
    let S_A : Finset (Fin 6) := {0}
    let S_R : Finset (Fin 6) := {1, 2, 3, 4, 5}
    (∀ u : Fin 6, u ∈ S_R ↔ u ∉ S_A) ∧
    topologicalFraction (Fin 6) S_A = 1 / 6 ∧
    hubNetwork.avgDegree = 7 / 3 ∧
    awareAvgDegree hubNetwork S_A = 5 ∧
    graphEdgeWeight hubNetwork S_A = 5 / 14 ∧
    topologicalFraction (Fin 6) S_A < graphEdgeWeight hubNetwork S_A ∧
    ProbabilityTheory.variance
      (fun ω' ↦ 𝔼 i ∈ S_R, (-(1 : ℝ) *
        (ProbabilityTheory.piGluedWienerProcess (Fin 6) i 1 ω' -
          ProbabilityTheory.piGluedWienerProcess (Fin 6) i 0 ω')))
      (ProbabilityTheory.piGluedWienerMeasure (Fin 6)) = 1 / 5 := by
  have hn0 : hubNetwork.neighborFinset 0 = {1, 2, 3, 4, 5} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]; change hubAdj 0 x ↔ _; fin_cases x <;> decide
  have hn1 : hubNetwork.neighborFinset 1 = {0, 2} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]; change hubAdj 1 x ↔ _; fin_cases x <;> decide
  have hn2 : hubNetwork.neighborFinset 2 = {0, 1} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]; change hubAdj 2 x ↔ _; fin_cases x <;> decide
  have hn3 : hubNetwork.neighborFinset 3 = {0, 4} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]; change hubAdj 3 x ↔ _; fin_cases x <;> decide
  have hn4 : hubNetwork.neighborFinset 4 = {0, 3} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]; change hubAdj 4 x ↔ _; fin_cases x <;> decide
  have hn5 : hubNetwork.neighborFinset 5 = {0} := by
    ext x; rw [SimpleGraph.mem_neighborFinset]; change hubAdj 5 x ↔ _; fin_cases x <;> decide
  have hdeg0 : hubNetwork.degree 0 = 5 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn0]; decide
  have hdeg1 : hubNetwork.degree 1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn1]; decide
  have hdeg2 : hubNetwork.degree 2 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn2]; decide
  have hdeg3 : hubNetwork.degree 3 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn3]; decide
  have hdeg4 : hubNetwork.degree 4 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn4]; decide
  have hdeg5 : hubNetwork.degree 5 = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hn5]; decide
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [topologicalFraction_def]
    norm_num
  · rw [SimpleGraph.avgDegree_def, Fin.sum_univ_six, hdeg0, hdeg1, hdeg2, hdeg3, hdeg4, hdeg5]
    norm_num
  · rw [awareAvgDegree_def]
    simp [hdeg0]
  · rw [graphEdgeWeight_def, Fin.sum_univ_six, hdeg0, hdeg1, hdeg2, hdeg3, hdeg4, hdeg5]
    simp [hdeg0]
    norm_num
  · rw [topologicalFraction_def, graphEdgeWeight_def, Fin.sum_univ_six, hdeg0, hdeg1, hdeg2,
      hdeg3, hdeg4, hdeg5]
    simp [hdeg0]
    norm_num
  · have hSR : ({1, 2, 3, 4, 5} : Finset (Fin 6)).Nonempty := by decide
    have hcard : ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 := by decide
    rw [variance_expect_brownianIncrement
      (ProbabilityTheory.isIndepPreBrownian_piGluedWienerProcess (Fin 6)) hSR 1 zero_le_one,
      hcard]
    norm_num

/-- Concrete asymmetric-rate (`r₁ = 4/5 ≠ r₂ = 1/5`) continuous scale-free (`m = 3, γ = 3,
f = 1/2, ρ = 1/8`) benchmark jointly satisfying every hypothesis of the scale-free cutoff,
saddle-node tipping, pre- and post-tipping equilibrium, and fixed-budget optimization theorems,
alongside the negative-gradient sharpness check when `H_A(0) = -1 / 2 < m_R*(ω)`. -/
theorem nonvacuous_asymmetric_scaleFree_benchmark :
    let m : ℝ := 3
    let γ : ℝ := 3
    let f : ℝ := 1 / 2
    let ρ : ℝ := 1 / 8
    let kAvg := scaleFreeAvgDegree m γ
    let ω := omegaSF ρ γ f
    let r₁ : ℝ := 4 / 5
    let r₂ : ℝ := 1 / 5
    let a : ℝ := 2
    let k_s : ℝ := 1
    let μ : ℝ := 1 / 2
    let J : ℝ := 1 / 5
    let H_A0 : ℝ := 3
    let B : ℝ := 1 / 10
    kAvg = 6 ∧ ω = 1 / 4 ∧
    resilienceConst a J kAvg r₁ r₂ ω = 17 / 8 ∧
    1 < resilienceConst a J kAvg r₁ r₂ ω ∧
    0 < criticalState a J kAvg r₁ r₂ ω ∧
    criticalState a J kAvg r₁ r₂ 0 ≤ H_A0 ∧
    0 < deriv (tcBudget a k_s μ r₁ r₂ J kAvg H_A0 B) ω ∧
    deriv (tcBudget a k_s μ r₁ r₂ J kAvg (-1 / 2) B) ω < 0 ∧
    criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 (1 / 8) (budgetVelocity B (1 / 8)) <
      criticalTippingTime a k_s μ r₁ r₂ J kAvg H_A0 ω (budgetVelocity B ω) := by
  have hkAvg : scaleFreeAvgDegree 3 3 = 6 := by
    rw [scaleFreeAvgDegree_def]
    norm_num
  have hω : omegaSF (1 / 8) 3 (1 / 2) = 1 / 4 := by
    rw [omegaSF_def]
    have h1 : (1 : ℝ) / (3 - 1) = 1 / 2 := by norm_num
    have h2 : ((3 : ℝ) - 2) / (3 - 1) = 1 / 2 := by norm_num
    rw [h1, h2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    have hprod : (1 / 2 : ℝ) * (1 / 8) = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hprod, Real.sqrt_sq (by norm_num)]
  have hsqrt_r : √((4 / 5 : ℝ) * (1 / 5)) = 2 / 5 := by
    have hprod : (4 / 5 : ℝ) * (1 / 5) = (2 / 5 : ℝ) ^ 2 := by norm_num
    rw [hprod, Real.sqrt_sq (by norm_num)]
  have hC : resilienceConst 2 (1 / 5) 6 (4 / 5) (1 / 5) (1 / 4) = 17 / 8 := by
    rw [resilienceConst_def, hsqrt_r]
    norm_num
  have hC0 : resilienceConst 2 (1 / 5) 6 (4 / 5) (1 / 5) 0 = 5 / 2 := by
    rw [resilienceConst_def, hsqrt_r]
    norm_num
  have hphi_neg : phaseShift (4 / 5) (1 / 5) < 0 := by
    rw [phaseShift_def]
    have hlt : (1 / 5 : ℝ) / (4 / 5) < 1 := by norm_num
    have hpos : 0 < (1 / 5 : ℝ) / (4 / 5) := by norm_num
    linarith [Real.log_neg hpos hlt]
  have hm_pos : 0 < criticalState 2 (1 / 5) 6 (4 / 5) (1 / 5) (1 / 4) := by
    rw [criticalState_def, hC]
    have harc : 0 < Real.arcosh (17 / 8) := Real.arcosh_pos (by norm_num)
    linarith
  have hm0_le : criticalState 2 (1 / 5) 6 (4 / 5) (1 / 5) 0 ≤ 3 := by
    rw [criticalState_def, hC0, phaseShift_def]
    have harc_le : Real.arcosh (5 / 2) ≤ 2 := by
      have hcosh2 : (5 / 2 : ℝ) ≤ Real.cosh 2 := by
        rw [Real.cosh_eq]
        have hexp_half : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
          linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        have hexp2 : (81 / 16 : ℝ) ≤ Real.exp 2 := by
          have hpow : (3 / 2 : ℝ) ^ 4 ≤ (Real.exp (1 / 2)) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hexp_half 4
          have hexp_pow : (Real.exp (1 / 2)) ^ 4 = Real.exp 2 := by
            rw [← Real.exp_nat_mul]; norm_num
          linarith [show (3 / 2 : ℝ) ^ 4 = 81 / 16 by norm_num]
        have hexp_neg : 0 ≤ Real.exp (-2) := (Real.exp_pos (-2)).le
        linarith
      calc Real.arcosh (5 / 2)
          ≤ Real.arcosh (Real.cosh 2) :=
            Real.strictMonoOn_arcosh_Ici.monotoneOn (by norm_num)
              (Real.one_le_cosh 2) hcosh2
        _ = 2 := Real.arcosh_cosh (by norm_num)
    have hlog_ge : -(2 : ℝ) ≤ Real.log ((1 / 5 : ℝ) / (4 / 5)) := by
      have hdiv : (1 / 5 : ℝ) / (4 / 5) = (4 : ℝ)⁻¹ := by norm_num
      rw [hdiv, Real.log_inv]
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4
      linarith
    linarith
  refine ⟨hkAvg, hω, ?_⟩
  rw [hkAvg, hω]
  refine ⟨hC, by linarith, hm_pos, hm0_le, ?_, ?_, ?_⟩
  · rw [deriv_tcBudget (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)]
    apply div_pos _ (by norm_num)
    have hmax : (1 / 4 : ℝ) ≤ maxSaddleNodeWeight 2 (1 / 5) 6 (4 / 5) (1 / 5) := by
      rw [maxSaddleNodeWeight_def, hsqrt_r]
      norm_num
    have hlt0 : criticalState 2 (1 / 5) 6 (4 / 5) (1 / 5) (1 / 4) <
        criticalState 2 (1 / 5) 6 (4 / 5) (1 / 5) 0 :=
      strictAntiOn_criticalState (by norm_num) (by norm_num) (by norm_num)
        (by rw [maxSaddleNodeWeight_def, hsqrt_r]; norm_num) hmax (by norm_num)
    linarith
  · exact (deriv_tcBudget_neg_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)).mpr (by linarith)
  · have hmax : (1 / 4 : ℝ) ≤ maxSaddleNodeWeight 2 (1 / 5) 6 (4 / 5) (1 / 5) := by
      rw [maxSaddleNodeWeight_def, hsqrt_r]
      norm_num
    exact (concentrated_fast_strictly_outperforms_distributed_slow
      (a := 2) (k_s := 1) (μ := 1 / 2) (r₁ := 4 / 5) (r₂ := 1 / 5) (J := 1 / 5) (kAvg := 6)
      (H_A0 := 3) (B := 1 / 10) (ω₁ := 1 / 8) (ω₂ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmax
      (fun ω hω ↦ lt_of_lt_of_le
        (strictAntiOn_criticalState (by norm_num) (by norm_num) (by norm_num)
          (by rw [maxSaddleNodeWeight_def, hsqrt_r]; norm_num) (hω.2.le.trans hmax)
          (lt_trans (by norm_num) hω.1)) hm0_le)).2.2.2

end NonVacuity

end Papers.arxiv_2607_24304
