module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspar Robert, Gianluca Bianchin, "Direct
   Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback",
   arXiv:2608.08979, https://arxiv.org/abs/2608.08979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08979/README.md.
-/

public import Papers.arxiv_2608_08979.ComplexityAndRegret
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Online Feedback Optimization for Contractive Plants

Formalization of Sections 4.1–4.3 (`\label{sec:feedbackOptimization_algorithms}` and
`\label{sec:tv_d}`) of
*Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback*
(`arXiv:2608.08979`):

* Contractive plant regularity (Assumption 4.1) via
  `IsContractivePlant`, canonical steady-state map `steadyStateMap` (`x_ss`) built with
  `ContractingWith.fixedPoint`, and steady-state output map `steadyStateOutput` (`y_ss`).
* Lipschitz bounds for `x_ss` and `y_ss` in both `(u, w)`.
* Coupled trajectory rollout `(u_t, x_t, y_t)` for Algorithm 4.1,
  block-`σ`-algebra measurability, and equivalence to the trajectory-dependent two-point scheme
  `twoPointDSIterate` with `Φ̃_t^{fo}(ω, u) = Ψ(u, h(f(x_t(ω), u, w_t), w_t))`.
* Lemma 4.7, Corollary 4.10, and
  Corollary 4.11.

## Main declarations

* `Papers.arxiv_2608_08979.IsContractivePlant`: Assumption 4.1.
* `Papers.arxiv_2608_08979.steadyStateMap`, `Papers.arxiv_2608_08979.steadyStateOutput`:
  `x_ss(u, w)` and `y_ss(u, w)`.
* `Papers.arxiv_2608_08979.feedbackState`, `Papers.arxiv_2608_08979.feedbackOracle`,
  `Papers.arxiv_2608_08979.feedbackInput`: coupled Algorithm 4.1 rollout.
* `Papers.arxiv_2608_08979.feedback_drift_le`,
  `Papers.arxiv_2608_08979.feedback_oracle_error_le`: Lemma 4.7.
* `Papers.arxiv_2608_08979.two_point_fo_bound`, `Papers.arxiv_2608_08979.two_point_fo_min`:
  Corollary 4.10.
* `Papers.arxiv_2608_08979.two_point_fo_diminishing_complexity`: Corollary 4.11.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Papers.arxiv_2608_08979

/-! ### Plant Regularity and Steady-State Maps (Section 4.1) -/

section SteadyState

/-- Regularity and contractivity constants for the discrete-time plant
`x_{t+1} = f(x_t, u_t, w_t)`, `y_{t+1} = h(x_{t+1}, w_t)`. -/
structure IsContractivePlant {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Lfx Lfu Lfw Lhx Lhw : ℝ) : Prop where
  Lfx_pos : 0 < Lfx
  Lfx_lt_one : Lfx < 1
  Lfu_nonneg : 0 ≤ Lfu
  Lfw_nonneg : 0 ≤ Lfw
  Lhx_nonneg : 0 ≤ Lhx
  Lhw_nonneg : 0 ≤ Lhw
  lip_f_x : ∀ x₁ x₂ u w, ‖f x₁ u w - f x₂ u w‖ ≤ Lfx * ‖x₁ - x₂‖
  lip_f_u : ∀ x u₁ u₂ w, ‖f x u₁ w - f x u₂ w‖ ≤ Lfu * ‖u₁ - u₂‖
  lip_f_w : ∀ x u w₁ w₂, ‖f x u w₁ - f x u w₂‖ ≤ Lfw * ‖w₁ - w₂‖
  lip_h_x : ∀ x₁ x₂ w, ‖h x₁ w - h x₂ w‖ ≤ Lhx * ‖x₁ - x₂‖
  lip_h_w : ∀ x w₁ w₂, ‖h x w₁ - h x w₂‖ ≤ Lhw * ‖w₁ - w₂‖

@[simp, grind =]
theorem isContractivePlant_iff {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} :
    IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw ↔
      0 < Lfx ∧ Lfx < 1 ∧ 0 ≤ Lfu ∧ 0 ≤ Lfw ∧ 0 ≤ Lhx ∧ 0 ≤ Lhw ∧
      (∀ x₁ x₂ u w, ‖f x₁ u w - f x₂ u w‖ ≤ Lfx * ‖x₁ - x₂‖) ∧
      (∀ x u₁ u₂ w, ‖f x u₁ w - f x u₂ w‖ ≤ Lfu * ‖u₁ - u₂‖) ∧
      (∀ x u w₁ w₂, ‖f x u w₁ - f x u w₂‖ ≤ Lfw * ‖w₁ - w₂‖) ∧
      (∀ x₁ x₂ w, ‖h x₁ w - h x₂ w‖ ≤ Lhx * ‖x₁ - x₂‖) ∧
      (∀ x w₁ w₂, ‖h x w₁ - h x w₂‖ ≤ Lhw * ‖w₁ - w₂‖) :=
  ⟨fun H ↦ ⟨H.Lfx_pos, H.Lfx_lt_one, H.Lfu_nonneg, H.Lfw_nonneg, H.Lhx_nonneg, H.Lhw_nonneg,
      H.lip_f_x, H.lip_f_u, H.lip_f_w, H.lip_h_x, H.lip_h_w⟩,
    fun ⟨a, b, c, d, e, g, h1, h2, h3, h4, h5⟩ ↦ ⟨a, b, c, d, e, g, h1, h2, h3, h4, h5⟩⟩

/-- Fixed-input plant state transition `x ↦ f x u w` is contracting with constant `L_{f,x} < 1`. -/
theorem IsContractivePlant.contractingWith {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin r)) :
    ContractingWith (⟨Lfx, hPlant.Lfx_pos.le⟩ : ℝ≥0) (fun x ↦ f x u w) := by
  refine ⟨NNReal.coe_lt_coe.mp hPlant.Lfx_lt_one, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact hPlant.lip_f_x x₁ x₂ u w

/-- Steady-state map `x_ss(u, w)` solving `f(x_ss(u, w), u, w) = x_ss(u, w)`,
constructed via Banach's fixed-point theorem (`ContractingWith.fixedPoint`). -/
def steadyStateMap {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin n) :=
  (hPlant.contractingWith u w).fixedPoint (fun x ↦ f x u w)

theorem steadyStateMap_def {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin r)) :
    steadyStateMap hPlant u w = (hPlant.contractingWith u w).fixedPoint (fun x ↦ f x u w) := rfl

/-- Defining fixed-point equation `f(x_ss(u, w), u, w) = x_ss(u, w)`. -/
theorem steadyStateMap_fixedPt {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin r)) :
    f (steadyStateMap hPlant u w) u w = steadyStateMap hPlant u w :=
  (hPlant.contractingWith u w).fixedPoint_isFixedPt

/-- Uniqueness of the steady-state fixed point: any `x` with `f x u w = x` equals
`steadyStateMap hPlant u w`. -/
theorem steadyStateMap_unique {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {u : EuclideanSpace ℝ (Fin p)} {w : EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : f x u w = x) :
    steadyStateMap hPlant u w = x :=
  ((hPlant.contractingWith u w).fixedPoint_unique hx).symm

/-- Steady-state output map `y_ss(u, w) = h(x_ss(u, w), w)`. -/
def steadyStateOutput {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin q) :=
  h (steadyStateMap hPlant u w) w

/-- Defining formula for `steadyStateOutput`. -/
theorem steadyStateOutput_def {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin r)) :
    steadyStateOutput hPlant u w = h (steadyStateMap hPlant u w) w := rfl

/-- Lipschitz bound of `x_ss(u, ·)` in the disturbance `w`:
`‖x_ss(u, w₁) - x_ss(u, w₂)‖ ≤ (L_{f,w} / (1 - L_{f,x})) ‖w₁ - w₂‖`. -/
theorem norm_steadyStateMap_sub_right_le {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u : EuclideanSpace ℝ (Fin p)) (w₁ w₂ : EuclideanSpace ℝ (Fin r)) :
    ‖steadyStateMap hPlant u w₁ - steadyStateMap hPlant u w₂‖ ≤
      (Lfw / (1 - Lfx)) * ‖w₁ - w₂‖ := by
  have h1 := (hPlant.contractingWith u w₁).fixedPoint_lipschitz_in_map
    (hPlant.contractingWith u w₂) (C := Lfw * ‖w₁ - w₂‖) fun z ↦ by
      rw [dist_eq_norm]; exact hPlant.lip_f_w z u w₁ w₂
  rw [dist_eq_norm] at h1
  refine h1.trans_eq ?_
  change Lfw * ‖w₁ - w₂‖ / (1 - Lfx) = (Lfw / (1 - Lfx)) * ‖w₁ - w₂‖
  ring

/-- Lipschitz bound of `x_ss(·, w)` in the control input `u`:
`‖x_ss(u₁, w) - x_ss(u₂, w)‖ ≤ (L_{f,u} / (1 - L_{f,x})) ‖u₁ - u₂‖`. -/
theorem norm_steadyStateMap_sub_left_le {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u₁ u₂ : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin r)) :
    ‖steadyStateMap hPlant u₁ w - steadyStateMap hPlant u₂ w‖ ≤
      (Lfu / (1 - Lfx)) * ‖u₁ - u₂‖ := by
  have h1 := (hPlant.contractingWith u₁ w).fixedPoint_lipschitz_in_map
    (hPlant.contractingWith u₂ w) (C := Lfu * ‖u₁ - u₂‖) fun z ↦ by
      rw [dist_eq_norm]; exact hPlant.lip_f_u z u₁ u₂ w
  rw [dist_eq_norm] at h1
  refine h1.trans_eq ?_
  change Lfu * ‖u₁ - u₂‖ / (1 - Lfx) = (Lfu / (1 - Lfx)) * ‖u₁ - u₂‖
  ring

/-- Disturbance Lipschitz constant `L_{y_ss, w} = L_{h,w} + (L_{h,x} L_{f,w}) / (1 - L_{f,x})`. -/
def steadyStateOutputDisturbanceLip (Lfx Lfw Lhx Lhw : ℝ) : ℝ :=
  Lhw + (Lhx * Lfw) / (1 - Lfx)

theorem steadyStateOutputDisturbanceLip_def (Lfx Lfw Lhx Lhw : ℝ) :
    steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw = Lhw + (Lhx * Lfw) / (1 - Lfx) := rfl

/-- Nonnegativity of `steadyStateOutputDisturbanceLip`. -/
theorem steadyStateOutputDisturbanceLip_nonneg {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw) :
    0 ≤ steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw := by
  rw [steadyStateOutputDisturbanceLip]
  have h1 : 0 < 1 - Lfx := sub_pos.mpr hPlant.Lfx_lt_one
  have hLhx := hPlant.Lhx_nonneg; have hLfw := hPlant.Lfw_nonneg; have hLhw := hPlant.Lhw_nonneg
  positivity

/-- Lipschitz bound of `y_ss(u, ·)` in the disturbance `w`:
`‖y_ss(u, w₁) - y_ss(u, w₂)‖ ≤ L_{y_ss, w} ‖w₁ - w₂‖`. -/
theorem norm_steadyStateOutput_sub_right_le {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (u : EuclideanSpace ℝ (Fin p)) (w₁ w₂ : EuclideanSpace ℝ (Fin r)) :
    ‖steadyStateOutput hPlant u w₁ - steadyStateOutput hPlant u w₂‖ ≤
      steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw * ‖w₁ - w₂‖ := by
  rw [steadyStateOutput_def, steadyStateOutput_def, steadyStateOutputDisturbanceLip]
  have htri : ‖h (steadyStateMap hPlant u w₁) w₁ - h (steadyStateMap hPlant u w₂) w₂‖ ≤
      ‖h (steadyStateMap hPlant u w₁) w₁ - h (steadyStateMap hPlant u w₂) w₁‖ +
        ‖h (steadyStateMap hPlant u w₂) w₁ - h (steadyStateMap hPlant u w₂) w₂‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hx := hPlant.lip_h_x (steadyStateMap hPlant u w₁) (steadyStateMap hPlant u w₂) w₁
  have hw := hPlant.lip_h_w (steadyStateMap hPlant u w₂) w₁ w₂
  have hxss := norm_steadyStateMap_sub_right_le hPlant u w₁ w₂
  have hmul : Lhx * ‖steadyStateMap hPlant u w₁ - steadyStateMap hPlant u w₂‖ ≤
      Lhx * ((Lfw / (1 - Lfx)) * ‖w₁ - w₂‖) :=
    mul_le_mul_of_nonneg_left hxss hPlant.Lhx_nonneg
  calc
    ‖h (steadyStateMap hPlant u w₁) w₁ - h (steadyStateMap hPlant u w₂) w₂‖
        ≤ Lhx * ((Lfw / (1 - Lfx)) * ‖w₁ - w₂‖) + Lhw * ‖w₁ - w₂‖ := by linarith
    _ = (Lhw + Lhx * Lfw / (1 - Lfx)) * ‖w₁ - w₂‖ := by ring

/-- Continuity of `x_ss(u, w)` in `u` for fixed `w`. -/
theorem continuous_steadyStateMap_left {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (w : EuclideanSpace ℝ (Fin r)) :
    Continuous (fun u ↦ steadyStateMap hPlant u w) := by
  have h1 : 0 < 1 - Lfx := sub_pos.mpr hPlant.Lfx_lt_one
  have hK : 0 ≤ Lfu / (1 - Lfx) := div_nonneg hPlant.Lfu_nonneg h1.le
  refine (LipschitzWith.of_dist_le_mul (K := (⟨Lfu / (1 - Lfx), hK⟩ : ℝ≥0))
    fun u₁ u₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_steadyStateMap_sub_left_le hPlant u₁ u₂ w

/-- Continuity of `y_ss(u, w)` in `u` for fixed `w`. -/
theorem continuous_steadyStateOutput_left {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (w : EuclideanSpace ℝ (Fin r)) :
    Continuous (fun u ↦ steadyStateOutput hPlant u w) := by
  have h1 : 0 < 1 - Lfx := sub_pos.mpr hPlant.Lfx_lt_one
  have hK : 0 ≤ Lhx * (Lfu / (1 - Lfx)) :=
    mul_nonneg hPlant.Lhx_nonneg (div_nonneg hPlant.Lfu_nonneg h1.le)
  refine (LipschitzWith.of_dist_le_mul (K := (⟨Lhx * (Lfu / (1 - Lfx)), hK⟩ : ℝ≥0))
    fun u₁ u₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, steadyStateOutput_def, steadyStateOutput_def]
  calc
    ‖h (steadyStateMap hPlant u₁ w) w - h (steadyStateMap hPlant u₂ w) w‖
        ≤ Lhx * ‖steadyStateMap hPlant u₁ w - steadyStateMap hPlant u₂ w‖ := hPlant.lip_h_x _ _ w
    _ ≤ Lhx * ((Lfu / (1 - Lfx)) * ‖u₁ - u₂‖) :=
        mul_le_mul_of_nonneg_left (norm_steadyStateMap_sub_left_le hPlant u₁ u₂ w) hPlant.Lhx_nonneg
    _ = (⟨Lhx * (Lfu / (1 - Lfx)), hK⟩ : ℝ≥0) * ‖u₁ - u₂‖ := by simp [mul_assoc]

/-- Continuity of `u ↦ f x u w` for fixed `x, w`. -/
lemma continuous_plant_u {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin r)) :
    Continuous (fun u ↦ f x u w) := by
  refine (LipschitzWith.of_dist_le_mul (K := (⟨Lfu, hPlant.Lfu_nonneg⟩ : ℝ≥0))
    fun u₁ u₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact hPlant.lip_f_u x u₁ u₂ w

/-- Continuity of `(x, u) ↦ f x u w` for fixed `w`. -/
lemma continuous_plant_prod {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (w : EuclideanSpace ℝ (Fin r)) :
    Continuous (fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦ f p'.1 p'.2 w) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, u₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := Lfx + Lfu + 1
  have hM : 0 < M := by have := hPlant.Lfx_pos; have := hPlant.Lfu_nonneg; positivity
  refine ⟨ε / M, div_pos hε hM, fun ⟨x, u⟩ hxu ↦ ?_⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hxu
  have hx : ‖x - x₀‖ < ε / M := (le_max_left _ _).trans_lt hxu
  have hu : ‖u - u₀‖ < ε / M := (le_max_right _ _).trans_lt hxu
  rw [dist_eq_norm]
  calc
    ‖f x u w - f x₀ u₀ w‖
        ≤ ‖f x u w - f x₀ u w‖ + ‖f x₀ u w - f x₀ u₀ w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Lfx * ‖x - x₀‖ + Lfu * ‖u - u₀‖ := add_le_add (hPlant.lip_f_x x x₀ u w)
        (hPlant.lip_f_u x₀ u u₀ w)
    _ ≤ Lfx * (ε / M) + Lfu * (ε / M) := add_le_add
        (mul_le_mul_of_nonneg_left hx.le hPlant.Lfx_pos.le)
        (mul_le_mul_of_nonneg_left hu.le hPlant.Lfu_nonneg)
    _ < M * (ε / M) := by
        have : 0 < ε / M := div_pos hε hM
        dsimp only [M]; nlinarith
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Continuity of `x ↦ h x w` for fixed `w`. -/
lemma continuous_output_x {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (w : EuclideanSpace ℝ (Fin r)) :
    Continuous (fun x ↦ h x w) := by
  refine (LipschitzWith.of_dist_le_mul (K := (⟨Lhx, hPlant.Lhx_nonneg⟩ : ℝ≥0))
    fun x₁ x₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact hPlant.lip_h_x x₁ x₂ w

end SteadyState

/-! ### Coupled Feedback Optimization Rollout (Algorithm 4.1) -/

section FeedbackAlgorithm

/-- Joint state/input block `(x_{2k}, u_{2k})` at even iteration `2k` of the online two-point
feedback optimization scheme:
* `x_{2k+1} = f(x_{2k}, u_{2k}, w_{2k})`, `y_{2k+1} = h(x_{2k+1}, w_{2k})`,
* `u_{2k+1} = u_{2k} + δ_{2k} v_k`,
* `x_{2k+2} = f(x_{2k+1}, u_{2k+1}, w_{2k+1})`, `y_{2k+2} = h(x_{2k+2}, w_{2k+1})`,
* `u_{2k+2} = if Ψ(u_{2k+1}, y_{2k+2}) ≤ Ψ(u_{2k}, y_{2k+1}) then u_{2k+1} else u_{2k}`. -/
def feedbackEvenPair {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)
  | 0 => fun _ ↦ (x₀, u₀)
  | k + 1 => fun ω ↦
      let p_k := feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω
      let x_2k1 := f p_k.1 p_k.2 (w (2 * k))
      let y_2k1 := h x_2k1 (w (2 * k))
      let u_2k1 := p_k.2 + δ (2 * k) • v k ω
      let x_2k2 := f x_2k1 u_2k1 (w (2 * k + 1))
      let y_2k2 := h x_2k2 (w (2 * k + 1))
      (x_2k2, if Ψ u_2k1 y_2k2 ≤ Ψ p_k.2 y_2k1 then u_2k1 else p_k.2)

@[simp, grind =]
theorem feedbackEvenPair_zero {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    feedbackEvenPair f h Ψ w x₀ u₀ δ v 0 ω = (x₀, u₀) := rfl

@[simp, grind =]
theorem feedbackEvenPair_succ {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    feedbackEvenPair f h Ψ w x₀ u₀ δ v (k + 1) ω =
      let p_k := feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω
      let x_2k1 := f p_k.1 p_k.2 (w (2 * k))
      let y_2k1 := h x_2k1 (w (2 * k))
      let u_2k1 := p_k.2 + δ (2 * k) • v k ω
      let x_2k2 := f x_2k1 u_2k1 (w (2 * k + 1))
      let y_2k2 := h x_2k2 (w (2 * k + 1))
      (x_2k2, if Ψ u_2k1 y_2k2 ≤ Ψ p_k.2 y_2k1 then u_2k1 else p_k.2) := rfl

/-- Full plant state sequence `x_t` generated by the two-point feedback optimization scheme. -/
def feedbackState {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  let p_half := feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω
  if t % 2 = 0 then p_half.1 else f p_half.1 p_half.2 (w (t - 1))

theorem feedbackState_def {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    feedbackState f h Ψ w x₀ u₀ δ v t ω =
      let p_half := feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω
      if t % 2 = 0 then p_half.1 else f p_half.1 p_half.2 (w (t - 1)) := rfl

/-- Full control input sequence `u_t` generated by the two-point feedback optimization scheme. -/
def feedbackInput {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  let p_half := feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω
  if t % 2 = 0 then p_half.2 else p_half.2 + δ (t - 1) • v (t / 2) ω

theorem feedbackInput_def {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    feedbackInput f h Ψ w x₀ u₀ δ v t ω =
      let p_half := feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω
      if t % 2 = 0 then p_half.2 else p_half.2 + δ (t - 1) • v (t / 2) ω := rfl

/-- Transient plant output `y_{t+1} = h(f(x_t, u_t, w_t), w_t)` observed after applying `u_t`. -/
def feedbackNextOutput {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin q) :=
  h (f (feedbackState f h Ψ w x₀ u₀ δ v t ω) (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)) (w t)

theorem feedbackNextOutput_def {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    feedbackNextOutput f h Ψ w x₀ u₀ δ v t ω =
      h (f (feedbackState f h Ψ w x₀ u₀ δ v t ω)
        (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)) (w t) := rfl

/-- Online trajectory-dependent feedback oracle `Φ̃_t(ω, u) = Ψ(u, h(f(x_t(ω), u, w_t), w_t))`.
-/
def feedbackOracle {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (ω : Ω) (u : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Ψ u (h (f (feedbackState f h Ψ w x₀ u₀ δ v t ω) u (w t)) (w t))

theorem feedbackOracle_def {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (ω : Ω) (u : EuclideanSpace ℝ (Fin p)) :
    feedbackOracle f h Ψ w x₀ u₀ δ v t ω u =
      Ψ u (h (f (feedbackState f h Ψ w x₀ u₀ δ v t ω) u (w t)) (w t)) := rfl

@[simp, grind =]
theorem feedbackState_zero {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    feedbackState f h Ψ w x₀ u₀ δ v 0 ω = x₀ := by simp [feedbackState]

@[simp, grind =]
theorem feedbackInput_zero {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    feedbackInput f h Ψ w x₀ u₀ δ v 0 ω = u₀ := by simp [feedbackInput]

@[simp]
theorem feedbackState_two_mul {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    feedbackState f h Ψ w x₀ u₀ δ v (2 * k) ω =
      (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1 := by simp [feedbackState]

@[simp]
theorem feedbackInput_two_mul {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    feedbackInput f h Ψ w x₀ u₀ δ v (2 * k) ω =
      (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 := by simp [feedbackInput]

/-- Odd-step state transition `x_{2k+1} = f(x_{2k}, u_{2k}, w_{2k})`. -/
theorem feedbackState_two_mul_add_one {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    feedbackState f h Ψ w x₀ u₀ δ v (2 * k + 1) ω =
      f (feedbackState f h Ψ w x₀ u₀ δ v (2 * k) ω)
        (feedbackInput f h Ψ w x₀ u₀ δ v (2 * k) ω) (w (2 * k)) := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [feedbackState, feedbackInput, hmod, hdiv]

/-- Odd-step input perturbation `u_{2k+1} = u_{2k} + δ_{2k} v_k`. -/
theorem feedbackInput_two_mul_add_one {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    feedbackInput f h Ψ w x₀ u₀ δ v (2 * k + 1) ω =
      feedbackInput f h Ψ w x₀ u₀ δ v (2 * k) ω + δ (2 * k) • v k ω := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [feedbackInput, hmod, hdiv]

/-- Odd-step state transition for general odd index `t` (`t % 2 ≠ 0`):
`x_t = f(x_{2(t/2)}, u_{2(t/2)}, w_{t-1})`. -/
theorem feedbackState_of_odd {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) {t : ℕ} (ht : t % 2 ≠ 0) (ω : Ω) :
    feedbackState f h Ψ w x₀ u₀ δ v t ω =
      f (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).1
        (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 (w (t - 1)) := by
  simp [feedbackState, ht]

/-- Even-step state for general even index `t` (`t % 2 = 0`). -/
theorem feedbackState_of_even {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) {t : ℕ} (ht : t % 2 = 0) (ω : Ω) :
    feedbackState f h Ψ w x₀ u₀ δ v t ω =
      (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).1 := by
  simp [feedbackState, ht]

/-- Even-step input for general even index `t` (`t % 2 = 0`). -/
theorem feedbackInput_of_even {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) {t : ℕ} (ht : t % 2 = 0) (ω : Ω) :
    feedbackInput f h Ψ w x₀ u₀ δ v t ω =
      (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 := by
  simp [feedbackInput, ht]

/-- Odd-step input for general odd index `t` (`t % 2 ≠ 0`). -/
theorem feedbackInput_of_odd {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) {t : ℕ} (ht : t % 2 ≠ 0) (ω : Ω) :
    feedbackInput f h Ψ w x₀ u₀ δ v t ω =
      (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 + δ (t - 1) • v (t / 2) ω := by
  simp [feedbackInput, ht]

/-- Plant state update for all `t`: `x_{t+1} = f(x_t, u_t, w_t)`. -/
theorem feedbackState_succ {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    feedbackState f h Ψ w x₀ u₀ δ v (t + 1) ω =
      f (feedbackState f h Ψ w x₀ u₀ δ v t ω) (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t) := by
  by_cases hmod : t % 2 = 0
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    exact feedbackState_two_mul_add_one f h Ψ w x₀ u₀ δ v k ω
  · have ht : t = 2 * (t / 2) + 1 := by omega
    rw [ht, show 2 * (t / 2) + 1 + 1 = 2 * (t / 2 + 1) by ring,
      feedbackState_two_mul, feedbackEvenPair_succ, feedbackState_two_mul_add_one,
      feedbackInput_two_mul_add_one, feedbackState_two_mul, feedbackInput_two_mul]

/-- The inputs `u_t` generated by the feedback optimization rollout agree identically with the
two-point direct-search rollout `twoPointDSIterate (feedbackOracle ...)`. -/
theorem feedbackInput_eq_twoPointDSIterate {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    feedbackInput f h Ψ w x₀ u₀ δ v t ω =
      twoPointDSIterate (feedbackOracle f h Ψ w x₀ u₀ δ v) u₀ δ v t ω := by
  have heven : ∀ k,
      (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 =
        twoPointDSEven (feedbackOracle f h Ψ w x₀ u₀ δ v) u₀ δ v k ω := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [feedbackEvenPair_succ, twoPointDSEven_succ]
      dsimp only
      have hx2k : (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1 =
          feedbackState f h Ψ w x₀ u₀ δ v (2 * k) ω :=
        (feedbackState_two_mul f h Ψ w x₀ u₀ δ v k ω).symm
      have hx2k1 : f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
            (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k)) =
          feedbackState f h Ψ w x₀ u₀ δ v (2 * k + 1) ω := by
        rw [feedbackState_two_mul_add_one, feedbackState_two_mul, feedbackInput_two_mul]
      have hcond :
          (Ψ ((feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω)
              (h (f (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
                (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k)))
                ((feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω)
                (w (2 * k + 1))) (w (2 * k + 1))) ≤
            Ψ (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2
              (h (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
                (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k))) (w (2 * k)))) ↔
          (feedbackOracle f h Ψ w x₀ u₀ δ v (2 * k + 1) ω
              (twoPointDSEven (feedbackOracle f h Ψ w x₀ u₀ δ v) u₀ δ v k ω +
                δ (2 * k) • v k ω) ≤
            feedbackOracle f h Ψ w x₀ u₀ δ v (2 * k) ω
              (twoPointDSEven (feedbackOracle f h Ψ w x₀ u₀ δ v) u₀ δ v k ω)) := by
        dsimp only [feedbackOracle]
        rw [← ih, ← hx2k, ← hx2k1]
      split_ifs with h1 h2 h2
      · rw [ih]
      · exact (h2 (hcond.mp h1)).elim
      · exact (h1 (hcond.mpr h2)).elim
      · exact ih
  by_cases hmod : t % 2 = 0
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    rw [feedbackInput_two_mul, twoPointDSIterate_two_mul, heven k]
  · have ht : t = 2 * (t / 2) + 1 := by omega
    rw [ht, feedbackInput_two_mul_add_one, feedbackInput_two_mul,
      twoPointDSIterate_two_mul_add_one, twoPointDSIterate_two_mul, heven (t / 2)]

/-- `blockSigma` measurability of `feedbackEvenPair` (`k`-th step depends only on
`v_0, ..., v_{k-1}`). -/
private lemma measurable_feedbackEvenPair {Ω : Type*} {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) :
    ∀ k, Measurable[TauCeti.Probability.blockSigma v (Set.Iio k)]
      (feedbackEvenPair f h Ψ w x₀ u₀ δ v k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let m₁ := TauCeti.Probability.blockSigma v (Set.Iio k)
    let m₂ := TauCeti.Probability.blockSigma v (Set.Iio (k + 1))
    have hle : m₁ ≤ m₂ :=
      TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Nat.le_succ k))
    have hpk : Measurable[m₂] (feedbackEvenPair f h Ψ w x₀ u₀ δ v k) := ih.mono hle le_rfl
    have hvk : Measurable[m₂] (v k) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := v)
        (Set.mem_Iio.mpr (Nat.lt_succ_self k))
    let _ := m₂
    have hx2k : Measurable fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1 :=
      measurable_fst.comp hpk
    have hu2k : Measurable fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 :=
      measurable_snd.comp hpk
    have hx2k1 : Measurable fun ω ↦
        f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k)) :=
      (continuous_plant_prod hPlant (w (2 * k))).measurable.comp hpk
    have hy2k1 : Measurable fun ω ↦
        h (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k))) (w (2 * k)) :=
      (continuous_output_x hPlant (w (2 * k))).measurable.comp hx2k1
    have hu2k1 : Measurable fun ω ↦
        (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω :=
      hu2k.add (hvk.const_smul (δ (2 * k)))
    have hx2k2 : Measurable fun ω ↦
        f (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k)))
          ((feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω) (w (2 * k + 1)) :=
      (continuous_plant_prod hPlant (w (2 * k + 1))).measurable.comp (hx2k1.prodMk hu2k1)
    have hy2k2 : Measurable fun ω ↦
        h (f (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k)))
          ((feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω) (w (2 * k + 1)))
          (w (2 * k + 1)) :=
      (continuous_output_x hPlant (w (2 * k + 1))).measurable.comp hx2k2
    have hΨ1 : Measurable fun ω ↦
        Ψ ((feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω)
          (h (f (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
            (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k)))
            ((feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω) (w (2 * k + 1)))
            (w (2 * k + 1))) :=
      hΨ_cont.measurable.comp (hu2k1.prodMk hy2k2)
    have hΨ0 : Measurable fun ω ↦
        Ψ (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2
          (h (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
            (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k))) (w (2 * k))) :=
      hΨ_cont.measurable.comp (hu2k.prodMk hy2k1)
    have hu2k2 : Measurable fun ω ↦
        if Ψ ((feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω)
            (h (f (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
              (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k)))
              ((feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω) (w (2 * k + 1)))
              (w (2 * k + 1))) ≤
            Ψ (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2
              (h (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).1
                (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 (w (2 * k))) (w (2 * k)))
        then (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 + δ (2 * k) • v k ω
        else (feedbackEvenPair f h Ψ w x₀ u₀ δ v k ω).2 :=
      Measurable.ite (measurableSet_le hΨ1 hΨ0) hu2k1 hu2k
    exact hx2k2.prodMk hu2k2

/-- Measurability of `feedbackState ... t` for `blockSigma v (Set.Iio (t / 2))` when `t` is even,
and `blockSigma v (Set.Iio (t / 2))` as well when `t` is odd
(`x_{2k+1} = f(x_{2k}, u_{2k}, w_{2k})`). -/
private lemma measurable_feedbackState_block {Ω : Type*} {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    Measurable[TauCeti.Probability.blockSigma v (Set.Iio (t / 2))]
      (feedbackState f h Ψ w x₀ u₀ δ v t) := by
  let _ := TauCeti.Probability.blockSigma v (Set.Iio (t / 2))
  have hp := measurable_feedbackEvenPair hPlant hΨ_cont w x₀ u₀ δ v (t / 2)
  by_cases hmod : t % 2 = 0
  · have hrew : feedbackState f h Ψ w x₀ u₀ δ v t =
        fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).1 := by
      ext ω; simp [feedbackState, hmod]
    rw [hrew]
    exact measurable_fst.comp hp
  · have hrew : feedbackState f h Ψ w x₀ u₀ δ v t = fun ω ↦
        f (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 (w (t - 1)) := by
      ext ω; simp [feedbackState, hmod]
    rw [hrew]
    exact (continuous_plant_prod hPlant (w (t - 1))).measurable.comp hp

/-- Joint measurability of `Function.uncurry (feedbackOracle ... t)` on
`(blockSigma v (Set.Iio (t / 2))).prod inferInstance`. -/
private lemma measurable_feedbackOracle_block {Ω : Type*} {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    Measurable[(TauCeti.Probability.blockSigma v (Set.Iio (t / 2))).prod inferInstance]
      (Function.uncurry (feedbackOracle f h Ψ w x₀ u₀ δ v t)) := by
  let m := TauCeti.Probability.blockSigma v (Set.Iio (t / 2))
  have hx : @Measurable Ω (EuclideanSpace ℝ (Fin n)) m inferInstance
      (feedbackState f h Ψ w x₀ u₀ δ v t) :=
    measurable_feedbackState_block hPlant hΨ_cont w x₀ u₀ δ v t
  let _ : MeasurableSpace Ω := m
  have hx_prod : Measurable fun q' : Ω × EuclideanSpace ℝ (Fin p) ↦
      feedbackState f h Ψ w x₀ u₀ δ v t q'.1 :=
    hx.comp (@measurable_fst Ω (EuclideanSpace ℝ (Fin p)) m inferInstance)
  have hu_prod : Measurable fun q' : Ω × EuclideanSpace ℝ (Fin p) ↦ q'.2 :=
    @measurable_snd Ω (EuclideanSpace ℝ (Fin p)) m inferInstance
  have hf_prod : Measurable fun q' : Ω × EuclideanSpace ℝ (Fin p) ↦
      f (feedbackState f h Ψ w x₀ u₀ δ v t q'.1) q'.2 (w t) :=
    (continuous_plant_prod hPlant (w t)).measurable.comp (hx_prod.prodMk hu_prod)
  have hh_prod : Measurable fun q' : Ω × EuclideanSpace ℝ (Fin p) ↦
      h (f (feedbackState f h Ψ w x₀ u₀ δ v t q'.1) q'.2 (w t)) (w t) :=
    (continuous_output_x hPlant (w t)).measurable.comp hf_prod
  exact hΨ_cont.measurable.comp (hu_prod.prodMk hh_prod)

end FeedbackAlgorithm

/-! ### Lemma 4.7, Corollary 4.10, and Corollary 4.11 (Section 4.3) -/

section FeedbackAnalysis

/-- Temporal drift bound for contractive feedback optimization: under `IsContractivePlant` and
`L_{Ψ,y}`-Lipschitzness of `Ψ(u, ·)`, `d_t ≤ L_{Ψ,y} L_{y_ss,w} ‖w_{t+1} - w_t‖`. -/
theorem feedback_drift_le {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (t : ℕ) :
    let Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ :=
      fun s u ↦ Ψ u (steadyStateOutput hPlant u (w s))
    BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|) ∧
      oneStepDrift Φ t ≤
        LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw * ‖w (t + 1) - w t‖ := by
  intro Φ
  have hpt : ∀ u : EuclideanSpace ℝ (Fin p), |Φ (t + 1) u - Φ t u| ≤
      LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw * ‖w (t + 1) - w t‖ := fun u ↦ by
    dsimp only [Φ]
    have h1 := hΨ_lip u (steadyStateOutput hPlant u (w (t + 1))) (steadyStateOutput hPlant u (w t))
    have h2 := norm_steadyStateOutput_sub_right_le hPlant u (w (t + 1)) (w t)
    calc
      |Ψ u (steadyStateOutput hPlant u (w (t + 1))) - Ψ u (steadyStateOutput hPlant u (w t))|
          ≤ LΨy * ‖steadyStateOutput hPlant u (w (t + 1)) - steadyStateOutput hPlant u (w t)‖ := h1
      _ ≤ LΨy * (steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw * ‖w (t + 1) - w t‖) :=
          mul_le_mul_of_nonneg_left h2 hLΨy
      _ = LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw * ‖w (t + 1) - w t‖ := by ring
  refine ⟨⟨_, Set.forall_mem_range.mpr hpt⟩, ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  exact hpt u

/-- Pointwise oracle-error bound along the trajectory `(u_t, x_t)`:
`|Φ̃_t(u_t) - Φ_t(u_t)| ≤ L_{Ψ,y} ‖y_{t+1} - y_ss(u_t, w_t)‖`. -/
theorem feedback_oracle_error_le {Ω : Type*} {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    |feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) -
        Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
          (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t))| ≤
      LΨy * ‖feedbackNextOutput f h Ψ w x₀ u₀ δ v t ω -
        steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)‖ :=
  hΨ_lip _ _ _

/-- Cumulative feedback oracle error `B_T^{fo} = ∑_{t=0}^{T-1} E[|Φ̃_t(u_t) - Φ_t(u_t)|]`. -/
def feedbackCumOracleError {Ω : Type*} [MeasurableSpace Ω] {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (P : Measure Ω) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, ∫ ω,
    |feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) -
      Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
        (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t))| ∂P

theorem feedbackCumOracleError_def {Ω : Type*} [MeasurableSpace Ω] {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (P : Measure Ω) (T : ℕ) :
    feedbackCumOracleError f h hPlant Ψ w x₀ u₀ δ v P T =
      ∑ t ∈ Finset.range T, ∫ ω,
        |feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) -
          Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
            (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t))| ∂P := rfl

private lemma integrable_feedback_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {δ : ℕ → ℝ} {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    {μ : ℕ → Ω → ℝ}
    (hμ_int : ∀ t, Integrable (μ t) P)
    (hμ_bound : ∀ t ω, ‖feedbackNextOutput f h Ψ w x₀ u₀ δ v t ω -
      steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)‖ ≤ μ t ω)
    (t : ℕ) :
    Integrable (fun ω ↦
      |feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) -
        Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
          (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t))|) P := by
  have hm_even : ∀ k, Measurable (feedbackEvenPair f h Ψ w x₀ u₀ δ v k) := fun k ↦
    (measurable_feedbackEvenPair hPlant hΨ_cont w x₀ u₀ δ v k).mono
      (TauCeti.Probability.blockSigma_le _ fun i _ ↦ hv_meas i) le_rfl
  have hu_meas : Measurable (feedbackInput f h Ψ w x₀ u₀ δ v t) := by
    by_cases hmod : t % 2 = 0
    · have hrew : feedbackInput f h Ψ w x₀ u₀ δ v t =
          fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 := by
        ext ω; simp [feedbackInput, hmod]
      rw [hrew]
      exact measurable_snd.comp (hm_even (t / 2))
    · have hrew : feedbackInput f h Ψ w x₀ u₀ δ v t =
          fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 +
            δ (t - 1) • v (t / 2) ω := by
        ext ω; simp [feedbackInput, hmod]
      rw [hrew]
      exact (measurable_snd.comp (hm_even (t / 2))).add ((hv_meas (t / 2)).const_smul (δ (t - 1)))
  have hx_meas : Measurable (feedbackState f h Ψ w x₀ u₀ δ v t) :=
    (measurable_feedbackState_block hPlant hΨ_cont w x₀ u₀ δ v t).mono
      (TauCeti.Probability.blockSigma_le _ fun i _ ↦ hv_meas i) le_rfl
  have hΦtilde_meas : Measurable fun ω ↦
      feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) := by
    dsimp only [feedbackOracle]
    have hf_m : Measurable fun ω ↦
        f (feedbackState f h Ψ w x₀ u₀ δ v t ω) (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t) :=
      (continuous_plant_prod hPlant (w t)).measurable.comp (hx_meas.prodMk hu_meas)
    have hh_m : Measurable fun ω ↦
        h (f (feedbackState f h Ψ w x₀ u₀ δ v t ω)
          (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)) (w t) :=
      (continuous_output_x hPlant (w t)).measurable.comp hf_m
    exact hΨ_cont.measurable.comp (hu_meas.prodMk hh_m)
  have hΦ_meas : Measurable fun ω ↦
      Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
        (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)) := by
    have hy_m : Measurable fun ω ↦
        steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t) :=
      (continuous_steadyStateOutput_left hPlant (w t)).measurable.comp hu_meas
    exact hΨ_cont.measurable.comp (hu_meas.prodMk hy_m)
  refine ((hμ_int t).const_mul LΨy).mono'
    ((continuous_abs.measurable.comp (hΦtilde_meas.sub hΦ_meas)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact (feedback_oracle_error_le hPlant hΨ_lip w x₀ u₀ δ v t ω).trans
    (mul_le_mul_of_nonneg_left (hμ_bound t ω) hLΨy)

private lemma measurable_feedbackOracle_even_odd {Ω : Type*} {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ)) (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) :
    (∀ k, Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
      (Function.uncurry (feedbackOracle f h Ψ w x₀ u₀ δ v (2 * k)))) ∧
    (∀ k, Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
      (Function.uncurry (feedbackOracle f h Ψ w x₀ u₀ δ v (2 * k + 1)))) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have hmeas := measurable_feedbackOracle_block hPlant hΨ_cont w x₀ u₀ δ v (2 * k)
    rwa [show (2 * k) / 2 = k by omega] at hmeas
  · have hmeas := measurable_feedbackOracle_block hPlant hΨ_cont w x₀ u₀ δ v (2 * k + 1)
    rwa [show (2 * k + 1) / 2 = k by omega] at hmeas

private lemma feedback_cumDrift_le {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ} (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ} (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w : ℕ → EuclideanSpace ℝ (Fin r)) (T : ℕ) :
    cumDrift (fun s u ↦ Ψ u (steadyStateOutput hPlant u (w s))) T ≤
      LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
        ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ := by
  rw [cumDrift_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ (feedback_drift_le hPlant hLΨy hΨ_lip w t).2

/-- Stationarity bound for the two-point feedback optimization rollout under plant contractivity,
terminal-cost regularity, and trajectory output-mismatch bounds
`‖y_{t+1} - y_ss(u_t, w_t)‖ ≤ μ_t`. -/
theorem two_point_fo_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy LGrad Φlow : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad
      (fun u ↦ Ψ u (steadyStateOutput hPlant u (w t))) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Ψ u (steadyStateOutput hPlant u (w t)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {μ : ℕ → Ω → ℝ}
    (hμ_int : ∀ t, Integrable (μ t) P)
    (hμ_bound : ∀ t ω, ‖feedbackNextOutput f h Ψ w x₀ u₀ δ v t ω -
      steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)‖ ≤ μ t ω)
    {T : ℕ} (hTeven : Even T) :
    (1 / √(2 * Real.pi * p)) * ∑ t ∈ evenIndices T, δ t * ∫ ω,
        ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P ≤
      Ψ u₀ (steadyStateOutput hPlant u₀ (w 0)) - Φlow +
        (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
          ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ +
        2 * LΨy * ∑ t ∈ Finset.range T, ∫ ω, μ t ω ∂P := by
  let Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ := fun s u ↦ Ψ u (steadyStateOutput hPlant u (w s))
  let Φtilde := feedbackOracle f h Ψ w x₀ u₀ δ v
  have hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|) := fun t ↦
    (feedback_drift_le hPlant hLΨy hΨ_lip w t).1
  obtain ⟨hΦtilde_even, hΦtilde_odd⟩ :=
    measurable_feedbackOracle_even_odd hPlant hΨ_cont w x₀ u₀ δ v
  have herr_int : ∀ t < T, Integrable (fun ω ↦
      |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
        Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)|) P := fun t _ ↦ by
    have heq : (fun ω ↦ |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
        Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)|) = fun ω ↦
        |feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) -
          Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
            (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t))| := by
      ext ω; simp [Φ, Φtilde, ← feedbackInput_eq_twoPointDSIterate]
    rw [heq]
    exact integrable_feedback_error hPlant hΨ_cont hLΨy hΨ_lip w x₀ u₀ hv_meas hμ_int hμ_bound t
  have htraj := two_point_tv_inexact_trajectory_bound hSmooth hLow hd_bdd Φtilde u₀ hδ
    hv_meas hv_indep hv_law hΦtilde_even hΦtilde_odd hTeven herr_int
  have hlhs : ∑ t ∈ evenIndices T, δ t * ∫ ω,
        ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ ∂P =
      ∑ t ∈ evenIndices T, δ t * ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have heq : twoPointDSIterate Φtilde u₀ δ v t ω = feedbackInput f h Ψ w x₀ u₀ δ v t ω :=
      (feedbackInput_eq_twoPointDSIterate f h Ψ w x₀ u₀ δ v t ω).symm
    change ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ =
      ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖
    rw [heq]
  rw [hlhs] at htraj
  have hdrift_sum := feedback_cumDrift_le hPlant hLΨy hΨ_lip w T
  have herr_sum : ∑ t ∈ Finset.range T, ∫ ω,
        |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
          Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)| ∂P ≤
      LΨy * ∑ t ∈ Finset.range T, ∫ ω, μ t ω ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hi := herr_int t (Finset.mem_range.mp ht)
    calc
      ∫ ω, |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
            Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)| ∂P
          ≤ ∫ ω, LΨy * μ t ω ∂P := by
          refine integral_mono hi ((hμ_int t).const_mul LΨy) fun ω ↦ ?_
          have heq1 : twoPointDSIterate Φtilde u₀ δ v t ω = feedbackInput f h Ψ w x₀ u₀ δ v t ω :=
            (feedbackInput_eq_twoPointDSIterate f h Ψ w x₀ u₀ δ v t ω).symm
          rw [heq1]
          exact (feedback_oracle_error_le hPlant hΨ_lip w x₀ u₀ δ v t ω).trans
            (mul_le_mul_of_nonneg_left (hμ_bound t ω) hLΨy)
      _ = LΨy * ∫ ω, μ t ω ∂P := integral_const_mul _ _
  change (1 / √(2 * Real.pi * p)) *
      ∑ t ∈ evenIndices T, δ t * ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P ≤
    Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 + 2 * cumDrift Φ T +
      2 * ∑ t ∈ Finset.range T, ∫ ω,
        |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
          Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)| ∂P at htraj
  dsimp only [Φ] at htraj ⊢
  linarith

/-- Minimum expected gradient norm over `[T]_2` for the two-point feedback optimization rollout.
-/
theorem two_point_fo_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy LGrad Φlow : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad
      (fun u ↦ Ψ u (steadyStateOutput hPlant u (w t))) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Ψ u (steadyStateOutput hPlant u (w t)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {μ : ℕ → Ω → ℝ}
    (hμ_int : ∀ t, Integrable (μ t) P)
    (hμ_bound : ∀ t ω, ‖feedbackNextOutput f h Ψ w x₀ u₀ δ v t ω -
      steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)‖ ≤ μ t ω)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (hδ_sum : 0 < ∑ t ∈ evenIndices T, δ t) :
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P) ≤
      (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, δ t) *
        (Ψ u₀ (steadyStateOutput hPlant u₀ (w 0)) - Φlow +
          (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
          2 * LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
            ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ +
          2 * LΨy * ∑ t ∈ Finset.range T, ∫ ω, μ t ω ∂P) := by
  let m := (evenIndices T).inf' (evenIndices_nonempty hT)
    (fun t ↦ ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P)
  have hmin_le : m * ∑ t ∈ evenIndices T, δ t ≤
      ∑ t ∈ evenIndices T, δ t * ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [mul_comm m (δ t)]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ ht) (hδ t)
  have hbound := two_point_fo_bound hPlant hΨ_cont hLΨy hΨ_lip w gradΦ hSmooth hLow x₀ u₀ hδ
    hv_meas hv_indep hv_law hμ_int hμ_bound hTeven
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsq_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hsum_le : ∑ t ∈ evenIndices T,
        δ t * ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P ≤
      √(2 * Real.pi * p) * (Ψ u₀ (steadyStateOutput hPlant u₀ (w 0)) - Φlow +
        (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
          ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ +
        2 * LΨy * ∑ t ∈ Finset.range T, ∫ ω, μ t ω ∂P) := by
    rw [one_div, inv_mul_le_iff₀ hsq_pos] at hbound; exact hbound
  have hm_le := hmin_le.trans hsum_le
  rw [← le_div_iff₀ hδ_sum] at hm_le
  exact hm_le.trans_eq (by ring)

/-- Pure real-analytic complexity reduction from any trajectory-level diminishing-probing
stationarity inequality to `≤ ε`. -/
theorem diminishing_complexity_of_min_bound {p : ℕ} [NeZero p]
    {LGrad gap err ε lhs : ℝ} {T : ℕ}
    (hL_nonneg : 0 ≤ LGrad) (hgap_nonneg : 0 ≤ gap) (herr_nonneg : 0 ≤ err)
    (hε : 0 < ε) (hTeven : Even T) (hT : 2 ≤ T)
    (hmin : lhs ≤ (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t) *
        (gap + (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 + err))
    (herr_le : err ≤ ε * √(T : ℝ) / (2 * (√2 + 1) * √(2 * Real.pi * p)))
    (hT_gap : 2 * Real.pi * p * (√2 + 1) ^ 2 * (4 * gap + LGrad) ^ 2 / ε ^ 2 ≤ (T : ℝ))
    (hT_log : 8 * Real.pi * p * (√2 + 1) ^ 2 * LGrad ^ 2 / ε ^ 2 *
      (Real.log (2 * (√2 + 1) * √(2 * Real.pi * p) * LGrad / ε)) ^ 2 ≤ (T : ℝ)) :
    lhs ≤ ε := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsq_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsum_ge := sum_diminishingRatio_ge hTeven hT
  have hsum_sq := sum_diminishingRatio_sq_le hT
  have hnum_nonneg : 0 ≤ gap + (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 +
      err := by
    have hs : 0 ≤ ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  have hden_le : √(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t ≤
      √(2 * Real.pi * p) * (√2 + 1) / √(T : ℝ) := by
    have hinv : (∑ t ∈ evenIndices T, diminishingRatio t)⁻¹ ≤
        (√(T : ℝ) / (√2 + 1))⁻¹ :=
      inv_anti₀ (by positivity) hsum_ge
    calc
      √(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t
          = √(2 * Real.pi * p) * (∑ t ∈ evenIndices T, diminishingRatio t)⁻¹ := div_eq_mul_inv _ _
      _ ≤ √(2 * Real.pi * p) * (√(T : ℝ) / (√2 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hsq_pos.le
      _ = √(2 * Real.pi * p) * (√2 + 1) / √(T : ℝ) := by field_simp
  have hsplit1 : (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t) *
      (gap + (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 + err) ≤
      (√(2 * Real.pi * p) * (√2 + 1) / √(T : ℝ)) *
        (gap + (LGrad / 4) * (1 + (1 / 2) * Real.log T) + err) := by
    have h1 := mul_le_mul_of_nonneg_right hden_le hnum_nonneg
    have h2 : gap + (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 + err ≤
        gap + (LGrad / 4) * (1 + (1 / 2) * Real.log T) + err := by
      nlinarith [hsum_sq, hL_nonneg]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hdecomp : (√(2 * Real.pi * p) * (√2 + 1) / √(T : ℝ)) *
      (gap + (LGrad / 4) * (1 + (1 / 2) * Real.log T) + err) =
      √(2 * Real.pi * p) * (√2 + 1) * (4 * gap + LGrad) / (4 * √(T : ℝ)) +
      √(2 * Real.pi * p) * (√2 + 1) * (LGrad / 8) * (Real.log T / √(T : ℝ)) +
      √(2 * Real.pi * p) * (√2 + 1) * err / √(T : ℝ) := by
    ring
  have hterm1 : √(2 * Real.pi * p) * (√2 + 1) * (4 * gap + LGrad) / (4 * √(T : ℝ)) ≤
      ε / 4 := by
    have hsq : (√(2 * Real.pi * p) * (√2 + 1) * (4 * gap + LGrad) / ε) ^ 2 ≤ (T : ℝ) := by
      have hsq2 : √(2 * Real.pi * p) ^ 2 = 2 * Real.pi * p := Real.sq_sqrt (by positivity)
      calc
        (√(2 * Real.pi * p) * (√2 + 1) * (4 * gap + LGrad) / ε) ^ 2
            = 2 * Real.pi * p * (√2 + 1) ^ 2 * (4 * gap + LGrad) ^ 2 / ε ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, hsq2]
        _ ≤ (T : ℝ) := hT_gap
    have hle_sqrt := Real.le_sqrt_of_sq_le hsq
    rw [div_le_iff₀ (by positivity)]
    have h1 : √(2 * Real.pi * p) * (√2 + 1) * (4 * gap + LGrad) ≤ √(T : ℝ) * ε :=
      (div_le_iff₀ hε).mp hle_sqrt
    linarith
  have hterm2 : √(2 * Real.pi * p) * (√2 + 1) * (LGrad / 8) * (Real.log T / √(T : ℝ)) ≤
      ε / 4 := by
    rcases eq_or_lt_of_le hL_nonneg with rfl | hL_pos
    · simp only [zero_div, mul_zero, zero_mul]
      linarith
    · let M : ℝ := 2 * (√2 + 1) * √(2 * Real.pi * p) * LGrad / ε
      have hM_pos : 0 < M := by positivity
      have hM_sq : M ^ 2 * (Real.log M) ^ 2 ≤ (T : ℝ) := by
        have hsq2 : √(2 * Real.pi * p) ^ 2 = 2 * Real.pi * p := Real.sq_sqrt (by positivity)
        have heq : M ^ 2 = 8 * Real.pi * p * (√2 + 1) ^ 2 * LGrad ^ 2 / ε ^ 2 := by
          dsimp only [M]
          rw [div_pow, mul_pow, mul_pow, mul_pow, hsq2]
          ring
        rw [heq]
        exact hT_log
      have hlog_le := log_div_sqrt_le_of_mul_log_le hM_pos hT_pos hM_sq
      have hcoeff : √(2 * Real.pi * p) * (√2 + 1) * (LGrad / 8) = M * ε / 16 := by
        dsimp only [M]; field_simp; ring
      rw [hcoeff]
      calc
        M * ε / 16 * (Real.log T / √(T : ℝ)) ≤ M * ε / 16 * (4 / M) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = ε / 4 := by field_simp; ring
  have hterm3 : √(2 * Real.pi * p) * (√2 + 1) * err / √(T : ℝ) ≤ ε / 2 := by
    have hmul : √(2 * Real.pi * p) * (√2 + 1) * err / √(T : ℝ) ≤
        √(2 * Real.pi * p) * (√2 + 1) * (ε * √(T : ℝ) / (2 * (√2 + 1) * √(2 * Real.pi * p))) /
          √(T : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hsqrtT_pos.le
      exact mul_le_mul_of_nonneg_left herr_le (by positivity)
    exact hmul.trans_eq (by field_simp)
  linarith

/-- Iteration complexity of the two-point feedback optimization rollout under diminishing probing
ratio `δ_t = 1 / √(t + 1)`. -/
theorem two_point_fo_diminishing_complexity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy LGrad Φlow : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad
      (fun u ↦ Ψ u (steadyStateOutput hPlant u (w t))) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Ψ u (steadyStateOutput hPlant u (w t)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {μ : ℕ → Ω → ℝ}
    (hμ_int : ∀ t, Integrable (μ t) P)
    (hμ_bound : ∀ t ω, ‖feedbackNextOutput f h Ψ w x₀ u₀ diminishingRatio v t ω -
      steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ diminishingRatio v t ω) (w t)‖ ≤
      μ t ω)
    {ε : ℝ} (hε : 0 < ε)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (hE : 2 * LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
        ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ +
        2 * LΨy * ∑ t ∈ Finset.range T, ∫ ω, μ t ω ∂P ≤
      ε * √(T : ℝ) / (2 * (√2 + 1) * √(2 * Real.pi * p)))
    (hT_gap : 2 * Real.pi * p * (√2 + 1) ^ 2 *
      (4 * (Ψ u₀ (steadyStateOutput hPlant u₀ (w 0)) - Φlow) + LGrad) ^ 2 / ε ^ 2 ≤ (T : ℝ))
    (hT_log : 8 * Real.pi * p * (√2 + 1) ^ 2 * LGrad ^ 2 / ε ^ 2 *
      (Real.log (2 * (√2 + 1) * √(2 * Real.pi * p) * LGrad / ε)) ^ 2 ≤ (T : ℝ)) :
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ diminishingRatio v t ω)‖ ∂P) ≤ ε := by
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsum_pos : 0 < ∑ t ∈ evenIndices T, diminishingRatio t :=
    lt_of_lt_of_le (by positivity) (sum_diminishingRatio_ge hTeven hT)
  have hmin := two_point_fo_min hPlant hΨ_cont hLΨy hΨ_lip w gradΦ hSmooth hLow x₀ u₀
    diminishingRatio_nonneg hv_meas hv_indep hv_law hμ_int hμ_bound hTeven hT hsum_pos
  have herr_nonneg : 0 ≤ 2 * LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
      ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ +
      2 * LΨy * ∑ t ∈ Finset.range T, ∫ ω, μ t ω ∂P := by
    have hL_yss := steadyStateOutputDisturbanceLip_nonneg hPlant
    have hw_nn : 0 ≤ ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hμ_nn : 0 ≤ ∑ t ∈ Finset.range T, ∫ ω, μ t ω ∂P := by
      refine Finset.sum_nonneg fun t _ ↦ ?_
      exact integral_nonneg fun ω ↦ (norm_nonneg _).trans (hμ_bound t ω)
    positivity
  have hmin_assoc : (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ diminishingRatio v t ω)‖ ∂P) ≤
      (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t) *
        ((Ψ u₀ (steadyStateOutput hPlant u₀ (w 0)) - Φlow) +
          (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 +
          (2 * LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
            ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ +
            2 * LΨy * ∑ t ∈ Finset.range T, ∫ ω, μ t ω ∂P)) := by
    refine hmin.trans_eq ?_
    ring
  exact diminishing_complexity_of_min_bound (hSmooth 0).nonneg
    (sub_nonneg.mpr (hLow 0 u₀)) herr_nonneg hε hTeven hT hmin_assoc hE hT_gap hT_log

/-- Trajectory-level stationarity guarantee (`two_point_fo_min` form) assuming only
integrability of the pointwise feedback oracle error along the trajectory. -/
theorem two_point_fo_min_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy LGrad Φlow : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad
      (fun u ↦ Ψ u (steadyStateOutput hPlant u (w t))) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Ψ u (steadyStateOutput hPlant u (w t)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (hδ_sum : 0 < ∑ t ∈ evenIndices T, δ t)
    (herr_int : ∀ t < T, Integrable (fun ω ↦
      |feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) -
        Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
          (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t))|) P) :
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P) ≤
      (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, δ t) *
        (Ψ u₀ (steadyStateOutput hPlant u₀ (w 0)) - Φlow +
          (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
          2 * LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
            ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ +
          2 * feedbackCumOracleError f h hPlant Ψ w x₀ u₀ δ v P T) := by
  let Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ := fun s u ↦ Ψ u (steadyStateOutput hPlant u (w s))
  let Φtilde := feedbackOracle f h Ψ w x₀ u₀ δ v
  have hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|) := fun t ↦
    (feedback_drift_le hPlant hLΨy hΨ_lip w t).1
  obtain ⟨hΦtilde_even, hΦtilde_odd⟩ :=
    measurable_feedbackOracle_even_odd hPlant hΨ_cont w x₀ u₀ δ v
  have herr_int' : ∀ t < T, Integrable (fun ω ↦
      |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
        Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)|) P := fun t ht ↦ by
    have heq : (fun ω ↦ |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
        Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)|) = fun ω ↦
        |feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) -
          Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
            (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t))| := by
      ext ω; simp [Φ, Φtilde, ← feedbackInput_eq_twoPointDSIterate]
    rw [heq]
    exact herr_int t ht
  have hmin := two_point_tv_inexact_trajectory_min hSmooth hLow hd_bdd Φtilde u₀ hδ
    hv_meas hv_indep hv_law hΦtilde_even hΦtilde_odd hTeven hT hδ_sum herr_int'
  have hlhs : (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ ∂P) =
      (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖ ∂P) := by
    refine Finset.inf'_congr (evenIndices_nonempty hT) rfl fun t _ ↦ ?_
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have heq : twoPointDSIterate Φtilde u₀ δ v t ω = feedbackInput f h Ψ w x₀ u₀ δ v t ω :=
      (feedbackInput_eq_twoPointDSIterate f h Ψ w x₀ u₀ δ v t ω).symm
    change ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ =
      ‖gradΦ t (feedbackInput f h Ψ w x₀ u₀ δ v t ω)‖
    rw [heq]
  have hdrift_sum := feedback_cumDrift_le hPlant hLΨy hΨ_lip w T
  have herr_sum : ∑ t ∈ Finset.range T, ∫ ω,
        |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
          Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)| ∂P =
      feedbackCumOracleError f h hPlant Ψ w x₀ u₀ δ v P T := by
    rw [feedbackCumOracleError_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [Φ, Φtilde, ← feedbackInput_eq_twoPointDSIterate]
  rw [hlhs] at hmin
  have hden_nn : 0 ≤ √(2 * Real.pi * p) / ∑ t ∈ evenIndices T, δ t := by
    have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    exact div_nonneg (Real.sqrt_nonneg _) hδ_sum.le
  refine hmin.trans ?_
  rw [herr_sum]
  refine mul_le_mul_of_nonneg_left ?_ hden_nn
  change Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 + 2 * cumDrift Φ T +
      2 * feedbackCumOracleError f h hPlant Ψ w x₀ u₀ δ v P T ≤
    Ψ u₀ (steadyStateOutput hPlant u₀ (w 0)) - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
      2 * LΨy * steadyStateOutputDisturbanceLip Lfx Lfw Lhx Lhw *
        ∑ t ∈ Finset.range T, ‖w (t + 1) - w t‖ +
      2 * feedbackCumOracleError f h hPlant Ψ w x₀ u₀ δ v P T
  have hPhi0 : Φ 0 u₀ = Ψ u₀ (steadyStateOutput hPlant u₀ (w 0)) := rfl
  rw [hPhi0]
  linarith

/-- Nonnegativity of `feedbackCumOracleError`. -/
theorem feedbackCumOracleError_nonneg {Ω : Type*} [MeasurableSpace Ω] {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (P : Measure Ω) (T : ℕ) :
    0 ≤ feedbackCumOracleError f h hPlant Ψ w x₀ u₀ δ v P T :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _

end FeedbackAnalysis

end Papers.arxiv_2608_08979

end

