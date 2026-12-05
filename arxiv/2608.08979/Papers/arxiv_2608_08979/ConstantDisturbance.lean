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

public import Papers.arxiv_2608_08979.FeedbackOptimization

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constant-Disturbance Feedback Optimization

Formalization of Section 4.4 of
*Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback*
(`arXiv:2608.08979`):

* Probing-ratio-dependent transient mismatch and oracle error under constant disturbances
  (Assumption 4.12, and Lemma 4.13).
* Iteration complexity of Algorithm 4.1 under constant disturbances and diminishing probing ratios
  (Theorem 4.14).

## Main declarations

* `Papers.arxiv_2608_08979.constDistRho`, `Papers.arxiv_2608_08979.constDistC0`,
  `Papers.arxiv_2608_08979.constDistCb`: canonical decay parameters.
* `Papers.arxiv_2608_08979.stepsize_dependent_oracle_error_decay_explicit`,
  `Papers.arxiv_2608_08979.stepsize_dependent_oracle_error_decay`: Lemma 4.13.
* `Papers.arxiv_2608_08979.two_point_fo_diminishing_constant_d_complexity`: Theorem 4.14.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2608_08979

/-! ### Probing-Ratio-Dependent Oracle Error Under Constant Disturbances (Lemma 4.13) -/

section ConstantDisturbance

private lemma feedbackInput_norm_sub_two_mul_le {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (k : ℕ) (ω : Ω) :
    ‖feedbackInput f h Ψ w x₀ u₀ δ v (2 * (k + 1)) ω -
        feedbackInput f h Ψ w x₀ u₀ δ v (2 * k) ω‖ ≤
      δ (2 * k) * ‖v k ω‖ := by
  rw [feedbackInput_two_mul, feedbackInput_two_mul, feedbackEvenPair_succ]
  dsimp only
  split_ifs
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ (2 * k))]
  · rw [sub_self, norm_zero]
    exact mul_nonneg (hδ (2 * k)) (norm_nonneg _)

private lemma feedbackInput_norm_two_mul_add_one_sub {Ω : Type*} {n p q r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q))
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (k : ℕ) (ω : Ω) :
    ‖feedbackInput f h Ψ w x₀ u₀ δ v (2 * k + 1) ω -
        feedbackInput f h Ψ w x₀ u₀ δ v (2 * k) ω‖ =
      δ (2 * k) * ‖v k ω‖ := by
  rw [feedbackInput_two_mul_add_one, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (hδ (2 * k))]

private lemma state_mismatch_step_le {Ω : Type*} {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t) (v : ℕ → Ω → EuclideanSpace ℝ (Fin p))
    (k : ℕ) (ω : Ω) :
    let x := feedbackState f h Ψ (fun _ ↦ w₀) x₀ u₀ δ v
    let u := feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ δ v
    let e := fun j ω' ↦ ‖x (2 * j) ω' - steadyStateMap hPlant (u (2 * j) ω') w₀‖
    ‖x (2 * k + 2) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ ≤
        Lfx ^ 2 * e k ω + Lfu * δ (2 * k) * ‖v k ω‖ ∧
      e (k + 1) ω ≤
        Lfx ^ 2 * e k ω + (Lfu + Lfu / (1 - Lfx)) * (δ (2 * k) * ‖v k ω‖) := by
  intro x u e
  have h1 : ‖x (2 * k + 1) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ ≤ Lfx * e k ω := by
    have hstep := feedbackState_two_mul_add_one f h Ψ (fun _ ↦ w₀) x₀ u₀ δ v k ω
    have hfix := steadyStateMap_fixedPt hPlant (u (2 * k) ω) w₀
    dsimp only [x, u, e] at hstep ⊢
    rw [hstep]
    conv_lhs => rw [← hfix]
    exact hPlant.lip_f_x _ _ _ _
  have h2 : ‖x (2 * k + 2) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ ≤
      Lfx ^ 2 * e k ω + Lfu * δ (2 * k) * ‖v k ω‖ := by
    have hstep : x (2 * k + 2) ω =
        f (x (2 * k + 1) ω) (u (2 * k + 1) ω) w₀ := by
      have hsucc := feedbackState_succ f h Ψ (fun _ ↦ w₀) x₀ u₀ δ v (2 * k + 1) ω
      simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by ring] using hsucc
    have hfix := steadyStateMap_fixedPt hPlant (u (2 * k) ω) w₀
    rw [hstep]
    conv_lhs => rw [← hfix]
    have htri : ‖f (x (2 * k + 1) ω) (u (2 * k + 1) ω) w₀ -
          f (steadyStateMap hPlant (u (2 * k) ω) w₀) (u (2 * k) ω) w₀‖ ≤
        ‖f (x (2 * k + 1) ω) (u (2 * k + 1) ω) w₀ -
            f (steadyStateMap hPlant (u (2 * k) ω) w₀) (u (2 * k + 1) ω) w₀‖ +
          ‖f (steadyStateMap hPlant (u (2 * k) ω) w₀) (u (2 * k + 1) ω) w₀ -
            f (steadyStateMap hPlant (u (2 * k) ω) w₀) (u (2 * k) ω) w₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hfx := hPlant.lip_f_x (x (2 * k + 1) ω) (steadyStateMap hPlant (u (2 * k) ω) w₀)
      (u (2 * k + 1) ω) w₀
    have hfu := hPlant.lip_f_u (steadyStateMap hPlant (u (2 * k) ω) w₀)
      (u (2 * k + 1) ω) (u (2 * k) ω) w₀
    have hu_norm := feedbackInput_norm_two_mul_add_one_sub f h Ψ (fun _ ↦ w₀) x₀ u₀ δ hδ v k ω
    have hfx1 : Lfx * ‖x (2 * k + 1) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ ≤
        Lfx * (Lfx * e k ω) :=
      mul_le_mul_of_nonneg_left h1 hPlant.Lfx_pos.le
    calc
      ‖f (x (2 * k + 1) ω) (u (2 * k + 1) ω) w₀ -
          f (steadyStateMap hPlant (u (2 * k) ω) w₀) (u (2 * k) ω) w₀‖
          ≤ Lfx * ‖x (2 * k + 1) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
              Lfu * ‖u (2 * k + 1) ω - u (2 * k) ω‖ := by linarith
      _ ≤ Lfx * (Lfx * e k ω) + Lfu * (δ (2 * k) * ‖v k ω‖) := by
          rw [hu_norm]
          exact add_le_add hfx1 le_rfl
      _ = Lfx ^ 2 * e k ω + Lfu * δ (2 * k) * ‖v k ω‖ := by ring
  refine ⟨h2, ?_⟩
  have htri : e (k + 1) ω ≤
      ‖x (2 * k + 2) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
        ‖steadyStateMap hPlant (u (2 * k) ω) w₀ -
          steadyStateMap hPlant (u (2 * (k + 1)) ω) w₀‖ := by
    dsimp only [e]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hss : ‖steadyStateMap hPlant (u (2 * k) ω) w₀ -
        steadyStateMap hPlant (u (2 * (k + 1)) ω) w₀‖ ≤
      (Lfu / (1 - Lfx)) * (δ (2 * k) * ‖v k ω‖) := by
    have hsub := norm_steadyStateMap_sub_left_le hPlant (u (2 * k) ω) (u (2 * (k + 1)) ω) w₀
    have hrev : ‖u (2 * k) ω - u (2 * (k + 1)) ω‖ ≤ δ (2 * k) * ‖v k ω‖ := by
      rw [norm_sub_rev]
      exact feedbackInput_norm_sub_two_mul_le f h Ψ (fun _ ↦ w₀) x₀ u₀ δ hδ v k ω
    have hdiv_nn : 0 ≤ Lfu / (1 - Lfx) :=
      div_nonneg hPlant.Lfu_nonneg (sub_pos.mpr hPlant.Lfx_lt_one).le
    exact hsub.trans (mul_le_mul_of_nonneg_left hrev hdiv_nn)
  linarith

private lemma measurable_feedbackEvenPair_amb {Ω : Type*} [MeasurableSpace Ω] {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k)) :
    ∀ j, Measurable (feedbackEvenPair f h Ψ w x₀ u₀ δ v j) := by
  intro j
  induction j with
  | zero =>
    have hrew : feedbackEvenPair f h Ψ w x₀ u₀ δ v 0 = fun _ ↦ (x₀, u₀) :=
      funext fun ω ↦ feedbackEvenPair_zero f h Ψ w x₀ u₀ δ v ω
    rw [hrew]
    exact measurable_const
  | succ j ih =>
    have hrew : feedbackEvenPair f h Ψ w x₀ u₀ δ v (j + 1) = fun ω ↦
        let p_k := feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω
        let x_2k1 := f p_k.1 p_k.2 (w (2 * j))
        let y_2k1 := h x_2k1 (w (2 * j))
        let u_2k1 := p_k.2 + δ (2 * j) • v j ω
        let x_2k2 := f x_2k1 u_2k1 (w (2 * j + 1))
        let y_2k2 := h x_2k2 (w (2 * j + 1))
        let u_2k2 := if Ψ u_2k1 y_2k2 ≤ Ψ p_k.2 y_2k1 then u_2k1 else p_k.2
        (x_2k2, u_2k2) :=
      funext fun ω ↦ feedbackEvenPair_succ f h Ψ w x₀ u₀ δ v j ω
    rw [hrew]
    dsimp only
    have hx2j : Measurable fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).1 :=
      measurable_fst.comp ih
    have hu2j : Measurable fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 :=
      measurable_snd.comp ih
    have hx2j1 : Measurable fun ω ↦
        f (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 (w (2 * j)) :=
      (continuous_plant_prod hPlant (w (2 * j))).measurable.comp ih
    have hy2j1 : Measurable fun ω ↦
        h (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 (w (2 * j))) (w (2 * j)) :=
      (continuous_output_x hPlant (w (2 * j))).measurable.comp hx2j1
    have hu2j1 : Measurable fun ω ↦
        (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 + δ (2 * j) • v j ω :=
      hu2j.add ((hv_meas j).const_smul (δ (2 * j)))
    have hx2j2 : Measurable fun ω ↦
        f (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 (w (2 * j)))
          ((feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 + δ (2 * j) • v j ω) (w (2 * j + 1)) :=
      (continuous_plant_prod hPlant (w (2 * j + 1))).measurable.comp (hx2j1.prodMk hu2j1)
    have hy2j2 : Measurable fun ω ↦
        h (f (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 (w (2 * j)))
          ((feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 + δ (2 * j) • v j ω) (w (2 * j + 1)))
          (w (2 * j + 1)) :=
      (continuous_output_x hPlant (w (2 * j + 1))).measurable.comp hx2j2
    have hΨ1 : Measurable fun ω ↦
        Ψ ((feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 + δ (2 * j) • v j ω)
          (h (f (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).1
            (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 (w (2 * j)))
            ((feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 + δ (2 * j) • v j ω) (w (2 * j + 1)))
            (w (2 * j + 1))) :=
      hΨ_cont.measurable.comp (hu2j1.prodMk hy2j2)
    have hΨ0 : Measurable fun ω ↦
        Ψ (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2
          (h (f (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).1
            (feedbackEvenPair f h Ψ w x₀ u₀ δ v j ω).2 (w (2 * j))) (w (2 * j))) :=
      hΨ_cont.measurable.comp (hu2j.prodMk hy2j1)
    exact hx2j2.prodMk (Measurable.ite (measurableSet_le hΨ1 hΨ0) hu2j1 hu2j)

private lemma measurable_feedbackState_amb {Ω : Type*} [MeasurableSpace Ω] {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k)) (t : ℕ) :
    Measurable (feedbackState f h Ψ w x₀ u₀ δ v t) := by
  have hp := measurable_feedbackEvenPair_amb hPlant hΨ_cont w x₀ u₀ δ hv_meas (t / 2)
  by_cases hmod : t % 2 = 0
  · have hrew : feedbackState f h Ψ w x₀ u₀ δ v t =
        fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).1 := by
      funext ω; exact feedbackState_of_even f h Ψ w x₀ u₀ δ v hmod ω
    rw [hrew]
    exact measurable_fst.comp hp
  · have hrew : feedbackState f h Ψ w x₀ u₀ δ v t = fun ω ↦
        f (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).1
          (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 (w (t - 1)) := by
      funext ω; exact feedbackState_of_odd f h Ψ w x₀ u₀ δ v hmod ω
    rw [hrew]
    exact (continuous_plant_prod hPlant (w (t - 1))).measurable.comp hp

private lemma measurable_feedbackInput_amb {Ω : Type*} [MeasurableSpace Ω] {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k)) (t : ℕ) :
    Measurable (feedbackInput f h Ψ w x₀ u₀ δ v t) := by
  have hp := measurable_feedbackEvenPair_amb hPlant hΨ_cont w x₀ u₀ δ hv_meas (t / 2)
  by_cases hmod : t % 2 = 0
  · have hrew : feedbackInput f h Ψ w x₀ u₀ δ v t =
        fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 := by
      funext ω; exact feedbackInput_of_even f h Ψ w x₀ u₀ δ v hmod ω
    rw [hrew]
    exact measurable_snd.comp hp
  · have hrew : feedbackInput f h Ψ w x₀ u₀ δ v t =
        fun ω ↦ (feedbackEvenPair f h Ψ w x₀ u₀ δ v (t / 2) ω).2 + δ (t - 1) • v (t / 2) ω := by
      funext ω; exact feedbackInput_of_odd f h Ψ w x₀ u₀ δ v hmod ω
    rw [hrew]
    exact (measurable_snd.comp hp).add ((hv_meas (t / 2)).const_smul (δ (t - 1)))

private lemma measurable_feedbackPointwiseError_amb {Ω : Type*} [MeasurableSpace Ω] {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w : ℕ → EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (δ : ℕ → ℝ) {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k)) (t : ℕ) :
    Measurable fun ω ↦
      |feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) -
        Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
          (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t))| := by
  have hx := measurable_feedbackState_amb hPlant hΨ_cont w x₀ u₀ δ hv_meas t
  have hu := measurable_feedbackInput_amb hPlant hΨ_cont w x₀ u₀ δ hv_meas t
  have h1 : Measurable fun ω ↦
      feedbackOracle f h Ψ w x₀ u₀ δ v t ω (feedbackInput f h Ψ w x₀ u₀ δ v t ω) := by
    simp_rw [feedbackOracle_def]
    have hf := (continuous_plant_prod hPlant (w t)).measurable.comp (hx.prodMk hu)
    have hh := (continuous_output_x hPlant (w t)).measurable.comp hf
    exact hΨ_cont.measurable.comp (hu.prodMk hh)
  have h2 : Measurable fun ω ↦
      Ψ (feedbackInput f h Ψ w x₀ u₀ δ v t ω)
        (steadyStateOutput hPlant (feedbackInput f h Ψ w x₀ u₀ δ v t ω) (w t)) :=
    hΨ_cont.measurable.comp
      (hu.prodMk ((continuous_steadyStateOutput_left hPlant (w t)).measurable.comp hu))
  exact continuous_abs.measurable.comp (h1.sub h2)

private lemma geometric_rec_iterate {a : ℝ} (ha : 0 ≤ a) (f : ℕ → ℝ) (c : ℕ → ℝ)
    (hrec : ∀ k, f (k + 1) ≤ a * f k + c k) :
    ∀ m : ℕ, f m ≤ a ^ m * f 0 + ∑ j ∈ Finset.range m, a ^ (m - 1 - j) * c j := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hrec m
    have hmul := mul_le_mul_of_nonneg_left ih ha
    have hsplit : ∑ j ∈ Finset.range (m + 1), a ^ (m + 1 - 1 - j) * c j =
        ∑ j ∈ Finset.range m, a ^ (m - j) * c j + a ^ 0 * c m := by
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self]
    have hfactor : a * ∑ j ∈ Finset.range m, a ^ (m - 1 - j) * c j =
        ∑ j ∈ Finset.range m, a ^ (m - j) * c j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m - j = m - 1 - j + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hsplit, pow_zero, one_mul, pow_succ']
    linarith [h1, hmul, hfactor]

private lemma sum_geom_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
    linarith [geom_sum_mul r n]
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [le_div_iff₀ h1r]
  linarith

private lemma geometric_diminishing_conv_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, r ^ (m - 1 - j) * diminishingRatio (2 * j) ≤
      (1 / (1 - r)) * r ^ (m / 2) + (√3 / (1 - r)) * diminishingRatio (2 * m) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_div, pow_zero, mul_one, mul_zero]
    exact add_nonneg (div_nonneg zero_le_one h1r.le)
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) h1r.le) (diminishingRatio_nonneg 0))
  have hsplit : Finset.range m = Finset.range (m / 2) ∪ Finset.Ico (m / 2) m := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (m / 2)) (Finset.Ico (m / 2) m) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : ∑ j ∈ Finset.range (m / 2), r ^ (m - 1 - j) * diminishingRatio (2 * j) ≤
      (1 / (1 - r)) * r ^ (m / 2) := by
    have hδ_le1 : ∀ j, diminishingRatio (2 * j) ≤ 1 := fun j ↦ by
      rw [diminishingRatio_def, div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.one_le_sqrt.mpr (by
        have hnn : (0 : ℝ) ≤ (2 * j : ℕ) := Nat.cast_nonneg _
        linarith)
    have h1 : ∑ j ∈ Finset.range (m / 2), r ^ (m - 1 - j) * diminishingRatio (2 * j) ≤
        ∑ j ∈ Finset.range (m / 2), r ^ (m / 2) * r ^ (m - 1 - (m / 2) - j) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < m / 2 := Finset.mem_range.mp hj
      have hexp : m - 1 - j = m / 2 + (m - 1 - m / 2 - j) := by omega
      calc
        r ^ (m - 1 - j) * diminishingRatio (2 * j)
            ≤ r ^ (m - 1 - j) * 1 := mul_le_mul_of_nonneg_left (hδ_le1 j) (pow_nonneg hr0.le _)
        _ = r ^ (m / 2) * r ^ (m - 1 - m / 2 - j) := by rw [mul_one, hexp, pow_add]
    have h2 : ∑ j ∈ Finset.range (m / 2), r ^ (m / 2) * r ^ (m - 1 - m / 2 - j) ≤
        r ^ (m / 2) * (1 / (1 - r)) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0.le _)
      have hsub : Finset.image (fun j ↦ m - 1 - m / 2 - j) (Finset.range (m / 2)) ⊆
          Finset.range m := by
        intro k hk
        rw [Finset.mem_image] at hk
        rcases hk with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj ⊢
        omega
      have hinj : Set.InjOn (fun j ↦ m - 1 - m / 2 - j) (Finset.range (m / 2)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
        dsimp only at heq
        omega
      calc
        ∑ j ∈ Finset.range (m / 2), r ^ (m - 1 - m / 2 - j)
            = ∑ k ∈ (Finset.range (m / 2)).image (fun j ↦ m - 1 - m / 2 - j), r ^ k :=
          (Finset.sum_image hinj).symm
        _ ≤ ∑ k ∈ Finset.range m, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0.le _
        _ ≤ 1 / (1 - r) := sum_geom_pow_le hr0.le hr1 m
    linarith
  have hpart2 : ∑ j ∈ Finset.Ico (m / 2) m, r ^ (m - 1 - j) * diminishingRatio (2 * j) ≤
      (√3 / (1 - r)) * diminishingRatio (2 * m) := by
    have hδ_le : ∀ j ∈ Finset.Ico (m / 2) m,
        diminishingRatio (2 * j) ≤ √3 * diminishingRatio (2 * m) := by
      intro j hj
      have hj_ge : m / 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hmono : diminishingRatio (2 * j) ≤ diminishingRatio (2 * (m / 2)) :=
        diminishingRatio_antitone (by omega)
      have hcmp : diminishingRatio (2 * (m / 2)) ≤ √3 * diminishingRatio (2 * m) := by
        rw [diminishingRatio_def, diminishingRatio_def]
        have hpos1 : 0 < √((2 * (m / 2) : ℕ) + 1) := Real.sqrt_pos.mpr (by positivity)
        have hpos2 : 0 < √((2 * m : ℕ) + 1) := Real.sqrt_pos.mpr (by positivity)
        rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2, one_mul]
        have hsq_le : ((2 * m : ℕ) : ℝ) + 1 ≤ 3 * (((2 * (m / 2) : ℕ) : ℝ) + 1) := by
          exact_mod_cast (by omega : 2 * m + 1 ≤ 3 * (2 * (m / 2) + 1))
        calc
          √((2 * m : ℕ) + 1) ≤ √(3 * (((2 * (m / 2) : ℕ) : ℝ) + 1)) := Real.sqrt_le_sqrt hsq_le
          _ = √3 * √((2 * (m / 2) : ℕ) + 1) := Real.sqrt_mul (by norm_num) _
      exact hmono.trans hcmp
    have h1 : ∑ j ∈ Finset.Ico (m / 2) m, r ^ (m - 1 - j) * diminishingRatio (2 * j) ≤
        (√3 * diminishingRatio (2 * m)) * ∑ j ∈ Finset.Ico (m / 2) m, r ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mul_comm (√3 * diminishingRatio (2 * m)) _]
      exact mul_le_mul_of_nonneg_left (hδ_le j hj) (pow_nonneg hr0.le _)
    have h2 : ∑ j ∈ Finset.Ico (m / 2) m, r ^ (m - 1 - j) ≤ 1 / (1 - r) := by
      have hsub : Finset.image (fun j ↦ m - 1 - j) (Finset.Ico (m / 2) m) ⊆
          Finset.range m := by
        intro k hk
        rw [Finset.mem_image] at hk
        rcases hk with ⟨j, hj, rfl⟩
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      have hinj : Set.InjOn (fun j ↦ m - 1 - j) (Finset.Ico (m / 2) m) := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.coe_Ico, Set.mem_Ico] at hj₁ hj₂
        dsimp only at heq
        omega
      calc
        ∑ j ∈ Finset.Ico (m / 2) m, r ^ (m - 1 - j)
            = ∑ k ∈ (Finset.Ico (m / 2) m).image (fun j ↦ m - 1 - j), r ^ k :=
          (Finset.sum_image hinj).symm
        _ ≤ ∑ k ∈ Finset.range m, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0.le _
        _ ≤ 1 / (1 - r) := sum_geom_pow_le hr0.le hr1 m
    have h3 : (√3 * diminishingRatio (2 * m)) * ∑ j ∈ Finset.Ico (m / 2) m, r ^ (m - 1 - j) ≤
        (√3 * diminishingRatio (2 * m)) * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.sqrt_nonneg 3) (diminishingRatio_nonneg _))
    linarith [show (√3 * diminishingRatio (2 * m)) * (1 / (1 - r)) =
        (√3 / (1 - r)) * diminishingRatio (2 * m) by ring]
  linarith

/-- Canonical exponential rate `ρ = L_{f,x}` for constant-disturbance transient oracle-error
decay. -/
def constDistRho (Lfx : ℝ) : ℝ := Lfx

/-- Canonical transient constant `c₀` for constant-disturbance oracle-error decay. -/
def constDistC0 (Lfx Lfu Lhx LΨy e0 : ℝ) : ℝ :=
  let Cu := Lfu + Lfu / (1 - Lfx)
  let ce := e0 + Cu / ((1 - Lfx ^ 2) * Lfx)
  LΨy * Lhx * (Lfx + Lfx ^ 2) * ce

/-- Canonical probing-ratio gain `c_b` for constant-disturbance oracle-error decay. -/
def constDistCb (Lfx Lfu Lhx LΨy : ℝ) : ℝ :=
  let Cu := Lfu + Lfu / (1 - Lfx)
  let cδ := Cu * √3 / (1 - Lfx ^ 2)
  LΨy * Lhx * (Lfx + Lfx ^ 2) * cδ + LΨy * Lhx * (Lfu + Lfu / (1 - Lfx))

theorem constDistRho_def (Lfx : ℝ) : constDistRho Lfx = Lfx := rfl

theorem constDistC0_def (Lfx Lfu Lhx LΨy e0 : ℝ) :
    constDistC0 Lfx Lfu Lhx LΨy e0 =
      LΨy * Lhx * (Lfx + Lfx ^ 2) * (e0 + (Lfu + Lfu / (1 - Lfx)) / ((1 - Lfx ^ 2) * Lfx)) :=
  rfl

theorem constDistCb_def (Lfx Lfu Lhx LΨy : ℝ) :
    constDistCb Lfx Lfu Lhx LΨy =
      LΨy * Lhx * (Lfx + Lfx ^ 2) * ((Lfu + Lfu / (1 - Lfx)) * √3 / (1 - Lfx ^ 2)) +
        LΨy * Lhx * (Lfu + Lfu / (1 - Lfx)) := rfl

/-- Nonnegativity of `constDistC0` under `IsContractivePlant`, `0 ≤ LΨy`, and `0 ≤ e0`. -/
theorem constDistC0_nonneg {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy e0 : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (hLΨy : 0 ≤ LΨy) (he0 : 0 ≤ e0) :
    0 ≤ constDistC0 Lfx Lfu Lhx LΨy e0 := by
  have h1fx : 0 < 1 - Lfx := sub_pos.mpr hPlant.Lfx_lt_one
  have h1r0 : 0 < 1 - Lfx ^ 2 := by nlinarith [hPlant.Lfx_pos, hPlant.Lfx_lt_one]
  have hLfx_nn := hPlant.Lfx_pos.le
  have hLfu_nn := hPlant.Lfu_nonneg
  have hLhx_nn := hPlant.Lhx_nonneg
  dsimp only [constDistC0]
  positivity

/-- Nonnegativity of `constDistCb` under `IsContractivePlant` and `0 ≤ LΨy`. -/
theorem constDistCb_nonneg {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    (hLΨy : 0 ≤ LΨy) :
    0 ≤ constDistCb Lfx Lfu Lhx LΨy := by
  have h1fx : 0 < 1 - Lfx := sub_pos.mpr hPlant.Lfx_lt_one
  have h1r0 : 0 < 1 - Lfx ^ 2 := by nlinarith [hPlant.Lfx_pos, hPlant.Lfx_lt_one]
  have hLfx_nn := hPlant.Lfx_pos.le
  have hLfu_nn := hPlant.Lfu_nonneg
  have hLhx_nn := hPlant.Lhx_nonneg
  dsimp only [constDistCb]
  positivity

private lemma integrable_norm_of_hasLaw_scaledGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} {v : Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : Measurable v) (hv_law : HasLaw v (scaledGaussian p) P) :
    Integrable (fun ω ↦ ‖v ω‖) P := by
  have hid := integrable_norm_scaledGaussian p
  rw [← hv_law.map_eq] at hid
  exact (integrable_map_measure continuous_norm.aestronglyMeasurable hv_meas.aemeasurable).mp hid

private lemma integrable_constDist_stateMismatch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P) :
    ∀ j, Integrable (fun ω ↦
      ‖feedbackState f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (2 * j) ω -
        steadyStateMap hPlant
          (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (2 * j) ω) w₀‖) P := by
  let w : ℕ → EuclideanSpace ℝ (Fin r) := fun _ ↦ w₀
  let x := feedbackState f h Ψ w x₀ u₀ diminishingRatio v
  let u := feedbackInput f h Ψ w x₀ u₀ diminishingRatio v
  let e : ℕ → Ω → ℝ := fun j ω ↦ ‖x (2 * j) ω - steadyStateMap hPlant (u (2 * j) ω) w₀‖
  have hv_int_norm : ∀ k, Integrable (fun ω ↦ ‖v k ω‖) P := fun k ↦
    integrable_norm_of_hasLaw_scaledGaussian (hv_meas k) (hv_law k)
  have he_meas : ∀ j, Measurable (e j) := fun j ↦ by
    have hx_m := measurable_feedbackState_amb hPlant hΨ_cont w x₀ u₀
      diminishingRatio hv_meas (2 * j)
    have hu_m := measurable_feedbackInput_amb hPlant hΨ_cont w x₀ u₀
      diminishingRatio hv_meas (2 * j)
    have hss_m := (continuous_steadyStateMap_left hPlant w₀).measurable.comp hu_m
    exact (hx_m.sub hss_m).norm
  let Cu : ℝ := Lfu + Lfu / (1 - Lfx)
  intro j
  induction j with
  | zero =>
    have hconst : e 0 = fun _ ↦ ‖x₀ - steadyStateMap hPlant u₀ w₀‖ := by
      ext ω
      simp [e, x, u]
    change Integrable (e 0) P
    rw [hconst]
    exact integrable_const _
  | succ j ih =>
    have hdom : Integrable (fun ω ↦
        Lfx ^ 2 * e j ω + Cu * (diminishingRatio (2 * j) * ‖v j ω‖)) P :=
      (ih.const_mul (Lfx ^ 2)).add
        (((hv_int_norm j).const_mul (diminishingRatio (2 * j))).const_mul Cu)
    change Integrable (e (j + 1)) P
    refine hdom.mono' (he_meas (j + 1)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (state_mismatch_step_le hPlant Ψ w₀ x₀ u₀ diminishingRatio diminishingRatio_nonneg
      v j ω).2

private lemma constDist_even_pointwise_error_le {Ω : Type*} {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    let w : ℕ → EuclideanSpace ℝ (Fin r) := fun _ ↦ w₀
    let x := feedbackState f h Ψ w x₀ u₀ diminishingRatio v
    let u := feedbackInput f h Ψ w x₀ u₀ diminishingRatio v
    |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (2 * k) ω (u (2 * k) ω) -
        Ψ (u (2 * k) ω) (steadyStateOutput hPlant (u (2 * k) ω) w₀)| ≤
      LΨy * Lhx * Lfx * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ := by
  intro w x u
  have h1 := feedback_oracle_error_le hPlant hΨ_lip w x₀ u₀ diminishingRatio v (2 * k) ω
  have hnext : feedbackNextOutput f h Ψ w x₀ u₀ diminishingRatio v (2 * k) ω =
      h (x (2 * k + 1) ω) w₀ := by
    rw [feedbackNextOutput_def]
    dsimp only [x, u]
    rw [← feedbackState_two_mul_add_one f h Ψ w x₀ u₀ diminishingRatio v k ω]
  have hy : ‖feedbackNextOutput f h Ψ w x₀ u₀ diminishingRatio v (2 * k) ω -
        steadyStateOutput hPlant (u (2 * k) ω) w₀‖ ≤
      Lhx * (Lfx * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖) := by
    rw [hnext, steadyStateOutput_def]
    calc
      ‖h (x (2 * k + 1) ω) w₀ - h (steadyStateMap hPlant (u (2 * k) ω) w₀) w₀‖
          ≤ Lhx * ‖x (2 * k + 1) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ :=
        hPlant.lip_h_x _ _ w₀
      _ ≤ Lhx * (Lfx * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hPlant.Lhx_nonneg
        dsimp only [w, x, u]
        rw [feedbackState_two_mul_add_one]
        conv_lhs =>
          rw [← steadyStateMap_fixedPt hPlant
            (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (2 * k) ω) w₀]
        exact hPlant.lip_f_x _ _ _ w₀
  calc
    |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (2 * k) ω (u (2 * k) ω) -
        Ψ (u (2 * k) ω) (steadyStateOutput hPlant (u (2 * k) ω) w₀)|
        ≤ LΨy * ‖feedbackNextOutput f h Ψ w x₀ u₀ diminishingRatio v (2 * k) ω -
            steadyStateOutput hPlant (u (2 * k) ω) w₀‖ := h1
    _ ≤ LΨy * (Lhx * (Lfx * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖)) :=
        mul_le_mul_of_nonneg_left hy hLΨy
    _ = LΨy * Lhx * Lfx * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ := by ring

private lemma constDist_odd_pointwise_error_le {Ω : Type*} {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    let w : ℕ → EuclideanSpace ℝ (Fin r) := fun _ ↦ w₀
    let x := feedbackState f h Ψ w x₀ u₀ diminishingRatio v
    let u := feedbackInput f h Ψ w x₀ u₀ diminishingRatio v
    let Cu : ℝ := Lfu + Lfu / (1 - Lfx)
    |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (2 * k + 1) ω (u (2 * k + 1) ω) -
        Ψ (u (2 * k + 1) ω) (steadyStateOutput hPlant (u (2 * k + 1) ω) w₀)| ≤
      LΨy * Lhx * (Lfx ^ 2 * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
        Cu * (diminishingRatio (2 * k) * ‖v k ω‖)) := by
  intro w x u Cu
  have h1 := feedback_oracle_error_le hPlant hΨ_lip w x₀ u₀ diminishingRatio v (2 * k + 1) ω
  have hnext : feedbackNextOutput f h Ψ w x₀ u₀ diminishingRatio v (2 * k + 1) ω =
      h (x (2 * k + 2) ω) w₀ := by
    have hs := feedbackState_succ f h Ψ w x₀ u₀ diminishingRatio v (2 * k + 1) ω
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hs
    rw [feedbackNextOutput_def]
    dsimp only [x, u]
    rw [← hs]
  have hx_diff := (state_mismatch_step_le hPlant Ψ w₀ x₀ u₀ diminishingRatio
    diminishingRatio_nonneg v k ω).1
  have hss_diff : ‖steadyStateMap hPlant (u (2 * k) ω) w₀ -
        steadyStateMap hPlant (u (2 * k + 1) ω) w₀‖ ≤
      (Lfu / (1 - Lfx)) * (diminishingRatio (2 * k) * ‖v k ω‖) := by
    have hsub := norm_steadyStateMap_sub_left_le hPlant (u (2 * k) ω) (u (2 * k + 1) ω) w₀
    have hnorm : ‖u (2 * k) ω - u (2 * k + 1) ω‖ = diminishingRatio (2 * k) * ‖v k ω‖ := by
      rw [norm_sub_rev]
      exact feedbackInput_norm_two_mul_add_one_sub f h Ψ w x₀ u₀ diminishingRatio
        diminishingRatio_nonneg v k ω
    rw [hnorm] at hsub
    exact hsub
  have hy : ‖feedbackNextOutput f h Ψ w x₀ u₀ diminishingRatio v (2 * k + 1) ω -
        steadyStateOutput hPlant (u (2 * k + 1) ω) w₀‖ ≤
      Lhx * (Lfx ^ 2 * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
        Cu * (diminishingRatio (2 * k) * ‖v k ω‖)) := by
    rw [hnext, steadyStateOutput_def]
    have htri : ‖x (2 * k + 2) ω - steadyStateMap hPlant (u (2 * k + 1) ω) w₀‖ ≤
        ‖x (2 * k + 2) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
          ‖steadyStateMap hPlant (u (2 * k) ω) w₀ -
            steadyStateMap hPlant (u (2 * k + 1) ω) w₀‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    calc
      ‖h (x (2 * k + 2) ω) w₀ - h (steadyStateMap hPlant (u (2 * k + 1) ω) w₀) w₀‖
          ≤ Lhx * ‖x (2 * k + 2) ω - steadyStateMap hPlant (u (2 * k + 1) ω) w₀‖ :=
        hPlant.lip_h_x _ _ w₀
      _ ≤ Lhx * (Lfx ^ 2 * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
            Cu * (diminishingRatio (2 * k) * ‖v k ω‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hPlant.Lhx_nonneg
        dsimp only [Cu]
        linarith
  calc
    |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (2 * k + 1) ω (u (2 * k + 1) ω) -
        Ψ (u (2 * k + 1) ω) (steadyStateOutput hPlant (u (2 * k + 1) ω) w₀)|
        ≤ LΨy * ‖feedbackNextOutput f h Ψ w x₀ u₀ diminishingRatio v (2 * k + 1) ω -
            steadyStateOutput hPlant (u (2 * k + 1) ω) w₀‖ := h1
    _ ≤ LΨy * (Lhx * (Lfx ^ 2 * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
          Cu * (diminishingRatio (2 * k) * ‖v k ω‖))) :=
        mul_le_mul_of_nonneg_left hy hLΨy
    _ = LΨy * Lhx * (Lfx ^ 2 * ‖x (2 * k) ω - steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
          Cu * (diminishingRatio (2 * k) * ‖v k ω‖)) := by ring

/-- Integrability of the pointwise feedback oracle error along trajectories for any measurable
search directions `v_k ~ N(0, (1/p) I_p)` and continuous `y`-Lipschitz terminal cost `Ψ`. -/
theorem integrable_constDist_feedback_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p q r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P) (t : ℕ) :
    Integrable (fun ω ↦
      |feedbackOracle f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω
          (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω) -
        Ψ (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω)
          (steadyStateOutput hPlant
            (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω) w₀)|) P := by
  let w : ℕ → EuclideanSpace ℝ (Fin r) := fun _ ↦ w₀
  let u := feedbackInput f h Ψ w x₀ u₀ diminishingRatio v
  have hv_int_norm : ∀ k, Integrable (fun ω ↦ ‖v k ω‖) P := fun k ↦
    integrable_norm_of_hasLaw_scaledGaussian (hv_meas k) (hv_law k)
  have he_int := integrable_constDist_stateMismatch hPlant hΨ_cont w₀ x₀ u₀ hv_meas hv_law
  have hpt_meas : ∀ s, Measurable fun ω ↦
      |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v s ω (u s ω) -
        Ψ (u s ω) (steadyStateOutput hPlant (u s ω) w₀)| := fun s ↦
    measurable_feedbackPointwiseError_amb hPlant hΨ_cont w x₀ u₀ diminishingRatio hv_meas s
  by_cases hmod : t % 2 = 0
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hdom := (he_int k).const_mul (LΨy * Lhx * Lfx)
    refine hdom.mono' (hpt_meas (2 * k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact constDist_even_pointwise_error_le hPlant hLΨy hΨ_lip w₀ x₀ u₀ v k ω
  · have ht : t = 2 * (t / 2) + 1 := by omega
    rw [ht]
    let k := t / 2
    let Cu : ℝ := Lfu + Lfu / (1 - Lfx)
    have hdom : Integrable (fun ω ↦ LΨy * Lhx * (Lfx ^ 2 *
        ‖feedbackState f h Ψ w x₀ u₀ diminishingRatio v (2 * k) ω -
          steadyStateMap hPlant (u (2 * k) ω) w₀‖ +
        Cu * (diminishingRatio (2 * k) * ‖v k ω‖))) P :=
      (((he_int k).const_mul _).add
        (((hv_int_norm k).const_mul _).const_mul Cu)).const_mul _
    refine hdom.mono' (hpt_meas (2 * k + 1)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact constDist_odd_pointwise_error_le hPlant hLΨy hΨ_lip w₀ x₀ u₀ v k ω

private lemma constDist_expected_stateMismatch_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P) (m : ℕ) :
    let e0 := ‖x₀ - steadyStateMap hPlant u₀ w₀‖
    let Cu := Lfu + Lfu / (1 - Lfx)
    let ce := e0 + Cu / ((1 - Lfx ^ 2) * Lfx)
    let cδ := Cu * √3 / (1 - Lfx ^ 2)
    ∫ ω, ‖feedbackState f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (2 * m) ω -
        steadyStateMap hPlant
          (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (2 * m) ω) w₀‖ ∂P ≤
      ce * Lfx ^ m + cδ * diminishingRatio (2 * m) := by
  intro e0 Cu ce cδ
  let w : ℕ → EuclideanSpace ℝ (Fin r) := fun _ ↦ w₀
  let x := feedbackState f h Ψ w x₀ u₀ diminishingRatio v
  let u := feedbackInput f h Ψ w x₀ u₀ diminishingRatio v
  let e : ℕ → Ω → ℝ := fun j ω ↦ ‖x (2 * j) ω - steadyStateMap hPlant (u (2 * j) ω) w₀‖
  have hv_int_norm : ∀ k, Integrable (fun ω ↦ ‖v k ω‖) P := fun k ↦
    integrable_norm_of_hasLaw_scaledGaussian (hv_meas k) (hv_law k)
  have hv_norm_le : ∀ k, ∫ ω, ‖v k ω‖ ∂P ≤ 1 := fun k ↦ by
    have hmap : ∫ ω, ‖v k ω‖ ∂P = ∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ∂scaledGaussian p := by
      rw [← (hv_law k).map_eq, integral_map (hv_meas k).aemeasurable
        continuous_norm.aestronglyMeasurable]
    rw [hmap]
    exact integral_norm_scaledGaussian_le_one p
  have he_int := integrable_constDist_stateMismatch hPlant hΨ_cont w₀ x₀ u₀ hv_meas hv_law
  have h1fx : 0 < 1 - Lfx := sub_pos.mpr hPlant.Lfx_lt_one
  have hCu_nn : 0 ≤ Cu := add_nonneg hPlant.Lfu_nonneg (div_nonneg hPlant.Lfu_nonneg h1fx.le)
  have he_exp_rec : ∀ k, ∫ ω, e (k + 1) ω ∂P ≤
      Lfx ^ 2 * ∫ ω, e k ω ∂P + Cu * diminishingRatio (2 * k) := fun k ↦ by
    have hdom : Integrable (fun ω ↦
        Lfx ^ 2 * e k ω + Cu * (diminishingRatio (2 * k) * ‖v k ω‖)) P :=
      ((he_int k).const_mul _).add (((hv_int_norm k).const_mul _).const_mul Cu)
    have hm := integral_mono (he_int (k + 1)) hdom fun ω ↦
      (state_mismatch_step_le hPlant Ψ w₀ x₀ u₀ diminishingRatio diminishingRatio_nonneg v k ω).2
    rw [integral_add ((he_int k).const_mul _) (((hv_int_norm k).const_mul _).const_mul Cu),
      integral_const_mul, integral_const_mul, integral_const_mul] at hm
    have hv_bd : Cu * (diminishingRatio (2 * k) * ∫ ω, ‖v k ω‖ ∂P) ≤
        Cu * (diminishingRatio (2 * k) * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hv_norm_le k) (diminishingRatio_nonneg _)) hCu_nn
    linarith
  have he0_eq : ∫ ω, e 0 ω ∂P = e0 := by
    have hconst : e 0 = fun _ ↦ e0 := by
      ext ω; simp [e, x, u, e0]
    simp [hconst]
  let r₀ : ℝ := Lfx ^ 2
  have hr0_pos : 0 < r₀ := sq_pos_of_pos hPlant.Lfx_pos
  have hr0_lt : r₀ < 1 := by
    dsimp only [r₀]
    nlinarith [hPlant.Lfx_pos, hPlant.Lfx_lt_one]
  have h1r0 : 0 < 1 - r₀ := sub_pos.mpr hr0_lt
  have hrec := geometric_rec_iterate hr0_pos.le (fun j ↦ ∫ ω, e j ω ∂P)
    (fun j ↦ Cu * diminishingRatio (2 * j)) he_exp_rec m
  rw [he0_eq] at hrec
  have hsum_eq : ∑ j ∈ Finset.range m, r₀ ^ (m - 1 - j) * (Cu * diminishingRatio (2 * j)) =
      Cu * ∑ j ∈ Finset.range m, r₀ ^ (m - 1 - j) * diminishingRatio (2 * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq] at hrec
  have hconv := geometric_diminishing_conv_le hr0_pos hr0_lt m
  have hpow_le_m : r₀ ^ m ≤ Lfx ^ m := pow_le_pow_left₀ hr0_pos.le
    (by dsimp only [r₀]; nlinarith [hPlant.Lfx_pos, hPlant.Lfx_lt_one]) m
  have hpow_half : r₀ ^ (m / 2) ≤ (1 / Lfx) * Lfx ^ m := by
    have hr0_eq : r₀ ^ (m / 2) = Lfx ^ (2 * (m / 2)) := by
      dsimp only [r₀]
      rw [← pow_mul]
    rw [hr0_eq]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.zero_div, mul_zero, pow_zero, one_div, mul_one]
      exact (one_le_inv₀ hPlant.Lfx_pos).mpr hPlant.Lfx_lt_one.le
    · have hle_2 : m ≤ 2 * (m / 2) + 1 := by omega
      have h1 : Lfx ^ (2 * (m / 2) + 1) ≤ Lfx ^ m :=
        pow_le_pow_of_le_one hPlant.Lfx_pos.le hPlant.Lfx_lt_one.le hle_2
      rw [pow_succ'] at h1
      have hdiv := (div_le_div_iff_of_pos_right hPlant.Lfx_pos).mpr h1
      rw [mul_div_cancel_left₀ _ hPlant.Lfx_pos.ne'] at hdiv
      refine hdiv.trans_eq ?_
      ring
  have he0_term : r₀ ^ m * e0 ≤ e0 * Lfx ^ m := by
    have h := mul_le_mul_of_nonneg_right hpow_le_m (norm_nonneg _ : 0 ≤ e0)
    linarith [mul_comm (r₀ ^ m) e0, mul_comm (Lfx ^ m) e0]
  have hconv_mul : Cu * ∑ j ∈ Finset.range m, r₀ ^ (m - 1 - j) * diminishingRatio (2 * j) ≤
      (Cu / ((1 - r₀) * Lfx)) * Lfx ^ m + cδ * diminishingRatio (2 * m) := by
    have h1 := mul_le_mul_of_nonneg_left hconv hCu_nn
    have h2 : Cu * (1 / (1 - r₀) * r₀ ^ (m / 2)) ≤ (Cu / ((1 - r₀) * Lfx)) * Lfx ^ m := by
      have hmul := mul_le_mul_of_nonneg_left hpow_half (div_nonneg hCu_nn h1r0.le)
      calc
        Cu * (1 / (1 - r₀) * r₀ ^ (m / 2))
            = (Cu / (1 - r₀)) * r₀ ^ (m / 2) := by ring
        _ ≤ (Cu / (1 - r₀)) * ((1 / Lfx) * Lfx ^ m) := hmul
        _ = (Cu / ((1 - r₀) * Lfx)) * Lfx ^ m := by field_simp
    have h3 : Cu * (√3 / (1 - r₀) * diminishingRatio (2 * m)) =
        cδ * diminishingRatio (2 * m) := by
      dsimp only [cδ, r₀]
      ring
    nlinarith
  dsimp only [ce, r₀] at hconv_mul ⊢
  linarith [he0_term, hconv_mul]

private lemma constDist_even_pair_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P) {t : ℕ} (ht_even : Even t) :
    let e0 := ‖x₀ - steadyStateMap hPlant u₀ w₀‖
    let c₀ := constDistC0 Lfx Lfu Lhx LΨy e0
    let c_b := constDistCb Lfx Lfu Lhx LΨy
    let ρ := constDistRho Lfx
    let w : ℕ → EuclideanSpace ℝ (Fin r) := fun _ ↦ w₀
    let u := feedbackInput f h Ψ w x₀ u₀ diminishingRatio v
    (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v t ω (u t ω) -
          Ψ (u t ω) (steadyStateOutput hPlant (u t ω) w₀)| ∂P) +
      (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (t + 1) ω (u (t + 1) ω) -
          Ψ (u (t + 1) ω) (steadyStateOutput hPlant (u (t + 1) ω) w₀)| ∂P) ≤
      c₀ * ρ ^ (t / 2) + c_b * diminishingRatio t := by
  intro e0 c₀ c_b ρ w u
  let x := feedbackState f h Ψ w x₀ u₀ diminishingRatio v
  let e : ℕ → Ω → ℝ := fun j ω ↦ ‖x (2 * j) ω - steadyStateMap hPlant (u (2 * j) ω) w₀‖
  have hv_int_norm : ∀ k, Integrable (fun ω ↦ ‖v k ω‖) P := fun k ↦
    integrable_norm_of_hasLaw_scaledGaussian (hv_meas k) (hv_law k)
  have hv_norm_le : ∀ k, ∫ ω, ‖v k ω‖ ∂P ≤ 1 := fun k ↦ by
    have hmap : ∫ ω, ‖v k ω‖ ∂P = ∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ∂scaledGaussian p := by
      rw [← (hv_law k).map_eq, integral_map (hv_meas k).aemeasurable
        continuous_norm.aestronglyMeasurable]
    rw [hmap]
    exact integral_norm_scaledGaussian_le_one p
  have he_int := integrable_constDist_stateMismatch hPlant hΨ_cont w₀ x₀ u₀ hv_meas hv_law
  let Cu : ℝ := Lfu + Lfu / (1 - Lfx)
  have h1fx : 0 < 1 - Lfx := sub_pos.mpr hPlant.Lfx_lt_one
  have hCu_nn : 0 ≤ Cu := add_nonneg hPlant.Lfu_nonneg (div_nonneg hPlant.Lfu_nonneg h1fx.le)
  obtain ⟨k, hk⟩ := ht_even
  have hk_eq : t = 2 * k := by omega
  have hk_div : (2 * k) / 2 = k := by omega
  rw [hk_eq, hk_div]
  have hint0 := integrable_constDist_feedback_error hPlant hΨ_cont hLΨy hΨ_lip w₀ x₀ u₀
    hv_meas hv_law (2 * k)
  have hint1 := integrable_constDist_feedback_error hPlant hΨ_cont hLΨy hΨ_lip w₀ x₀ u₀
    hv_meas hv_law (2 * k + 1)
  have hb0_int : ∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (2 * k) ω (u (2 * k) ω) -
        Ψ (u (2 * k) ω) (steadyStateOutput hPlant (u (2 * k) ω) w₀)| ∂P ≤
      LΨy * Lhx * Lfx * ∫ ω, e k ω ∂P := by
    have hm := integral_mono hint0 ((he_int k).const_mul (LΨy * Lhx * Lfx)) fun ω ↦
      constDist_even_pointwise_error_le hPlant hLΨy hΨ_lip w₀ x₀ u₀ v k ω
    rwa [integral_const_mul] at hm
  have hb1_int : ∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (2 * k + 1) ω
          (u (2 * k + 1) ω) -
        Ψ (u (2 * k + 1) ω) (steadyStateOutput hPlant (u (2 * k + 1) ω) w₀)| ∂P ≤
      LΨy * Lhx * (Lfx ^ 2 * ∫ ω, e k ω ∂P + Cu * diminishingRatio (2 * k)) := by
    have hdom : Integrable (fun ω ↦ LΨy * Lhx *
        (Lfx ^ 2 * e k ω + Cu * (diminishingRatio (2 * k) * ‖v k ω‖))) P :=
      (((he_int k).const_mul _).add
        (((hv_int_norm k).const_mul _).const_mul Cu)).const_mul _
    have hm := integral_mono hint1 hdom fun ω ↦
      constDist_odd_pointwise_error_le hPlant hLΨy hΨ_lip w₀ x₀ u₀ v k ω
    rw [integral_const_mul, integral_add ((he_int k).const_mul _)
      (((hv_int_norm k).const_mul _).const_mul Cu), integral_const_mul, integral_const_mul,
      integral_const_mul] at hm
    have hv_bd : Cu * (diminishingRatio (2 * k) * ∫ ω, ‖v k ω‖ ∂P) ≤
        Cu * (diminishingRatio (2 * k) * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hv_norm_le k) (diminishingRatio_nonneg _)) hCu_nn
    have hmul_lh : 0 ≤ LΨy * Lhx := mul_nonneg hLΨy hPlant.Lhx_nonneg
    nlinarith
  have hek := constDist_expected_stateMismatch_le hPlant hΨ_cont w₀ x₀ u₀ hv_meas hv_law k
  have hcoeff_nn : 0 ≤ LΨy * Lhx * (Lfx + Lfx ^ 2) :=
    mul_nonneg (mul_nonneg hLΨy hPlant.Lhx_nonneg)
      (add_nonneg hPlant.Lfx_pos.le (sq_nonneg Lfx))
  have hcomb : (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (2 * k) ω (u (2 * k) ω) -
          Ψ (u (2 * k) ω) (steadyStateOutput hPlant (u (2 * k) ω) w₀)| ∂P) +
        (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (2 * k + 1) ω
            (u (2 * k + 1) ω) -
          Ψ (u (2 * k + 1) ω) (steadyStateOutput hPlant (u (2 * k + 1) ω) w₀)| ∂P) ≤
      LΨy * Lhx * (Lfx + Lfx ^ 2) * ((e0 + Cu / ((1 - Lfx ^ 2) * Lfx)) * Lfx ^ k +
        (Cu * √3 / (1 - Lfx ^ 2)) * diminishingRatio (2 * k)) +
        LΨy * Lhx * Cu * diminishingRatio (2 * k) := by
    have hsum_e : LΨy * Lhx * Lfx * ∫ ω, e k ω ∂P +
          LΨy * Lhx * (Lfx ^ 2 * ∫ ω, e k ω ∂P + Cu * diminishingRatio (2 * k)) =
        LΨy * Lhx * (Lfx + Lfx ^ 2) * ∫ ω, e k ω ∂P +
          LΨy * Lhx * Cu * diminishingRatio (2 * k) := by ring
    have hmul := mul_le_mul_of_nonneg_left hek hcoeff_nn
    linarith
  refine hcomb.trans_eq ?_
  dsimp only [c₀, c_b, ρ, constDistC0, constDistCb, constDistRho, e0, Cu]
  ring

/-- Explicit-constant form of the constant-disturbance oracle-error decay guarantee using
`constDistC0`, `constDistCb`, and `constDistRho`. -/
theorem stepsize_dependent_oracle_error_decay_explicit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P) :
    let e0 := ‖x₀ - steadyStateMap hPlant u₀ w₀‖
    let c₀ := constDistC0 Lfx Lfu Lhx LΨy e0
    let c_b := constDistCb Lfx Lfu Lhx LΨy
    let ρ := constDistRho Lfx
    (∀ t : ℕ, Even t →
      (∫ ω, |feedbackOracle f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω
            (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω) -
          Ψ (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω)
            (steadyStateOutput hPlant
              (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω) w₀)| ∂P) +
      (∫ ω, |feedbackOracle f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (t + 1) ω
            (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (t + 1) ω) -
          Ψ (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (t + 1) ω)
            (steadyStateOutput hPlant
              (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (t + 1) ω) w₀)| ∂P) ≤
        c₀ * ρ ^ (t / 2) + c_b * diminishingRatio t) ∧
    (∀ T : ℕ, Even T →
      feedbackCumOracleError f h hPlant Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v P T ≤
        c₀ / (1 - √ρ) + 2 * c_b * √(T : ℝ)) := by
  intro e0 c₀ c_b ρ
  let w : ℕ → EuclideanSpace ℝ (Fin r) := fun _ ↦ w₀
  let u := feedbackInput f h Ψ w x₀ u₀ diminishingRatio v
  have hpair_even : ∀ t : ℕ, Even t →
      (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v t ω (u t ω) -
            Ψ (u t ω) (steadyStateOutput hPlant (u t ω) w₀)| ∂P) +
        (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (t + 1) ω (u (t + 1) ω) -
            Ψ (u (t + 1) ω) (steadyStateOutput hPlant (u (t + 1) ω) w₀)| ∂P) ≤
        c₀ * ρ ^ (t / 2) + c_b * diminishingRatio t := fun _ ht_even ↦
    constDist_even_pair_error_le hPlant hΨ_cont hLΨy hΨ_lip w₀ x₀ u₀ hv_meas hv_law ht_even
  refine ⟨hpair_even, fun T hTeven ↦ ?_⟩
  have hc0_nn : 0 ≤ c₀ := constDistC0_nonneg hPlant hLΨy (norm_nonneg _)
  have hcb_nn : 0 ≤ c_b := constDistCb_nonneg hPlant hLΨy
  have hρ_pos : 0 < ρ := hPlant.Lfx_pos
  have hρ_lt : ρ < 1 := hPlant.Lfx_lt_one
  have hsqrtρ_lt : √ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hB_pair : feedbackCumOracleError f h hPlant Ψ w x₀ u₀ diminishingRatio v P T =
      ∑ t ∈ evenIndices T,
        ((∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v t ω (u t ω) -
            Ψ (u t ω) (steadyStateOutput hPlant (u t ω) w₀)| ∂P) +
        (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (t + 1) ω (u (t + 1) ω) -
            Ψ (u (t + 1) ω) (steadyStateOutput hPlant (u (t + 1) ω) w₀)| ∂P)) := by
    rw [feedbackCumOracleError_def, ← sum_evenIndices_add_odd hTeven]
  rw [hB_pair]
  have hsum_le : ∑ t ∈ evenIndices T,
      ((∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v t ω (u t ω) -
          Ψ (u t ω) (steadyStateOutput hPlant (u t ω) w₀)| ∂P) +
      (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (t + 1) ω (u (t + 1) ω) -
          Ψ (u (t + 1) ω) (steadyStateOutput hPlant (u (t + 1) ω) w₀)| ∂P)) ≤
      ∑ t ∈ evenIndices T, (c₀ * ρ ^ (t / 2) + c_b * diminishingRatio t) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    exact hpair_even t ((mem_evenIndices_iff_of_even hTeven).mp ht).1
  have hgeom : ∑ t ∈ evenIndices T, c₀ * ρ ^ (t / 2) ≤ c₀ / (1 - √ρ) := by
    rw [sum_evenIndices_eq, ← Finset.mul_sum]
    have hdiv2 : ∀ k : ℕ, (2 * k) / 2 = k := fun k ↦ by omega
    simp_rw [hdiv2]
    have hpow_le : ∀ k : ℕ, ρ ^ k = (√ρ) ^ (2 * k) := fun k ↦ by
      rw [pow_mul, Real.sq_sqrt hρ_pos.le]
    have hsum1 : ∑ k ∈ Finset.range (T / 2), ρ ^ k ≤ ∑ k ∈ Finset.range (T / 2), (√ρ) ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hpow_le k]
      exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrtρ_lt.le (by omega)
    have hsum2 : ∑ k ∈ Finset.range (T / 2), (√ρ) ^ k ≤ 1 / (1 - √ρ) :=
      sum_geom_pow_le (Real.sqrt_nonneg _) hsqrtρ_lt (T / 2)
    have h1 := mul_le_mul_of_nonneg_left (hsum1.trans hsum2) hc0_nn
    refine h1.trans_eq ?_
    ring
  have hδsum : ∑ t ∈ evenIndices T, c_b * diminishingRatio t ≤ 2 * c_b * √(T : ℝ) := by
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_diminishingRatio_le T) hcb_nn
    refine h1.trans_eq ?_
    ring
  calc
    ∑ t ∈ evenIndices T,
      ((∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v t ω (u t ω) -
          Ψ (u t ω) (steadyStateOutput hPlant (u t ω) w₀)| ∂P) +
      (∫ ω, |feedbackOracle f h Ψ w x₀ u₀ diminishingRatio v (t + 1) ω (u (t + 1) ω) -
          Ψ (u (t + 1) ω) (steadyStateOutput hPlant (u (t + 1) ω) w₀)| ∂P))
        ≤ ∑ t ∈ evenIndices T, (c₀ * ρ ^ (t / 2) + c_b * diminishingRatio t) := hsum_le
    _ = ∑ t ∈ evenIndices T, c₀ * ρ ^ (t / 2) +
          ∑ t ∈ evenIndices T, c_b * diminishingRatio t := Finset.sum_add_distrib
    _ ≤ c₀ / (1 - √ρ) + 2 * c_b * √(T : ℝ) := add_le_add hgeom hδsum

/-- Probing-ratio-dependent oracle-error decay under constant disturbances and diminishing probing
`δ_t = 1 / √(t + 1)` (existential form). -/
theorem stepsize_dependent_oracle_error_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w₀ : EuclideanSpace ℝ (Fin r))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P) :
    ∃ c₀ c_b ρ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c_b ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ t : ℕ, Even t →
        (∫ ω, |feedbackOracle f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω
              (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω) -
            Ψ (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω)
              (steadyStateOutput hPlant
                (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω) w₀)| ∂P) +
        (∫ ω, |feedbackOracle f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (t + 1) ω
              (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (t + 1) ω) -
            Ψ (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (t + 1) ω)
              (steadyStateOutput hPlant
                (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v (t + 1) ω) w₀)| ∂P) ≤
          c₀ * ρ ^ (t / 2) + c_b * diminishingRatio t) ∧
      (∀ T : ℕ, Even T →
        feedbackCumOracleError f h hPlant Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v P T ≤
          c₀ / (1 - √ρ) + 2 * c_b * √(T : ℝ)) := by
  have hexp := stepsize_dependent_oracle_error_decay_explicit hPlant hΨ_cont hLΨy hΨ_lip
    w₀ x₀ u₀ hv_meas hv_law
  exact ⟨constDistC0 Lfx Lfu Lhx LΨy ‖x₀ - steadyStateMap hPlant u₀ w₀‖,
    constDistCb Lfx Lfu Lhx LΨy, constDistRho Lfx,
    constDistC0_nonneg hPlant hLΨy (norm_nonneg _),
    constDistCb_nonneg hPlant hLΨy, hPlant.Lfx_pos, hPlant.Lfx_lt_one, hexp.1, hexp.2⟩

/-- Iteration complexity of the two-point feedback optimization rollout under constant disturbance
`w _ = w₀` and diminishing probing ratios `δ_t = 1 / √(t + 1)`, stated directly in terms of the
canonical decay constants `constDistC0`, `constDistCb`, and `constDistRho`. -/
theorem two_point_fo_diminishing_constant_d_complexity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p q r : ℕ} [NeZero p]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin r) →
      EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin q)}
    {Lfx Lfu Lfw Lhx Lhw LΨy LGrad Φlow : ℝ}
    (hPlant : IsContractivePlant f h Lfx Lfu Lfw Lhx Lhw)
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hΨ_cont : Continuous (Function.uncurry Ψ))
    (hLΨy : 0 ≤ LΨy)
    (hΨ_lip : ∀ u y₁ y₂, |Ψ u y₁ - Ψ u y₂| ≤ LΨy * ‖y₁ - y₂‖)
    (w₀ : EuclideanSpace ℝ (Fin r))
    (gradΦ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hSmooth : TauCeti.HasLipschitzGrad LGrad
      (fun u ↦ Ψ u (steadyStateOutput hPlant u w₀)) gradΦ)
    (hLow : ∀ u, Φlow ≤ Ψ u (steadyStateOutput hPlant u w₀))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p))
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {ε : ℝ} (hε : 0 < ε)
    (hgain : 16 * constDistCb Lfx Lfu Lhx LΨy * (√2 + 1) * √(2 * Real.pi * p) ≤ ε)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (hT_gap : 2 * Real.pi * p * (√2 + 1) ^ 2 *
      (4 * (Ψ u₀ (steadyStateOutput hPlant u₀ w₀) - Φlow) + LGrad) ^ 2 / ε ^ 2 ≤ (T : ℝ))
    (hT_log : 8 * Real.pi * p * (√2 + 1) ^ 2 * LGrad ^ 2 / ε ^ 2 *
      (Real.log (2 * (√2 + 1) * √(2 * Real.pi * p) * LGrad / ε)) ^ 2 ≤ (T : ℝ))
    (hT_trans : (8 * (√2 + 1) * √(2 * Real.pi * p) *
        constDistC0 Lfx Lfu Lhx LΨy ‖x₀ - steadyStateMap hPlant u₀ w₀‖ /
        ((1 - √(constDistRho Lfx)) * ε)) ^ 2 ≤ (T : ℝ)) :
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀
          diminishingRatio v t ω)‖ ∂P) ≤ ε := by
  let c₀ := constDistC0 Lfx Lfu Lhx LΨy ‖x₀ - steadyStateMap hPlant u₀ w₀‖
  let c_b := constDistCb Lfx Lfu Lhx LΨy
  let ρ := constDistRho Lfx
  have hc0_nn : 0 ≤ c₀ := constDistC0_nonneg hPlant hLΨy (norm_nonneg _)
  have hcb_nn : 0 ≤ c_b := constDistCb_nonneg hPlant hLΨy
  have hρ_pos : 0 < ρ := hPlant.Lfx_pos
  have hρ_lt : ρ < 1 := hPlant.Lfx_lt_one
  have hsqrtρ_lt : √ρ < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
  have h1sqrtρ : 0 < 1 - √ρ := sub_pos.mpr hsqrtρ_lt
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hsq_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < 4 * (√2 + 1) * √(2 * Real.pi * p) := by positivity
  have hden2_pos : 0 < 2 * (√2 + 1) * √(2 * Real.pi * p) := by positivity
  have hsum_pos : 0 < ∑ t ∈ evenIndices T, diminishingRatio t :=
    lt_of_lt_of_le (by positivity) (sum_diminishingRatio_ge hTeven hT)
  have herr_int : ∀ t < T, Integrable (fun ω ↦
      |feedbackOracle f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω
          (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω) -
        Ψ (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω)
          (steadyStateOutput hPlant
            (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v t ω) w₀)|) P :=
    fun t _ ↦ integrable_constDist_feedback_error hPlant hΨ_cont hLΨy hΨ_lip w₀ x₀ u₀
      hv_meas hv_law t
  have hmin := two_point_fo_min_of_integrable hPlant hΨ_cont hLΨy hΨ_lip (fun _ ↦ w₀)
    (fun _ ↦ gradΦ) (fun _ ↦ hSmooth) (fun _ ↦ hLow) x₀ u₀ diminishingRatio_nonneg
    hv_meas hv_indep hv_law hTeven hT hsum_pos herr_int
  have hmin_simp : (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ (feedbackInput f h Ψ (fun _ ↦ w₀) x₀ u₀
          diminishingRatio v t ω)‖ ∂P) ≤
      (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, diminishingRatio t) *
        ((Ψ u₀ (steadyStateOutput hPlant u₀ w₀) - Φlow) +
          (LGrad / 4) * ∑ t ∈ evenIndices T, diminishingRatio t ^ 2 +
          2 * feedbackCumOracleError f h hPlant Ψ (fun _ ↦ w₀) x₀ u₀ diminishingRatio v P T) := by
    refine hmin.trans_eq ?_
    simp only [sub_self, norm_zero, Finset.sum_const_zero, mul_zero, add_zero]
  have hB_decay := (stepsize_dependent_oracle_error_decay_explicit hPlant hΨ_cont hLΨy hΨ_lip
    w₀ x₀ u₀ hv_meas hv_law).2 T hTeven
  have hB_nn : 0 ≤ 2 * feedbackCumOracleError f h hPlant Ψ (fun _ ↦ w₀) x₀ u₀
      diminishingRatio v P T :=
    mul_nonneg (by norm_num) (feedbackCumOracleError_nonneg hPlant Ψ _ x₀ u₀ _ v P T)
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsqrtT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have htrans_le : 2 * c₀ / (1 - √ρ) ≤
      ε * √(T : ℝ) / (4 * (√2 + 1) * √(2 * Real.pi * p)) := by
    have hsqrt := Real.le_sqrt_of_sq_le hT_trans
    have h1 : 8 * (√2 + 1) * √(2 * Real.pi * p) * c₀ ≤
        ((1 - √ρ) * ε) * √(T : ℝ) := by
      dsimp only [c₀, ρ]
      linarith [(div_le_iff₀ (mul_pos h1sqrtρ hε)).mp hsqrt]
    rw [le_div_iff₀ hden_pos, div_mul_eq_mul_div, div_le_iff₀ h1sqrtρ]
    linarith
  have hcb_le : 4 * c_b * √(T : ℝ) ≤
      ε * √(T : ℝ) / (4 * (√2 + 1) * √(2 * Real.pi * p)) := by
    rw [le_div_iff₀ hden_pos]
    calc
      4 * c_b * √(T : ℝ) * (4 * (√2 + 1) * √(2 * Real.pi * p))
          = (16 * c_b * (√2 + 1) * √(2 * Real.pi * p)) * √(T : ℝ) := by ring
      _ ≤ ε * √(T : ℝ) := by
          dsimp only [c_b]
          exact mul_le_mul_of_nonneg_right hgain hsqrtT_pos.le
  have herr_le : 2 * feedbackCumOracleError f h hPlant Ψ (fun _ ↦ w₀) x₀ u₀
        diminishingRatio v P T ≤
      ε * √(T : ℝ) / (2 * (√2 + 1) * √(2 * Real.pi * p)) := by
    have h2B : 2 * feedbackCumOracleError f h hPlant Ψ (fun _ ↦ w₀) x₀ u₀
        diminishingRatio v P T ≤ 2 * c₀ / (1 - √ρ) + 4 * c_b * √(T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hB_decay (by norm_num : (0 : ℝ) ≤ 2)
      rw [mul_add, ← mul_div_assoc] at hmul
      dsimp only [c₀, c_b, ρ]
      linarith [hmul]
    have hhalf : ε * √(T : ℝ) / (4 * (√2 + 1) * √(2 * Real.pi * p)) +
        ε * √(T : ℝ) / (4 * (√2 + 1) * √(2 * Real.pi * p)) =
        ε * √(T : ℝ) / (2 * (√2 + 1) * √(2 * Real.pi * p)) := by
      field_simp
      ring
    linarith
  exact diminishing_complexity_of_min_bound hSmooth.nonneg
    (sub_nonneg.mpr (hLow u₀)) hB_nn hε hTeven hT hmin_simp herr_le hT_gap hT_log

end ConstantDisturbance

end Papers.arxiv_2608_08979

end

