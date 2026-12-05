module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.MixedGradient

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Policy Regularity Errata (Item 2), $C^1$ Constructor, and Non-Vacuity Witness

Formalizes ERRATA Item 2 regarding literal Assumption 3 (`\label{ass:policy-regularity}`) versus
differentiability of $J(\theta)$ at a specific parameter $\theta_0 = (\phi_0, \kappa_0)$, together
with a global $C^1$/differentiable sufficient-condition constructor
`HasMixedGradientRegularity.of_differentiable` and a concrete non-degenerate joint witness
(`mgWitnessMDP`, `mgWitnessPolicy`, `hasMixedGradientRegularity_witness`).

## Main declarations

- `Papers.«arxiv-2605.14297».HasLiteralPolicyRegularity`: literal a.e. differentiability
  interpretation of Assumption 3 (`\label{ass:policy-regularity}`).
- `Papers.«arxiv-2605.14297».errataRampMDP`, `Papers.«arxiv-2605.14297».errataRampPolicy`:
  explicit 1D clipped-ramp hybrid MDP and linear policy.
- `Papers.«arxiv-2605.14297».not_differentiableAt_objectiveJ_of_literalAssumptions`: counterexample
  showing literal Assumption 3 and `HybridMDP.HasSmoothContinuousDynamics` do not imply
  differentiability of $J$ at the kink $\theta_0 = (0, 0)$.
- `Papers.«arxiv-2605.14297».HasMixedGradientRegularity.of_differentiable`: global
  differentiability sufficient-condition constructor for `HasMixedGradientRegularity`.
- `Papers.«arxiv-2605.14297».mgWitnessMDP`, `Papers.«arxiv-2605.14297».mgWitnessPolicy`,
  `Papers.«arxiv-2605.14297».hasMixedGradientRegularity_witness`: concrete non-degenerate joint
  witness for `HasMixedGradientRegularity`.

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{ass:policy-regularity}` (lines 978--995) and `\label{thm:mixed-gradient}` (lines 387--410).

## Formalization notes

See `Papers/arxiv-2605.14297/README.md` (`## Formalization Notes`, Item 2).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal Papers.arxiv_2605_14297

/-! ### 1. ERRATA Item 2: Literal Assumption 3 and Kink Counterexample -/

/-- Literal formalization of Assumption 3 (`\label{ass:policy-regularity}`, lines 978--995):
bounded costs, continuous and a.e. differentiable policies, and a.e. existence with uniform
bounds on the discrete log-scores and pathwise stage-cost gradients at $\theta = (\phi, \kappa)$.
In `not_differentiableAt_objectiveJ_of_literalAssumptions`, we prove this condition alongside
`HybridMDP.HasSmoothContinuousDynamics` does not imply differentiability of $J$ at $\theta_0$. -/
structure HasLiteralPolicyRegularity
    {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [MeasureSpace Φ] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasureSpace K] {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace Ξ]
    (M : HybridMDP dS p X Ξ) (P : ParamHybridPolicy Φ K dS p X) (s₀ : EuclideanSpace ℝ (Fin dS))
    (φ₀ : Φ) (κ₀ : K) (B_c B_phi B_kappa B_grad_c : ℝ) : Prop where
  hasBoundedCost : M.HasBoundedCost B_c
  score_phi_nonneg : 0 ≤ B_phi
  score_kappa_nonneg : 0 ≤ B_kappa
  grad_cost_nonneg : 0 ≤ B_grad_c
  continuous_disc_prob : ∀ φ s x, ContinuousAt (fun s' ↦ (P.disc φ).prob s' x) s
  ae_differentiableAt_disc_prob : ∀ φ x, ∀ᵐ s ∂volume,
    DifferentiableAt ℝ (fun s' ↦ (P.disc φ).prob s' x) s
  continuous_cont_act : ∀ s x, Continuous (fun κ ↦ (P.cont κ).act s x)
  ae_differentiableAt_cont_act : ∀ s x, ∀ᵐ κ ∂volume,
    DifferentiableAt ℝ (fun κ' ↦ (P.cont κ').act s x) κ
  ae_regular_at_param : ∀ (t : ℕ) (x : Fin (t + 1) → X) (ξ : Fin (t + 1) → Ξ),
    (∀ᵐ φ ∂volume,
      DifferentiableAt ℝ (fun φ' ↦ Real.log ((P.disc φ').prob
        (prefixState M (P.cont κ₀) s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))) φ ∧
      ‖fderiv ℝ (fun φ' ↦ Real.log ((P.disc φ').prob
        (prefixState M (P.cont κ₀) s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))) φ‖ ≤ B_phi) ∧
    (∀ᵐ κ ∂volume,
      DifferentiableAt ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))) κ ∧
      ‖fderiv ℝ (fun κ' ↦ Real.log ((P.disc φ₀).prob
        (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))) κ‖ ≤ B_kappa ∧
      DifferentiableAt ℝ (fun κ' ↦ M.cost (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t))
        (x (Fin.last t), (P.cont κ').act
          (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
        (ξ (Fin.last t))) κ ∧
      ‖fderiv ℝ (fun κ' ↦ M.cost (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t))
        (x (Fin.last t), (P.cont κ').act
          (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
        (ξ (Fin.last t))) κ‖ ≤ B_grad_c)

/-- Explicit 1D piecewise-linear clipped-ramp hybrid MDP (`dS = 1, p = 1, X = Unit, Ξ = Unit`)
with globally continuous and a.e. differentiable cost $c(s, ((), b), ()) = \min(\max(b_0, 0), 1)$
and constant zero state transition $f = 0$. -/
def errataRampMDP : HybridMDP 1 1 Unit Unit where
  stateSet := Set.univ
  contActionSet _ := Set.univ
  cost _ xb _ := min (max (xb.2 0) 0) 1
  step _ _ _ := 0
  noiseLaw := Measure.dirac ()
  isProb_noiseLaw := inferInstance
  measurable_cost _ := (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
    (continuous_snd.comp continuous_fst)).max continuous_const |>.min continuous_const).measurable
  measurable_step _ := measurable_const
  step_mem_stateSet _ _ _ _ _ _ := Set.mem_univ _

@[simp] lemma errataRampMDP_cost (s : EuclideanSpace ℝ (Fin 1))
    (xb : Unit × EuclideanSpace ℝ (Fin 1)) (ξ : Unit) :
    errataRampMDP.cost s xb ξ = min (max (xb.2 0) 0) 1 := by rfl

@[simp] lemma errataRampMDP_step (s : EuclideanSpace ℝ (Fin 1))
    (xb : Unit × EuclideanSpace ℝ (Fin 1)) (ξ : Unit) :
    errataRampMDP.step s xb ξ = 0 := by rfl

/-- Linear continuous policy $b_\kappa(s, ()) = \kappa \cdot e_0$ paired with the unique discrete
policy on `Unit`. -/
def errataRampPolicy : ParamHybridPolicy ℝ ℝ 1 1 Unit where
  disc _ :=
    { prob := fun _ _ ↦ 1
      prob_nonneg := fun _ _ ↦ zero_le_one
      prob_sum_one := fun _ ↦ by simp
      measurable_prob := fun _ ↦ measurable_const }
  cont κ :=
    { act := fun _ _ ↦ κ • WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
      measurable_act := fun _ ↦ measurable_const }

@[simp] lemma errataRampPolicy_disc (φ : ℝ) (s : EuclideanSpace ℝ (Fin 1)) (x : Unit) :
    (errataRampPolicy.disc φ).prob s x = 1 := by rfl

@[simp] lemma errataRampPolicy_cont (κ : ℝ) (s : EuclideanSpace ℝ (Fin 1)) (x : Unit) :
    (errataRampPolicy.cont κ).act s x = κ • WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by rfl

private lemma errataRamp_ae_ne (a : ℝ) :
    ∀ᵐ r : ℝ ∂volume, r ≠ a := by
  rw [ae_iff]; simp

/-- `errataRampMDP` satisfies `HybridMDP.HasSmoothContinuousDynamics`
(`assumption:smoothness-for-continuous`). -/
theorem hasSmoothContinuousDynamics_errataRampMDP :
    errataRampMDP.HasSmoothContinuousDynamics where
  continuousOn_step _ _ := continuousOn_const
  continuousOn_cost _ _ :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd).max
      continuous_const |>.min continuous_const).continuousOn
  ae_differentiableWithinAt_step _ _ :=
    Eventually.of_forall fun _ ↦ differentiableWithinAt_const _
  ae_differentiableWithinAt_cost _ _ := by
    rw [show errataRampMDP.stateSet ×ˢ errataRampMDP.contActionSet () = Set.univ from by
      ext ⟨_, _⟩; simp [errataRampMDP], ae_restrict_iff' MeasurableSet.univ]
    let proj0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
    have hp0_ne (a : ℝ) :
        ∀ᵐ sb : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ∂volume, sb.2 0 ≠ a := by
      have _ := isAddHaarMeasure_volume_pi (Fin 1)
      let H : AffineSubspace ℝ (Fin 1 → ℝ) :=
        AffineSubspace.mk' (fun _ ↦ a) (LinearMap.ker (LinearMap.proj 0))
      have hzero_pi : volume {v : Fin 1 → ℝ | v 0 = a} = 0 :=
        (show {v : Fin 1 → ℝ | v 0 = a} = (H : Set (Fin 1 → ℝ)) by
          ext v; simp [H, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]) ▸
          Measure.addHaar_affineSubspace volume H (fun htop ↦ by
            have hm : Function.update (fun _ : Fin 1 ↦ a) 0 (a + 1) ∈ H := htop ▸ trivial
            simp [H, AffineSubspace.mem_mk', vsub_eq_sub] at hm)
      have hzero_eucl : volume {s : EuclideanSpace ℝ (Fin 1) | s 0 = a} = 0 := by
        have hm_pi : NullMeasurableSet {v : Fin 1 → ℝ | v 0 = a} volume :=
          (((continuous_apply (0 : Fin 1)).measurable : Measurable (fun v : Fin 1 → ℝ ↦ v 0))
            (measurableSet_singleton a)).nullMeasurableSet
        rw [show {s : EuclideanSpace ℝ (Fin 1) | s 0 = a} =
            WithLp.ofLp ⁻¹' {v : Fin 1 → ℝ | v 0 = a} from rfl,
          (PiLp.volume_preserving_ofLp (ι := Fin 1)).measure_preimage hm_pi, hzero_pi]
      exact ae_iff.mpr (by
        rw [show {sb : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | ¬sb.2 0 ≠ a} =
            univ ×ˢ {s : EuclideanSpace ℝ (Fin 1) | s 0 = a} from by ext ⟨s, b⟩; simp,
          Measure.volume_eq_prod, Measure.prod_prod, hzero_eucl, mul_zero])
    filter_upwards [hp0_ne 0, hp0_ne 1] with sb h0 h1 _
    rw [differentiableWithinAt_univ]
    rcases lt_or_gt_of_ne h0 with hs0 | hs0
    · have hev : (fun sb' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          errataRampMDP.cost sb'.1 ((), sb'.2) ()) =ᶠ[𝓝 sb] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(proj0.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds hs0] with p hp
        have hp' : p.2 0 < 0 := hp
        simp [max_eq_right hp'.le]
      exact (differentiableAt_const _).congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne h1 with hs1 | hs1
      · have hev : (fun sb' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            errataRampMDP.cost sb'.1 ((), sb'.2) ()) =ᶠ[𝓝 sb] proj0 := by
          have ho := (proj0.continuous.isOpen_preimage _ isOpen_Ioo).mem_nhds ⟨hs0, hs1⟩
          filter_upwards [ho] with p ⟨hp0, hp1⟩
          have hp0' : 0 < p.2 0 := hp0
          have hp1' : p.2 0 < 1 := hp1
          simp [proj0, max_eq_left hp0'.le, min_eq_left hp1'.le]
        exact proj0.differentiableAt.congr_of_eventuallyEq hev
      · have hev : (fun sb' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            errataRampMDP.cost sb'.1 ((), sb'.2) ()) =ᶠ[𝓝 sb] fun _ ↦ (1 : ℝ) := by
          filter_upwards [(proj0.continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds hs1] with p hp
          have hp' : 1 < p.2 0 := hp
          simp [max_eq_left (by linarith : (0 : ℝ) ≤ p.2 0), min_eq_right hp'.le]
        exact (differentiableAt_const _).congr_of_eventuallyEq hev

/-- `errataRampPolicy` on `errataRampMDP` satisfies `HasLiteralPolicyRegularity` at
$\theta_0 = (0, 0)$ with bounds $B_c = 1, B_\phi = 0, B_\kappa = 0, B_{\nabla c} = 1$. -/
theorem hasLiteralPolicyRegularity_errataRamp :
    HasLiteralPolicyRegularity errataRampMDP errataRampPolicy 0 0 0 1 0 0 1 where
  hasBoundedCost := HybridMDP.hasBoundedCost_iff.2 ⟨zero_le_one, fun _ xb _ ↦ by
    rw [errataRampMDP_cost, abs_le]; constructor <;> [linarith [le_max_right (xb.2 0) 0,
      le_min (le_max_right (xb.2 0) 0) zero_le_one]; exact min_le_right _ _]⟩
  score_phi_nonneg := le_rfl
  score_kappa_nonneg := le_rfl
  grad_cost_nonneg := zero_le_one
  continuous_disc_prob _ _ _ := continuousAt_const
  ae_differentiableAt_disc_prob _ _ := Eventually.of_forall fun _ ↦ differentiableAt_const _
  continuous_cont_act _ _ := continuous_id.smul continuous_const
  ae_differentiableAt_cont_act _ _ :=
    Eventually.of_forall fun _ ↦ differentiableAt_id.smul_const _
  ae_regular_at_param t x ξ := by
    refine ⟨Eventually.of_forall fun φ ↦ ?_, ?_⟩
    · simp [differentiableAt_const]
    · filter_upwards [errataRamp_ae_ne 0, errataRamp_ae_ne 1] with κ h0 h1
      have hlog : Real.log (1 : ℝ) = 0 := Real.log_one
      refine ⟨by simp [hlog, differentiableAt_const], by simp [hlog], ?_⟩
      let f : ℝ → ℝ := fun κ' ↦ min (max κ' 0) 1
      have hf_eq : (fun κ' : ℝ ↦ errataRampMDP.cost
          (prefixState errataRampMDP (errataRampPolicy.cont κ') 0 x ξ t (Nat.le_succ t))
          (x (Fin.last t), (errataRampPolicy.cont κ').act
            (prefixState errataRampMDP (errataRampPolicy.cont κ') 0 x ξ t (Nat.le_succ t))
            (x (Fin.last t))) (ξ (Fin.last t))) = f := funext fun κ' ↦ by
        simp [f, errataRampPolicy_cont, PiLp.smul_apply]
      rw [hf_eq]
      rcases lt_or_gt_of_ne h0 with hk0 | hk0
      · have hev : f =ᶠ[𝓝 κ] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hk0] with r hr
          simp [f, max_eq_right (le_of_lt hr)]
        exact ⟨(differentiableAt_const _).congr_of_eventuallyEq hev, by
          rw [hev.fderiv_eq]; simp⟩
      · rcases lt_or_gt_of_ne h1 with hk1 | hk1
        · have hev : f =ᶠ[𝓝 κ] id := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hk0, hk1⟩] with r ⟨hr0, hr1⟩
            simp [f, max_eq_left hr0.le, min_eq_left hr1.le]
          refine ⟨differentiableAt_id.congr_of_eventuallyEq hev, ?_⟩
          rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.norm_id]
        · have hev : f =ᶠ[𝓝 κ] fun _ ↦ (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hk1] with r hr
            have hr' : 1 < r := hr
            simp [f, max_eq_left (by linarith : (0 : ℝ) ≤ r), min_eq_right hr'.le]
          exact ⟨(differentiableAt_const _).congr_of_eventuallyEq hev, by
            rw [hev.fderiv_eq]; simp⟩

private lemma errataRamp_objectiveJ_eq (φ κ : ℝ) :
    errataRampPolicy.objectiveJ errataRampMDP (1 / 2) 0 (φ, κ) = 2 * min (max κ 0) 1 := by
  have hc : errataRampMDP.HasBoundedCost 1 :=
    hasLiteralPolicyRegularity_errataRamp.hasBoundedCost
  rw [ParamHybridPolicy.objectiveJ_apply,
    valueFn_eq_tsum_stageExpectedCost hc (by norm_num) (by norm_num)]
  have hst : ∀ t : ℕ, stageExpectedCost errataRampMDP (errataRampPolicy.disc φ)
      (errataRampPolicy.cont κ) 0 t = min (max κ 0) 1 := fun t ↦ by
    rw [stageExpectedCost_def]
    have heq : (fun ω : ℕ → Unit × Unit ↦
        trajStepCost errataRampMDP (errataRampPolicy.cont κ) 0 ω t) =
        fun _ ↦ min (max κ 0) 1 := funext fun ω ↦ by
      simp [trajStepCost_apply, errataRampPolicy_cont, PiLp.smul_apply]
    rw [heq, integral_const, probReal_univ, one_smul]
  simp_rw [hst, tsum_mul_right,
    tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
  ring

private lemma errataRamp_not_diff : ¬ DifferentiableAt ℝ
    (fun κ ↦ errataRampPolicy.objectiveJ errataRampMDP (1 / 2) 0 (0, κ)) 0 := by
  intro hdiff
  let g : ℝ → ℝ := fun κ ↦ errataRampPolicy.objectiveJ errataRampMDP (1 / 2) 0 (0, κ)
  have hd : HasDerivAt g (deriv g 0) 0 := hdiff.hasDerivAt
  have hlim_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (g ((n : ℝ) + 1)⁻¹ - g 0)) atTop
      (𝓝 (deriv g 0)) := by
    have hten : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa only [one_div] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall fun _ ↦ inv_ne_zero (by positivity)⟩
    simpa [Function.comp_def, smul_eq_mul, inv_inv] using hd.tendsto_slope_zero.comp hten
  have hlim_l : Tendsto (fun n : ℕ ↦ (-((n : ℝ) + 1)) * (g (-(((n : ℝ) + 1)⁻¹)) - g 0)) atTop
      (𝓝 (deriv g 0)) := by
    have hten : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa only [one_div, neg_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg,
        Eventually.of_forall fun _ ↦ neg_ne_zero.2 (inv_ne_zero (by positivity))⟩
    simpa [Function.comp_def, smul_eq_mul, inv_inv, neg_inv] using hd.tendsto_slope_zero.comp hten
  have hr2 : (fun n : ℕ ↦ ((n : ℝ) + 1) * (g ((n : ℝ) + 1)⁻¹ - g 0)) =
      fun _ ↦ (2 : ℝ) := funext fun n ↦ by
    have hp : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [g]
    rw [errataRamp_objectiveJ_eq, errataRamp_objectiveJ_eq]
    have h0 : min (max (0 : ℝ) 0) 1 = 0 := by norm_num
    simp only [h0, mul_zero, sub_zero, max_eq_left hp.le, min_eq_left hle]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hl0 : (fun n : ℕ ↦ (-((n : ℝ) + 1)) * (g (-(((n : ℝ) + 1)⁻¹)) - g 0)) =
      fun _ ↦ (0 : ℝ) := funext fun n ↦ by
    have hn : -((n : ℝ) + 1)⁻¹ ≤ 0 := neg_nonpos.2 (by positivity)
    dsimp only [g]
    rw [errataRamp_objectiveJ_eq, errataRamp_objectiveJ_eq, max_eq_right hn]
    simp
  rw [hr2] at hlim_r
  rw [hl0] at hlim_l
  have h2 : (2 : ℝ) = deriv g 0 := tendsto_nhds_unique tendsto_const_nhds hlim_r
  have h0 : (0 : ℝ) = deriv g 0 := tendsto_nhds_unique tendsto_const_nhds hlim_l
  linarith

/-- ERRATA Item 2 counterexample: even when a `HybridMDP` satisfies
`HybridMDP.HasSmoothContinuousDynamics` and a `ParamHybridPolicy` satisfies literal Assumption 3
(`HasLiteralPolicyRegularity`), the discounted objective $J(\theta)$ need not be differentiable at
a specific parameter $\theta_0 = (0, 0)$ (here $J(0, \kappa) = 2 \min(\max(\kappa, 0), 1)$ has a
kink at $\kappa = 0$). -/
theorem not_differentiableAt_objectiveJ_of_literalAssumptions :
    errataRampMDP.HasSmoothContinuousDynamics ∧
    HasLiteralPolicyRegularity errataRampMDP errataRampPolicy 0 0 0 1 0 0 1 ∧
    ¬ DifferentiableAt ℝ (fun κ ↦ errataRampPolicy.objectiveJ errataRampMDP (1 / 2) 0 (0, κ)) 0 ∧
    ¬ DifferentiableAt ℝ (errataRampPolicy.objectiveJ errataRampMDP (1 / 2) 0) (0, 0) := by
  refine ⟨hasSmoothContinuousDynamics_errataRampMDP, hasLiteralPolicyRegularity_errataRamp,
    errataRamp_not_diff, fun hjoint ↦ errataRamp_not_diff
      (hjoint.comp 0 ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id))⟩

/-! ### 2. Global $C^1$ / Differentiable Regularity Constructor -/

/-- Sufficient global differentiability conditions yielding `HasMixedGradientRegularity` on any
open ball / preconnected open neighborhoods $U_\Phi \ni \phi_0$ and $U_K \ni \kappa_0$. -/
theorem HasMixedGradientRegularity.of_differentiable
    {Φ K : Type*} [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ] [CompleteSpace Φ]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {dS p : ℕ} {X Ξ : Type*} [Fintype X] [MeasurableSpace Ξ]
    {M : HybridMDP dS p X Ξ} {P : ParamHybridPolicy Φ K dS p X} {γ : ℝ}
    {s₀ : EuclideanSpace ℝ (Fin dS)} {U_Φ : Set Φ} {U_K : Set K}
    {φ₀ : Φ} {κ₀ : K} {B_c B_phi B_s B_kappa B_grad_c : ℝ}
    (hCost : M.HasBoundedCost B_c) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hUφ_open : IsOpen U_Φ) (hUφ_conn : IsPreconnected U_Φ) (hφ₀ : φ₀ ∈ U_Φ)
    (hUκ_open : IsOpen U_K) (hUκ_conn : IsPreconnected U_K) (hκ₀ : κ₀ ∈ U_K)
    (hBφ : 0 ≤ B_phi) (hBs : 0 ≤ B_s) (hBκ : 0 ≤ B_kappa) (hBgc : 0 ≤ B_grad_c)
    (hPos : ∀ φ ∈ U_Φ, ∀ s x, 0 < (P.disc φ).prob s x)
    (hDiffPhi : ∀ φ ∈ U_Φ, ∀ s x, DifferentiableAt ℝ (fun φ' ↦ (P.disc φ').prob s x) φ)
    (hBdPhi : ∀ φ ∈ U_Φ, ∀ s x,
      ‖fderiv ℝ (fun φ' ↦ Real.log ((P.disc φ').prob s x)) φ‖ ≤ B_phi)
    (hDiffS : ∀ φ ∈ U_Φ, ∀ s x, DifferentiableAt ℝ (fun s' ↦ (P.disc φ).prob s' x) s)
    (hBdS : ∀ φ ∈ U_Φ, ∀ s x,
      ‖fderiv ℝ (fun s' ↦ Real.log ((P.disc φ).prob s' x)) s‖ ≤ B_s)
    (hJointProb : ∀ φ ∈ U_Φ, ∀ s x,
      HasFDerivAt (fun ps : Φ × EuclideanSpace ℝ (Fin dS) ↦ (P.disc ps.1).prob ps.2 x)
        ((fderiv ℝ (fun φ' ↦ (P.disc φ').prob s x) φ).comp (ContinuousLinearMap.fst ℝ _ _) +
         (fderiv ℝ (fun s' ↦ (P.disc φ).prob s' x) s).comp (ContinuousLinearMap.snd ℝ _ _))
        (φ, s))
    (hTraj : ∀ (t : ℕ) (x : Fin (t + 1) → X),
      ∀ᵐ ξ ∂(Measure.pi (fun _ : Fin (t + 1) ↦ M.noiseLaw)), ∀ κ ∈ U_K,
        (∀ u : Fin (t + 1),
          DifferentiableAt ℝ (fun κ' ↦
            prefixState M (P.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) κ ∧
          ‖fderiv ℝ (fun κ' ↦
            prefixState M (P.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) κ‖ ≤ B_kappa) ∧
        DifferentiableAt ℝ (fun κ' ↦ M.cost
          (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t))
          (x (Fin.last t), (P.cont κ').act
            (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
          (ξ (Fin.last t))) κ ∧
        ‖fderiv ℝ (fun κ' ↦ M.cost
          (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t))
          (x (Fin.last t), (P.cont κ').act
            (prefixState M (P.cont κ') s₀ x ξ t (Nat.le_succ t)) (x (Fin.last t)))
          (ξ (Fin.last t))) κ‖ ≤ B_grad_c) :
    HasMixedGradientRegularity M P γ s₀ U_Φ U_K φ₀ κ₀
      B_c B_phi (B_s * B_kappa) B_grad_c where
  hasBoundedCost := hCost
  gamma_nonneg := hγ0
  gamma_lt_one := hγ1
  isOpen_U_phi := hUφ_open
  isPreconnected_U_phi := hUφ_conn
  mem_U_phi := hφ₀
  isOpen_U_kappa := hUκ_open
  isPreconnected_U_kappa := hUκ_conn
  mem_U_kappa := hκ₀
  score_phi_nonneg := hBφ
  score_kappa_nonneg := mul_nonneg hBs hBκ
  grad_cost_nonneg := hBgc
  prob_pos := hPos
  differentiableAt_prob_phi := hDiffPhi
  norm_fderiv_log_prob_phi_le := hBdPhi
  ae_regular_kappa t x := by
    filter_upwards [hTraj t x] with ξ hξ φ hφ κ hκ
    obtain ⟨hstates, hck, hcbd⟩ := hξ κ hκ
    refine ⟨fun u ↦ ?_, hck, hcbd⟩
    have hd_st : DifferentiableAt ℝ (fun κ' ↦
        prefixState M (P.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) κ := (hstates u).1
    let g : Φ × K → Φ × EuclideanSpace ℝ (Fin dS) := fun θ' ↦
      (θ'.1, prefixState M (P.cont θ'.2) s₀ x ξ u.1 (Nat.le_of_lt u.2))
    let f_prob : Φ × EuclideanSpace ℝ (Fin dS) → ℝ := fun ps ↦ (P.disc ps.1).prob ps.2 (x u)
    have hmap : DifferentiableAt ℝ g (φ, κ) := by
      refine DifferentiableAt.prodMk differentiableAt_fst ?_
      change DifferentiableAt ℝ ((fun κ' ↦
        prefixState M (P.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) ∘ Prod.snd) (φ, κ)
      exact hd_st.comp (φ, κ) differentiableAt_snd
    have hf_diff : DifferentiableAt ℝ f_prob (g (φ, κ)) :=
      (hJointProb φ hφ (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2))
        (x u)).differentiableAt
    have hcomp : DifferentiableAt ℝ (fun θ' : Φ × K ↦ (P.disc θ'.1).prob
        (prefixState M (P.cont θ'.2) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u)) (φ, κ) :=
      hf_diff.comp (φ, κ) hmap
    refine ⟨hcomp, ?_⟩
    have hlog : HasFDerivAt (fun s' ↦ Real.log ((P.disc φ).prob s' (x u)))
        (((P.disc φ).prob (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)) (x u))⁻¹ •
          fderiv ℝ (fun s' ↦ (P.disc φ).prob s' (x u))
            (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)))
        (prefixState M (P.cont κ) s₀ x ξ u.1 (Nat.le_of_lt u.2)) :=
      (hDiffS φ hφ _ (x u)).hasFDerivAt.log (hPos φ hφ _ (x u)).ne'
    change ‖fderiv ℝ ((fun s' ↦ Real.log ((P.disc φ).prob s' (x u))) ∘
      fun κ' ↦ prefixState M (P.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) κ‖ ≤ B_s * B_kappa
    rw [fderiv_comp κ hlog.differentiableAt hd_st]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hBdS φ hφ _ (x u))
      (hstates u).2 (norm_nonneg _) hBs)

/-! ### 3. Joint Non-Vacuity Witness for `HasMixedGradientRegularity` -/

/-- Bounded-cost contractive 2-mode hybrid MDP witness (`dS = 1, p = 1, X = Fin 2, Ξ = Unit`). -/
def mgWitnessMDP : HybridMDP 1 1 (Fin 2) Unit where
  stateSet := Set.univ
  contActionSet _ := Set.univ
  cost s xb _ := (1 / 2 : ℝ) * Real.sin (s 0) +
    (1 / 2 : ℝ) * (if xb.1 = 1 then Real.cos (xb.2 0) else Real.sin (xb.2 0))
  step s xb _ := WithLp.toLp 2 fun _ ↦
    (1 / 2 : ℝ) * Real.sin (s 0) + (1 / 2 : ℝ) * Real.cos (xb.2 0)
  noiseLaw := Measure.dirac ()
  isProb_noiseLaw := inferInstance
  measurable_cost x := by
    have hs : Continuous (fun y : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Unit ↦
        Real.sin (y.1.1 0)) :=
      Real.continuous_sin.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_fst.comp continuous_fst))
    have hc : Continuous (fun y : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Unit ↦
        Real.cos (y.1.2 0)) :=
      Real.continuous_cos.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_snd.comp continuous_fst))
    have hsb : Continuous (fun y : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × Unit ↦
        Real.sin (y.1.2 0)) :=
      Real.continuous_sin.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_snd.comp continuous_fst))
    by_cases hx : x = 1
    · simp only [hx, ↓reduceIte]
      exact ((continuous_const.mul hs).add (continuous_const.mul hc)).measurable
    · simp only [hx, ↓reduceIte]
      exact ((continuous_const.mul hs).add (continuous_const.mul hsb)).measurable
  measurable_step _ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
      (Real.continuous_sin.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_fst.comp continuous_fst))).const_mul (1 / 2 : ℝ) |>.add
      ((Real.continuous_cos.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (continuous_snd.comp continuous_fst))).const_mul (1 / 2 : ℝ)))).measurable
  step_mem_stateSet _ _ _ _ _ _ := Set.mem_univ _

/-- Smooth parameterized hybrid policy witness: state-dependent logistic softmax discrete policy +
state/mode-dependent affine-trigonometric continuous policy. -/
def mgWitnessPolicy : ParamHybridPolicy ℝ ℝ 1 1 (Fin 2) where
  disc φ :=
    { prob := fun s x ↦ if x = 0 then (1 + Real.exp (-(φ * Real.sin (s 0))))⁻¹ else
        (1 + Real.exp (φ * Real.sin (s 0)))⁻¹
      prob_nonneg := fun _ x ↦ by split_ifs <;> positivity
      prob_sum_one := fun s ↦ by
        rw [Fin.sum_univ_two]
        simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Real.exp_neg]
        have he : 0 < Real.exp (φ * Real.sin (s 0)) := Real.exp_pos _
        field_simp [he.ne']
        ring
      measurable_prob := fun x ↦ by
        have hs : Continuous (fun s : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (s 0)) :=
          Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
        by_cases hx : x = 0
        · simp only [hx, ↓reduceIte]
          exact ((continuous_const.add
            (Real.continuous_exp.comp (continuous_const.mul hs).neg)).inv₀
            fun _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne').measurable
        · simp only [hx, ↓reduceIte]
          exact ((continuous_const.add
            (Real.continuous_exp.comp (continuous_const.mul hs))).inv₀
            fun _ ↦ (add_pos zero_lt_one (Real.exp_pos _)).ne').measurable }
  cont κ :=
    { act := fun s x ↦ WithLp.toLp 2 fun _ ↦
        (1 / 4 : ℝ) * Real.sin (s 0) + κ + if x = 1 then 1 else 0
      measurable_act := fun _ ↦
        ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
          (((Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)).const_mul
            (1 / 4 : ℝ)).add continuous_const).add continuous_const)).measurable }

private def mgWitnessProbFDeriv (φ : ℝ) (s : EuclideanSpace ℝ (Fin 1)) (x : Fin 2) :
    ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  let sgn : ℝ := if x = 0 then -1 else 1
  let u := sgn * (φ * Real.sin (s 0))
  let linS := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let w := -(Real.exp u / (1 + Real.exp u) ^ 2)
  (w * (sgn * Real.sin (s 0))) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1)) +
    (w * (sgn * φ * Real.cos (s 0))) •
      (linS.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))))

private lemma mgWitness_prob_fderiv (φ : ℝ) (s : EuclideanSpace ℝ (Fin 1)) (x : Fin 2) :
    HasFDerivAt
      (fun ps : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (mgWitnessPolicy.disc ps.1).prob ps.2 x)
      (mgWitnessProbFDeriv φ s x) (φ, s) := by
  dsimp only [mgWitnessProbFDeriv]
  let sgn : ℝ := if x = 0 then -1 else 1
  let u := sgn * (φ * Real.sin (s 0))
  let linS := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let w := -(Real.exp u / (1 + Real.exp u) ^ 2)
  change HasFDerivAt _
    ((w * (sgn * Real.sin (s 0))) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1)) +
     (w * (sgn * φ * Real.cos (s 0))) •
       (linS.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))))) (φ, s)
  have hprob : (fun ps : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (mgWitnessPolicy.disc ps.1).prob ps.2 x) =
      fun ps ↦ (1 + Real.exp (sgn * (ps.1 * Real.sin (ps.2 0))))⁻¹ := funext fun ps ↦ by
    dsimp only [mgWitnessPolicy, sgn]
    by_cases hx : x = 0 <;> simp [hx]
  rw [hprob]
  have h1 : HasFDerivAt (fun ps : ℝ × EuclideanSpace ℝ (Fin 1) ↦ ps.1)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))) (φ, s) :=
    hasFDerivAt_fst
  have hproj : HasFDerivAt (fun ps : ℝ × EuclideanSpace ℝ (Fin 1) ↦ ps.2 0)
      (linS.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)))) (φ, s) :=
    (linS.comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp [linS])
  have h2 : HasFDerivAt (fun ps : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.sin (ps.2 0))
      (Real.cos (s 0) • (linS.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)))))
      (φ, s) := by
    have hs := (Real.hasDerivAt_sin (s 0)).comp_hasFDerivAt (φ, s) hproj
    exact hs
  have harg : HasFDerivAt (fun ps : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        sgn * (ps.1 * Real.sin (ps.2 0)))
      ((sgn * Real.sin (s 0)) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1)) +
       (sgn * φ * Real.cos (s 0)) • (linS.comp (ContinuousLinearMap.snd ℝ ℝ _))) (φ, s) := by
    have hmul := (h1.mul h2).const_mul sgn
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨w1, w2⟩
    simp [smul_eq_mul]
    ring
  have hout : HasDerivAt (fun v : ℝ ↦ (1 + Real.exp v)⁻¹) w u := by
    have hex : HasDerivAt (fun v : ℝ ↦ 1 + Real.exp v) (Real.exp u) u := by
      simpa using (Real.hasDerivAt_exp u).const_add 1
    have hinv := hex.inv (add_pos zero_lt_one (Real.exp_pos u)).ne'
    exact hinv.congr_deriv (by dsimp only [w]; ring)
  have hcomp := hout.comp_hasFDerivAt (φ, s) harg
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨w1, w2⟩
  simp [smul_eq_mul]
  ring

private lemma mgWitness_prefix_deriv (s₀ : EuclideanSpace ℝ (Fin 1)) (κ : ℝ) {t : ℕ}
    (x : Fin (t + 1) → Fin 2) (ξ : Fin (t + 1) → Unit) :
    ∀ (u : ℕ) (hu : u ≤ t + 1),
      ∃ d : ℝ,
        HasDerivAt (fun κ' : ℝ ↦
          (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ u hu) 0) d κ ∧
        |d| ≤ 2
  | 0, _ => ⟨0, by simpa using hasDerivAt_const κ (s₀ 0), by norm_num⟩
  | u + 1, hu => by
    obtain ⟨d, hd, hbd⟩ := mgWitness_prefix_deriv s₀ κ x ξ u (Nat.le_of_succ_le hu)
    let sκ := fun κ' : ℝ ↦ (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ u
      (Nat.le_of_succ_le hu)) 0
    let idx : ℝ := if x ⟨u, hu⟩ = 1 then 1 else 0
    let bκ := fun κ' : ℝ ↦ (1 / 4 : ℝ) * Real.sin (sκ κ') + κ' + idx
    have hs_eq : (fun κ' : ℝ ↦
          (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ (u + 1) hu) 0) =
        fun κ' ↦ (1 / 2 : ℝ) * Real.sin (sκ κ') + (1 / 2 : ℝ) * Real.cos (bκ κ') :=
      funext fun κ' ↦ by
        rw [prefixState_succ]
        simp [mgWitnessMDP, mgWitnessPolicy, sκ, bκ, idx]
    have hsin_s : HasDerivAt (fun κ' ↦ Real.sin (sκ κ')) (Real.cos (sκ κ) * d) κ :=
      (Real.hasDerivAt_sin (sκ κ)).comp κ hd
    have hb_d : HasDerivAt bκ ((1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1) κ :=
      ((hsin_s.const_mul (1 / 4 : ℝ)).add (hasDerivAt_id κ)).add_const idx
    have hcos_b : HasDerivAt (fun κ' ↦ Real.cos (bκ κ'))
        ((-Real.sin (bκ κ)) * ((1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1)) κ :=
      (Real.hasDerivAt_cos (bκ κ)).comp κ hb_d
    have hfull := (hsin_s.const_mul (1 / 2 : ℝ)).add (hcos_b.const_mul (1 / 2 : ℝ))
    refine ⟨_, hfull.congr_of_eventuallyEq (Eventually.of_forall fun κ' ↦ congrFun hs_eq κ'), ?_⟩
    have hc1 := Real.abs_cos_le_one (sκ κ)
    have hs1 := Real.abs_sin_le_one (bκ κ)
    have hdb : |(1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1| ≤ 3 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num, show |(1 : ℝ)| = 1 by norm_num]
      nlinarith [abs_nonneg d, mul_le_mul hc1 hbd (abs_nonneg d) zero_le_one]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_neg]
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have ht1 : |Real.cos (sκ κ)| * |d| ≤ 2 :=
      (mul_le_mul hc1 hbd (abs_nonneg d) zero_le_one).trans (by norm_num)
    have ht2 : |Real.sin (bκ κ)| * |(1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1| ≤ 3 / 2 :=
      (mul_le_mul hs1 hdb (abs_nonneg _) zero_le_one).trans (by norm_num)
    linarith

/-- Concrete non-degenerate joint witness satisfying `HasMixedGradientRegularity` at any
$(s_0, \phi_0, \kappa_0)$ on `U_Φ = Metric.ball φ₀ 1` and `U_K = Set.univ`. -/
theorem hasMixedGradientRegularity_witness (s₀ : EuclideanSpace ℝ (Fin 1)) (φ₀ κ₀ : ℝ) :
    HasMixedGradientRegularity mgWitnessMDP mgWitnessPolicy (1 / 2) s₀
      (Metric.ball φ₀ 1) Set.univ φ₀ κ₀ 1 1 ((|φ₀| + 1) * 2) 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let linS := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hlinS_norm : ‖linS‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa [linS] using PiLp.norm_apply_le w 0
  refine HasMixedGradientRegularity.of_differentiable
    (HybridMDP.hasBoundedCost_iff.2 ⟨zero_le_one, fun s xb _ ↦ ?_⟩)
    (by norm_num) (by norm_num) Metric.isOpen_ball (convex_ball φ₀ 1).isPreconnected
    (Metric.mem_ball_self zero_lt_one) isOpen_univ isPreconnected_univ (Set.mem_univ κ₀)
    zero_le_one (by positivity) (by norm_num) (by norm_num)
    (fun φ _ s x ↦ by dsimp [mgWitnessPolicy]; split_ifs <;> positivity)
    (fun φ _ s x ↦ ?_) (fun φ _ s x ↦ ?_) (fun φ _ s x ↦ ?_) (fun φ hφ s x ↦ ?_)
    (fun φ _ s x ↦ ?_) (fun t x ↦ Eventually.of_forall fun ξ κ _ ↦ ?_)
  · dsimp only [mgWitnessMDP]
    have h1 := Real.abs_sin_le_one (s 0)
    have h2 : |if xb.1 = 1 then Real.cos (xb.2 0) else Real.sin (xb.2 0)| ≤ 1 := by
      split_ifs <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith)
  · have hm : HasFDerivAt (fun φ' : ℝ ↦ (φ', s))
        (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 1))) φ :=
      ((hasFDerivAt_id φ).prodMk (hasFDerivAt_const s φ)).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro r; simp)
    exact ((mgWitness_prob_fderiv φ s x).comp φ hm).differentiableAt
  · have hm : HasFDerivAt (fun φ' : ℝ ↦ (φ', s))
        (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 1))) φ :=
      ((hasFDerivAt_id φ).prodMk (hasFDerivAt_const s φ)).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro r; simp)
    have hfd0 := (mgWitness_prob_fderiv φ s x).comp φ hm
    have hpos : 0 < (mgWitnessPolicy.disc φ).prob s x := by
      dsimp [mgWitnessPolicy]; split_ifs <;> positivity
    have hlog0 := hfd0.log hpos.ne'
    have hlog : HasFDerivAt (fun φ' ↦ Real.log ((mgWitnessPolicy.disc φ').prob s x)) _ φ := hlog0
    let sgn : ℝ := if x = 0 then -1 else 1
    let u := sgn * (φ * Real.sin (s 0))
    have hprob_eq : (mgWitnessPolicy.disc φ).prob s x = (1 + Real.exp u)⁻¹ := by
      dsimp [mgWitnessPolicy, sgn, u]; by_cases hx : x = 0 <;> simp [hx]
    have hnorm :
        ‖fderiv ℝ (fun φ' ↦ Real.log ((mgWitnessPolicy.disc φ').prob s x)) φ‖ =
          ‖(-(Real.exp u / (1 + Real.exp u)) * (sgn * Real.sin (s 0))) •
            ContinuousLinearMap.id ℝ ℝ‖ := by
      rw [hlog.fderiv]
      congr 1
      apply ContinuousLinearMap.ext; intro r
      dsimp only [Function.comp_def]
      rw [hprob_eq]
      dsimp only [mgWitnessProbFDeriv, sgn, u]
      by_cases hx : x = 0 <;>
        simp [hx, ContinuousLinearMap.coe_snd'] <;>
        field_simp [(add_pos zero_lt_one (Real.exp_pos _)).ne']
    rw [hnorm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_mul]
    have hfrac : |Real.exp u / (1 + Real.exp u)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (Real.exp_pos u).le (add_pos zero_lt_one (Real.exp_pos u)).le)]
      exact div_le_one_of_le₀ (by linarith [Real.exp_pos u])
        (add_pos zero_lt_one (Real.exp_pos u)).le
    have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    rw [hsgn, one_mul]
    exact (mul_le_mul hfrac (Real.abs_sin_le_one (s 0)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  · have hm : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin 1) ↦ (φ, s'))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 1))) s :=
      ((hasFDerivAt_const φ s).prodMk (hasFDerivAt_id s)).congr_fderiv
        (by ext1 w; simp)
    exact ((mgWitness_prob_fderiv φ s x).comp s hm).differentiableAt
  · have hm : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin 1) ↦ (φ, s'))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 1))) s :=
      ((hasFDerivAt_const φ s).prodMk (hasFDerivAt_id s)).congr_fderiv
        (by ext1 w; simp)
    have hfd0 := (mgWitness_prob_fderiv φ s x).comp s hm
    have hpos : 0 < (mgWitnessPolicy.disc φ).prob s x := by
      dsimp [mgWitnessPolicy]; split_ifs <;> positivity
    have hlog0 := hfd0.log hpos.ne'
    have hlog : HasFDerivAt (fun s' ↦ Real.log ((mgWitnessPolicy.disc φ).prob s' x)) _ s := hlog0
    let sgn : ℝ := if x = 0 then -1 else 1
    let u := sgn * (φ * Real.sin (s 0))
    have hprob_eq : (mgWitnessPolicy.disc φ).prob s x = (1 + Real.exp u)⁻¹ := by
      dsimp [mgWitnessPolicy, sgn, u]; by_cases hx : x = 0 <;> simp [hx]
    have hnorm :
        ‖fderiv ℝ (fun s' ↦ Real.log ((mgWitnessPolicy.disc φ).prob s' x)) s‖ =
          ‖(-(Real.exp u / (1 + Real.exp u)) * (sgn * φ * Real.cos (s 0))) • linS‖ := by
      rw [hlog.fderiv]
      congr 1
      apply ContinuousLinearMap.ext; intro w
      dsimp only [Function.comp_def]
      rw [hprob_eq]
      dsimp only [mgWitnessProbFDeriv, linS, sgn, u]
      by_cases hx : x = 0 <;>
        simp [hx, ContinuousLinearMap.coe_snd'] <;>
        field_simp [(add_pos zero_lt_one (Real.exp_pos _)).ne']
    rw [hnorm, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul]
    have hfrac : |Real.exp u / (1 + Real.exp u)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (Real.exp_pos u).le (add_pos zero_lt_one (Real.exp_pos u)).le)]
      exact div_le_one_of_le₀ (by linarith [Real.exp_pos u])
        (add_pos zero_lt_one (Real.exp_pos u)).le
    have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hφ_bd : |φ| ≤ |φ₀| + 1 := by
      have hdist : |φ - φ₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hφ
      have htri : |φ| ≤ |φ - φ₀| + |φ₀| := by simpa using abs_add_le (φ - φ₀) φ₀
      linarith
    rw [hsgn, one_mul]
    have hm1 : |Real.exp u / (1 + Real.exp u)| * (|φ| * |Real.cos (s 0)|) ≤ |φ₀| + 1 :=
      (mul_le_mul hfrac ((mul_le_mul hφ_bd (Real.abs_cos_le_one _) (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)) (by positivity) zero_le_one).trans_eq
        (one_mul _)
    exact (mul_le_mul hm1 hlinS_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · have h1 : HasFDerivAt (fun φ' : ℝ ↦ (φ', s))
        (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 1))) φ :=
      ((hasFDerivAt_id φ).prodMk (hasFDerivAt_const s φ)).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro r; simp)
    have h2 : HasFDerivAt (fun s' : EuclideanSpace ℝ (Fin 1) ↦ (φ, s'))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 1))) s :=
      ((hasFDerivAt_const φ s).prodMk (hasFDerivAt_id s)).congr_fderiv
        (by ext1 w; simp)
    have hj := mgWitness_prob_fderiv φ s x
    have hfd1_0 := hj.comp φ h1
    have hfd2_0 := hj.comp s h2
    have hfd1 : HasFDerivAt (fun φ' ↦ (mgWitnessPolicy.disc φ').prob s x) _ φ := hfd1_0
    have hfd2 : HasFDerivAt (fun s' ↦ (mgWitnessPolicy.disc φ).prob s' x) _ s := hfd2_0
    rw [hfd1.fderiv, hfd2.fderiv]
    refine hj.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨w1, w2⟩
    dsimp only [mgWitnessProbFDeriv]
    by_cases hx : x = 0 <;>
      simp [hx, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  · refine ⟨fun u ↦ ?_, ?_, ?_⟩
    · obtain ⟨d, hd, hbd⟩ := mgWitness_prefix_deriv s₀ κ x ξ u.1 (Nat.le_of_lt u.2)
      have hst : (fun κ' : ℝ ↦
            prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ u.1 (Nat.le_of_lt u.2)) =
          fun κ' ↦ (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ u.1
            (Nat.le_of_lt u.2)) 0 • e₀ := funext fun κ' ↦ by
        ext i; fin_cases i
        simp [e₀]
      have hfd := hd.hasFDerivAt.smul_const e₀
      rw [hst]
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [hfd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun r ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
        norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, smul_eq_mul, abs_mul]
      rw [mul_comm |r| |d|]
      exact mul_le_mul hbd le_rfl (abs_nonneg r) zero_le_two
    · obtain ⟨d, hd, _⟩ := mgWitness_prefix_deriv s₀ κ x ξ t (Nat.le_succ t)
      let sκ := fun κ' : ℝ ↦ (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ t
        (Nat.le_succ t)) 0
      let idx : ℝ := if x (Fin.last t) = 1 then 1 else 0
      let bκ := fun κ' : ℝ ↦ (1 / 4 : ℝ) * Real.sin (sκ κ') + κ' + idx
      have hb_d : HasDerivAt bκ ((1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1) κ :=
        ((((Real.hasDerivAt_sin (sκ κ)).comp κ hd).const_mul (1 / 4 : ℝ)).add
          (hasDerivAt_id κ)).add_const idx
      have hc_eq : (fun κ' : ℝ ↦ mgWitnessMDP.cost
            (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ t (Nat.le_succ t))
            (x (Fin.last t), (mgWitnessPolicy.cont κ').act
              (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ t (Nat.le_succ t))
              (x (Fin.last t))) (ξ (Fin.last t))) =
          fun κ' ↦ (1 / 2 : ℝ) * Real.sin (sκ κ') + (1 / 2 : ℝ) *
            (if x (Fin.last t) = 1 then Real.cos (bκ κ') else Real.sin (bκ κ')) :=
        funext fun κ' ↦ by simp [mgWitnessMDP, mgWitnessPolicy, sκ, bκ, idx]
      rw [hc_eq]
      by_cases hx : x (Fin.last t) = 1
      · simp only [hx, ↓reduceIte]
        exact ((((Real.hasDerivAt_sin (sκ κ)).comp κ hd).const_mul (1 / 2 : ℝ)).add
          (((Real.hasDerivAt_cos (bκ κ)).comp κ hb_d).const_mul (1 / 2 : ℝ))).differentiableAt
      · simp only [hx, ↓reduceIte]
        exact ((((Real.hasDerivAt_sin (sκ κ)).comp κ hd).const_mul (1 / 2 : ℝ)).add
          (((Real.hasDerivAt_sin (bκ κ)).comp κ hb_d).const_mul (1 / 2 : ℝ))).differentiableAt
    · obtain ⟨d, hd, hbd⟩ := mgWitness_prefix_deriv s₀ κ x ξ t (Nat.le_succ t)
      let sκ := fun κ' : ℝ ↦ (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ t
        (Nat.le_succ t)) 0
      let idx : ℝ := if x (Fin.last t) = 1 then 1 else 0
      let bκ := fun κ' : ℝ ↦ (1 / 4 : ℝ) * Real.sin (sκ κ') + κ' + idx
      have hsin_s := (Real.hasDerivAt_sin (sκ κ)).comp κ hd
      have hb_d : HasDerivAt bκ ((1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1) κ :=
        ((hsin_s.const_mul (1 / 4 : ℝ)).add (hasDerivAt_id κ)).add_const idx
      have hc_eq : (fun κ' : ℝ ↦ mgWitnessMDP.cost
            (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ t (Nat.le_succ t))
            (x (Fin.last t), (mgWitnessPolicy.cont κ').act
              (prefixState mgWitnessMDP (mgWitnessPolicy.cont κ') s₀ x ξ t (Nat.le_succ t))
              (x (Fin.last t))) (ξ (Fin.last t))) =
          fun κ' ↦ (1 / 2 : ℝ) * Real.sin (sκ κ') + (1 / 2 : ℝ) *
            (if x (Fin.last t) = 1 then Real.cos (bκ κ') else Real.sin (bκ κ')) :=
        funext fun κ' ↦ by simp [mgWitnessMDP, mgWitnessPolicy, sκ, bκ, idx]
      rw [hc_eq, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
      have hdb : |(1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1| ≤ 3 / 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num,
          show |(1 : ℝ)| = 1 by norm_num]
        nlinarith [Real.abs_cos_le_one (sκ κ), abs_nonneg d,
          mul_le_mul (Real.abs_cos_le_one (sκ κ)) hbd (abs_nonneg d) zero_le_one]
      have ht1 : |Real.cos (sκ κ)| * |d| ≤ 2 :=
        (mul_le_mul (Real.abs_cos_le_one (sκ κ)) hbd (abs_nonneg d) zero_le_one).trans
          (by norm_num)
      by_cases hx : x (Fin.last t) = 1
      · simp only [hx, ↓reduceIte]
        have hd_c : HasDerivAt (fun κ' ↦ (1 / 2 : ℝ) * Real.sin (sκ κ') +
              (1 / 2 : ℝ) * Real.cos (bκ κ')) _ κ :=
          (hsin_s.const_mul (1 / 2 : ℝ)).add
            (((Real.hasDerivAt_cos (bκ κ)).comp κ hb_d).const_mul (1 / 2 : ℝ))
        rw [hd_c.deriv]
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul, abs_neg]
        rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        have ht2 : |Real.sin (bκ κ)| * |(1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1| ≤ 3 / 2 :=
          (mul_le_mul (Real.abs_sin_le_one _) hdb (abs_nonneg _) zero_le_one).trans (by norm_num)
        linarith
      · simp only [hx, ↓reduceIte]
        have hd_c : HasDerivAt (fun κ' ↦ (1 / 2 : ℝ) * Real.sin (sκ κ') +
              (1 / 2 : ℝ) * Real.sin (bκ κ')) _ κ :=
          (hsin_s.const_mul (1 / 2 : ℝ)).add
            (((Real.hasDerivAt_sin (bκ κ)).comp κ hb_d).const_mul (1 / 2 : ℝ))
        rw [hd_c.deriv]
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul]
        rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        have ht2 : |Real.cos (bκ κ)| * |(1 / 4 : ℝ) * (Real.cos (sκ κ) * d) + 1| ≤ 3 / 2 :=
          (mul_le_mul (Real.abs_cos_le_one _) hdb (abs_nonneg _) zero_le_one).trans (by norm_num)
        linarith

end Papers.arxiv_2605_14297
