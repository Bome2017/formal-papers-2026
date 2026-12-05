module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stone Yao, Vipin Kumar, Roberto Guglielmi,
   "Physics Informed Neural Networks for Nonlinear Delay Differential Equations", arXiv:2607.00380,
   https://arxiv.org/abs/2607.00380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Trial-Solution Formulation, Normalized `tanh` MLP, and Differentiable History Switch

This module formalizes the core architectural components of the segmented Trial-PINN framework
from Yao, Kumar, and Guglielmi (`arXiv:2607.00380`, Section 2):

1. **Trial-solution cutoff and wrapper**: the ramp activation
   `trialActivation T t = max 0 t / T` and trial wrapper
   `trialSolution T h N t = h t + trialActivation T t • N t`, which enforce the prescribed
   history `h` identically on `(-∞, 0]` (and hence on `[-τ, 0]`), satisfy exact product-rule
   differentiability on `(0, ∞)` while exhibiting the sharp corner `0 ≠ 1 / T` at `t = 0` when
   `T ≠ 0`, obey the deviation bound
   `‖trialSolution T h N₁ t - trialSolution T h N₂ t‖ ≤ ‖N₁ t - N₂ t‖` on `[0, T]` for `0 < T`,
   and represent any curve matching `h` on `[-τ, 0]` via `g(t) = (T / t) • (u(t) - h(t))` on
   `(0, T]`.
2. **Time-normalized `tanh` MLP approximator**: affine time normalization
   `timeNormalize a b t = (t - a) / (b - a)` mapping `[a, b]` to `[0, 1]`, the uniform-width MLP
   architecture predicate `IsMLPArchitecture width hiddenLayers outDim Φ` over `NeuralNetwork.ANN`
   with exact parameter counts (including `[1, 10, 10, 10, 10, 1]` with `361` parameters and
   `[1, 10, 10, 10, 10, 2]` with `372` parameters), the normalized `Real.tanh` realization
   `evalNormalizedMLP` with `C^∞` smoothness, zero-parameter vanishing, and non-zero witnesses,
   and the combined `mlpTrialSolution`.
3. **Differentiable history switch and stopped-gradient decoupling**: the piecewise history switch
   `historySwitch h u τ t` for delayed state evaluation `u(t - τ)`, its continuity across the
   delay boundary `t = τ` when `u(0) = h(0)` and `0 ≤ τ`, and the gradient-stopping semantics
   `stoppedDelayValue` proving that whenever `b - a < τ` on `[a, b]` (or `b - a ≤ τ` on `[a, b)`
   or `t - τ ≤ 0`), the delayed evaluation is constant in the current segment weights `w` and
   has zero Fréchet derivative `HasFDerivAt ... 0 w`.

## Main declarations

- **Trial-solution cutoff and wrapper**:
  `SegmentedTrialPINN.trialActivation`, `SegmentedTrialPINN.trialActivation_def`,
  `SegmentedTrialPINN.trialActivation_apply`,
  `SegmentedTrialPINN.trialActivation_eq_zero_of_nonpos`, `SegmentedTrialPINN.trialActivation_zero`,
  `SegmentedTrialPINN.trialActivation_eq_div_of_nonneg`,
  `SegmentedTrialPINN.trialActivation_nonneg`,
  `SegmentedTrialPINN.trialActivation_pos_of_pos`, `SegmentedTrialPINN.trialActivation_le_one`,
  `SegmentedTrialPINN.trialActivation_at_horizon`,
  `SegmentedTrialPINN.strictMonoOn_trialActivation`,
  `SegmentedTrialPINN.continuous_trialActivation`,
  `SegmentedTrialPINN.hasDerivWithinAt_trialActivation_Ici`,
  `SegmentedTrialPINN.hasDerivWithinAt_trialActivation_Ioi`,
  `SegmentedTrialPINN.hasDerivAt_trialActivation_of_pos`,
  `SegmentedTrialPINN.hasDerivWithinAt_trialActivation_Iic_zero`,
  `SegmentedTrialPINN.not_differentiableAt_trialActivation_zero`,
  `SegmentedTrialPINN.trialSolution`, `SegmentedTrialPINN.trialSolution_def`,
  `SegmentedTrialPINN.trialSolution_apply`,
  `SegmentedTrialPINN.trialSolution_eq_history_of_nonpos`,
  `SegmentedTrialPINN.trialSolution_eqOn_history`, `SegmentedTrialPINN.trialSolution_zero`,
  `SegmentedTrialPINN.continuousOn_trialSolution`, `SegmentedTrialPINN.continuous_trialSolution`,
  `SegmentedTrialPINN.hasDerivAt_trialSolution_of_pos`,
  `SegmentedTrialPINN.hasDerivWithinAt_trialSolution_of_pos`,
  `SegmentedTrialPINN.trialSolution_norm_sub_le`,
  `SegmentedTrialPINN.exists_networkTarget_of_trialSolution_eq`,
  `SegmentedTrialPINN.exists_networkTarget_of_trialSolution_eq_Icc_zero`,
  `SegmentedTrialPINN.not_differentiableAt_trialSolution_zero`.
- **Time-normalized `tanh` MLP approximator**:
  `SegmentedTrialPINN.timeNormalize`, `SegmentedTrialPINN.timeNormalize_def`,
  `SegmentedTrialPINN.timeNormalize_apply`, `SegmentedTrialPINN.timeNormalize_left`,
  `SegmentedTrialPINN.timeNormalize_right`, `SegmentedTrialPINN.timeNormalize_mem_Icc`,
  `SegmentedTrialPINN.timeNormalize_zero_left`, `SegmentedTrialPINN.hasDerivAt_timeNormalize`,
  `SegmentedTrialPINN.contDiff_timeNormalize`, `SegmentedTrialPINN.IsMLPArchitecture`,
  `SegmentedTrialPINN.isMLPArchitecture_def`, `SegmentedTrialPINN.isMLPArchitecture_iff`,
  `SegmentedTrialPINN.IsMLPArchitecture.inDim_eq`,
  `SegmentedTrialPINN.IsMLPArchitecture.outDim_eq`,
  `SegmentedTrialPINN.IsMLPArchitecture.length_eq`,
  `SegmentedTrialPINN.IsMLPArchitecture.hiddenLength_eq`,
  `SegmentedTrialPINN.IsMLPArchitecture.hasPosDims`,
  `SegmentedTrialPINN.IsMLPArchitecture.paramCount_eq`,
  `SegmentedTrialPINN.IsMLPArchitecture.paramCount_eq_succ`,
  `SegmentedTrialPINN.IsMLPArchitecture.paramCount_baseline_scalar`,
  `SegmentedTrialPINN.IsMLPArchitecture.paramCount_baseline_two`,
  `SegmentedTrialPINN.mkEntryChain`, `SegmentedTrialPINN.mkEntryMLP`,
  `SegmentedTrialPINN.mkZeroMLP`, `SegmentedTrialPINN.mkBaselineMLP`,
  `SegmentedTrialPINN.isMLPArchitecture_mkZeroMLP`,
  `SegmentedTrialPINN.isMLPArchitecture_mkBaselineMLP`,
  `SegmentedTrialPINN.exists_isMLPArchitecture`, `SegmentedTrialPINN.exists_not_isMLPArchitecture`,
  `SegmentedTrialPINN.evalNormalizedMLP`, `SegmentedTrialPINN.evalNormalizedMLP_def`,
  `SegmentedTrialPINN.evalNormalizedMLP_apply`, `SegmentedTrialPINN.ofLp_evalNormalizedMLP`,
  `SegmentedTrialPINN.contDiff_evalNormalizedMLP`,
  `SegmentedTrialPINN.differentiable_evalNormalizedMLP`,
  `SegmentedTrialPINN.continuous_evalNormalizedMLP`,
  `SegmentedTrialPINN.evalNormalizedMLP_zero`, `SegmentedTrialPINN.evalNormalizedMLP_mkZeroMLP`,
  `SegmentedTrialPINN.evalNormalizedMLP_mkBaselineMLP`,
  `SegmentedTrialPINN.exists_nonzero_evalNormalizedMLP`,
  `SegmentedTrialPINN.mlpTrialSolution`, `SegmentedTrialPINN.mlpTrialSolution_def`,
  `SegmentedTrialPINN.mlpTrialSolution_apply`,
  `SegmentedTrialPINN.mlpTrialSolution_eq_history_of_nonpos`,
  `SegmentedTrialPINN.mlpTrialSolution_eqOn_history`, `SegmentedTrialPINN.mlpTrialSolution_zero`,
  `SegmentedTrialPINN.continuousOn_mlpTrialSolution`,
  `SegmentedTrialPINN.contDiffOn_mlpTrialSolution_Ioi`,
  `SegmentedTrialPINN.hasDerivAt_mlpTrialSolution_of_pos`.
- **Differentiable history switch and stopped-gradient decoupling**:
  `SegmentedTrialPINN.historySwitch`, `SegmentedTrialPINN.historySwitch_def`,
  `SegmentedTrialPINN.historySwitch_apply`, `SegmentedTrialPINN.historySwitch_eq_history`,
  `SegmentedTrialPINN.historySwitch_eq_state`, `SegmentedTrialPINN.historySwitch_trialSolution`,
  `SegmentedTrialPINN.continuousOn_historySwitch`,
  `SegmentedTrialPINN.continuousOn_historySwitch_trialSolution`,
  `SegmentedTrialPINN.hasDerivAt_historySwitch_of_lt`,
  `SegmentedTrialPINN.hasDerivAt_historySwitch_of_gt`,
  `SegmentedTrialPINN.stoppedDelayValue`, `SegmentedTrialPINN.stoppedDelayValue_def`,
  `SegmentedTrialPINN.stoppedDelayValue_eq_history`, `SegmentedTrialPINN.stoppedDelayValue_eq_prev`,
  `SegmentedTrialPINN.stoppedDelayValue_eq_cur`,
  `SegmentedTrialPINN.stoppedDelayValue_eq_const_of_le_or_lt`,
  `SegmentedTrialPINN.hasFDerivAt_stoppedDelayValue_of_le_or_lt`,
  `SegmentedTrialPINN.hasFDerivAt_stoppedDelayValue_Icc_of_sub_lt`,
  `SegmentedTrialPINN.hasFDerivAt_stoppedDelayValue_Ico_of_sub_le`,
  `SegmentedTrialPINN.hasFDerivAt_stoppedDelayValue_firstSegment`,
  `SegmentedTrialPINN.segmentDelay_gradient_decoupling`,
  `SegmentedTrialPINN.exists_segmentDelay_decoupling_euclid`,
  `SegmentedTrialPINN.exists_stoppedDelayValue_nonzero_fderiv_at_rightEndpoint`.

## Source correspondence

From `IFAC-WC2026_v2.tex` (`arXiv:2607.00380`):

- `\label{eq:generalDDE}` & `\label{eq:trial-sol}` (Section 2, "Problem Setup"):
  `trialActivation`, `trialSolution`, and their history-enforcement, regularity, norm-bound,
  and target-representation theorems.
- Section 2 ("Neural Approximator"), and Section 3 baseline/coupled
  architectures: `timeNormalize`, `IsMLPArchitecture`, `mkZeroMLP`, `mkBaselineMLP`,
  `evalNormalizedMLP`, `mlpTrialSolution`, and exact parameter counts (`361`, `372`).
- Section 2 ("Delay Handling via a Differentiable History Switch"),
  and `\label{fig:figure4}`: `historySwitch`, `continuousOn_historySwitch`,
  `stoppedDelayValue`, and `segmentDelay_gradient_decoupling`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SegmentedTrialPINN

open NeuralNetwork

/-! ### 1. Trial-Solution Cutoff and Wrapper -/

section TrialActivation

/-- Normalized ramp activation `φ(t) = max 0 t / T` used in the trial-solution wrapper to
enforce exact history values for `t ≤ 0` and activate the neural correction on `(0, T]`. -/
noncomputable def trialActivation (T t : ℝ) : ℝ :=
  max 0 t / T

/-- Definitional expansion of `trialActivation`. -/
lemma trialActivation_def (T t : ℝ) : trialActivation T t = max 0 t / T := rfl

@[simp, grind =]
lemma trialActivation_apply (T t : ℝ) : trialActivation T t = max 0 t / T := rfl

/-- On the history region `t ≤ 0`, `trialActivation T t` vanishes identically. -/
theorem trialActivation_eq_zero_of_nonpos {T t : ℝ} (ht : t ≤ 0) :
    trialActivation T t = 0 := by
  simp [max_eq_left ht]

/-- At the initial time `t = 0`, `trialActivation T 0 = 0`. -/
theorem trialActivation_zero (T : ℝ) : trialActivation T 0 = 0 :=
  trialActivation_eq_zero_of_nonpos le_rfl

/-- For `0 ≤ t`, `trialActivation T t` equals the linear ramp `t / T`. -/
theorem trialActivation_eq_div_of_nonneg {T t : ℝ} (ht : 0 ≤ t) :
    trialActivation T t = t / T := by
  simp [max_eq_right ht]

/-- For a nonnegative horizon `0 ≤ T`, `trialActivation T t` is everywhere nonnegative. -/
theorem trialActivation_nonneg {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : 0 ≤ trialActivation T t :=
  div_nonneg (le_max_left 0 t) hT

/-- For `0 < T` and `0 < t`, `trialActivation T t` is strictly positive. -/
theorem trialActivation_pos_of_pos {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    0 < trialActivation T t := by
  rw [trialActivation_eq_div_of_nonneg ht.le]
  exact div_pos ht hT

/-- For `0 < T` and `t ≤ T`, `trialActivation T t` is at most `1`. -/
theorem trialActivation_le_one {T t : ℝ} (hT : 0 < T) (ht : t ≤ T) :
    trialActivation T t ≤ 1 := by
  rw [trialActivation_apply, div_le_one hT]
  exact max_le hT.le ht

/-- At the positive terminal horizon `t = T` (`0 < T`), `trialActivation T T = 1`. (Note that
for `T ≤ 0`, `max 0 T / T = 0 ≠ 1`, so positivity `0 < T` from the DDE setup is essential.) -/
theorem trialActivation_at_horizon {T : ℝ} (hT : 0 < T) : trialActivation T T = 1 := by
  rw [trialActivation_eq_div_of_nonneg hT.le, div_self hT.ne']

/-- For `0 < T`, `trialActivation T` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_trialActivation {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (trialActivation T) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [trialActivation_eq_div_of_nonneg hx, trialActivation_eq_div_of_nonneg hy]
  exact div_lt_div_of_pos_right hxy hT

/-- `trialActivation T` is continuous on all of `ℝ`. -/
theorem continuous_trialActivation (T : ℝ) : Continuous (trialActivation T) := by
  change Continuous fun t : ℝ ↦ max 0 t / T
  exact (continuous_const.max continuous_id).div_const T

/-- On `[0, ∞)`, `trialActivation T` has right/within derivative `1 / T` at every `t ≥ 0`
(including at `t = 0`). -/
theorem hasDerivWithinAt_trialActivation_Ici (T : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (trialActivation T) (1 / T) (Set.Ici 0) t := by
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ s / T) (1 / T) (Set.Ici 0) t :=
    ((hasDerivAt_id t).div_const T).hasDerivWithinAt
  refine hlin.congr (fun s hs ↦ trialActivation_eq_div_of_nonneg hs) ?_
  exact trialActivation_eq_div_of_nonneg ht

/-- On `(0, ∞)`, `trialActivation T` has derivative within `(0, ∞)` equal to `1 / T` at every
`t ≥ 0` (including the right-hand limit at `t = 0`). -/
theorem hasDerivWithinAt_trialActivation_Ioi (T : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (trialActivation T) (1 / T) (Set.Ioi 0) t :=
  (hasDerivWithinAt_trialActivation_Ici T ht).mono Set.Ioi_subset_Ici_self

/-- For every strictly positive time `0 < t`, `trialActivation T` is differentiable at `t` with
derivative `1 / T`. -/
theorem hasDerivAt_trialActivation_of_pos (T : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (trialActivation T) (1 / T) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := (hasDerivAt_id t).div_const T
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact trialActivation_eq_div_of_nonneg hs.le

/-- On `(-∞, 0]`, `trialActivation T` has left derivative `0` at `t = 0`. -/
theorem hasDerivWithinAt_trialActivation_Iic_zero (T : ℝ) :
    HasDerivWithinAt (trialActivation T) 0 (Set.Iic 0) 0 := by
  refine (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr ?_ ?_
  · intro s hs
    exact trialActivation_eq_zero_of_nonpos hs
  · exact trialActivation_zero T

/-- Sharpness at the junction `t = 0`: whenever `T ≠ 0`, `trialActivation T` is not
differentiable at `t = 0`, because its left derivative `0` differs from its right derivative
`1 / T`. -/
theorem not_differentiableAt_trialActivation_zero {T : ℝ} (hT : T ≠ 0) :
    ¬ DifferentiableAt ℝ (trialActivation T) 0 := by
  intro hd
  have hright : HasDerivWithinAt (trialActivation T) (deriv (trialActivation T) 0) (Set.Ioi 0) 0 :=
    hd.hasDerivAt.hasDerivWithinAt
  have hleft : HasDerivWithinAt (trialActivation T) (deriv (trialActivation T) 0) (Set.Iic 0) 0 :=
    hd.hasDerivAt.hasDerivWithinAt
  have hr : deriv (trialActivation T) 0 = 1 / T :=
    (hright.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))).symm.trans
      ((hasDerivWithinAt_trialActivation_Ioi T le_rfl).derivWithin
        (uniqueDiffWithinAt_Ioi (0 : ℝ)))
  have hl : deriv (trialActivation T) 0 = 0 :=
    (hleft.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))).symm.trans
      ((hasDerivWithinAt_trialActivation_Iic_zero T).derivWithin
        (uniqueDiffWithinAt_Iic (0 : ℝ)))
  have hzero : (1 : ℝ) / T = 0 := hr.symm.trans hl
  exact one_div_ne_zero hT hzero

end TrialActivation

section TrialSolution

section Algebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Trial-solution wrapper `û(t) = h(t) + φ(t) • N(t)` enforcing the prescribed history `h`
for `t ≤ 0` and activating the neural correction `N` for `t > 0`. -/
noncomputable def trialSolution (T : ℝ) (h N : ℝ → E) (t : ℝ) : E :=
  h t + trialActivation T t • N t

/-- Definitional expansion of `trialSolution`. -/
lemma trialSolution_def (T : ℝ) (h N : ℝ → E) (t : ℝ) :
    trialSolution T h N t = h t + trialActivation T t • N t := rfl

@[grind =]
lemma trialSolution_apply (T : ℝ) (h N : ℝ → E) (t : ℝ) :
    trialSolution T h N t = h t + trialActivation T t • N t := rfl

/-- Exact history enforcement: `trialSolution T h N t = h t` for all `t ≤ 0`. -/
theorem trialSolution_eq_history_of_nonpos (T : ℝ) (h N : ℝ → E) {t : ℝ} (ht : t ≤ 0) :
    trialSolution T h N t = h t := by
  rw [trialSolution_apply, trialActivation_eq_zero_of_nonpos ht, zero_smul, add_zero]

/-- Exact history enforcement on the delay history interval `[-τ, 0]`. -/
theorem trialSolution_eqOn_history (T τ : ℝ) (h N : ℝ → E) :
    Set.EqOn (trialSolution T h N) h (Set.Icc (-τ) 0) :=
  fun _ ht ↦ trialSolution_eq_history_of_nonpos T h N ht.2

/-- At the initial time `t = 0`, `trialSolution T h N 0 = h 0`. -/
@[simp, grind =]
theorem trialSolution_zero (T : ℝ) (h N : ℝ → E) : trialSolution T h N 0 = h 0 :=
  trialSolution_eq_history_of_nonpos T h N le_rfl

/-- Any function `u : ℝ → E` matching `h` on `[-τ, 0]` is represented on `[-τ, T]` (and hence
on `(0, T]`) as `trialSolution T h g` with `g t = (T / t) • (u t - h t)`. -/
theorem exists_networkTarget_of_trialSolution_eq {T τ : ℝ} (hT : 0 < T) {u h : ℝ → E}
    (hu : Set.EqOn u h (Set.Icc (-τ) 0)) :
    ∃ g : ℝ → E,
      (∀ t, g t = (T / t) • (u t - h t)) ∧
      Set.EqOn (trialSolution T h g) u (Set.Icc (-τ) T) := by
  refine ⟨fun t ↦ (T / t) • (u t - h t), fun _ ↦ rfl, fun t ht ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · rw [trialSolution_eq_history_of_nonpos T h _ ht0]
    exact (hu ⟨ht.1, ht0⟩).symm
  · have hpos : 0 < t := lt_of_not_ge ht0
    rw [trialSolution_apply, trialActivation_eq_div_of_nonneg hpos.le, smul_smul]
    have hmul : (t / T) * (T / t) = 1 := by
      field_simp [hT.ne', hpos.ne']
    rw [hmul, one_smul, add_sub_cancel]

/-- Any function `u : ℝ → E` matching `h` at `t = 0` is represented on `[0, T]` as
`trialSolution T h g` with `g t = (T / t) • (u t - h t)`. -/
theorem exists_networkTarget_of_trialSolution_eq_Icc_zero {T : ℝ} (hT : 0 < T) {u h : ℝ → E}
    (hu : u 0 = h 0) :
    ∃ g : ℝ → E,
      (∀ t, g t = (T / t) • (u t - h t)) ∧
      Set.EqOn (trialSolution T h g) u (Set.Icc 0 T) := by
  refine ⟨fun t ↦ (T / t) • (u t - h t), fun _ ↦ rfl, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp [hu]
  · rw [trialSolution_apply, trialActivation_eq_div_of_nonneg hpos.le, smul_smul]
    have hmul : (t / T) * (T / t) = 1 := by
      field_simp [hT.ne', hpos.ne']
    rw [hmul, one_smul, add_sub_cancel]

end Algebraic

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of `trialSolution T h N` on any set `s` where both `h` and `N` are continuous. -/
theorem continuousOn_trialSolution {T : ℝ} {h N : ℝ → E} {s : Set ℝ}
    (hh : ContinuousOn h s) (hN : ContinuousOn N s) :
    ContinuousOn (trialSolution T h N) s := by
  have hfun : trialSolution T h N = fun t ↦ h t + trialActivation T t • N t := rfl
  rw [hfun]
  exact hh.add ((continuous_trialActivation T).continuousOn.smul hN)

/-- Global continuity of `trialSolution T h N` when `h` and `N` are continuous on `ℝ`. -/
theorem continuous_trialSolution {T : ℝ} {h N : ℝ → E}
    (hh : Continuous h) (hN : Continuous N) :
    Continuous (trialSolution T h N) := by
  rw [← continuousOn_univ]
  exact continuousOn_trialSolution hh.continuousOn hN.continuousOn

/-- Exact product-rule derivative of `trialSolution T h N` at any `t > 0`:
`(h + φ • N)'(t) = h'(t) + (1 / T) • N(t) + (t / T) • N'(t)`. -/
theorem hasDerivAt_trialSolution_of_pos (T : ℝ) {h N : ℝ → E} {h' N' : E} {t : ℝ}
    (ht : 0 < t) (hh : HasDerivAt h h' t) (hN : HasDerivAt N N' t) :
    HasDerivAt (trialSolution T h N) (h' + (1 / T) • N t + (t / T) • N') t := by
  have hsmul : HasDerivAt (fun s ↦ trialActivation T s • N s)
      ((1 / T) • N t + (t / T) • N') t := by
    have hraw := (hasDerivAt_trialActivation_of_pos T ht).fun_smul hN
    rw [trialActivation_eq_div_of_nonneg ht.le, add_comm] at hraw
    exact hraw
  have hsum := hh.fun_add hsmul
  rw [← add_assoc] at hsum
  exact hsum

/-- Exact product-rule derivative within `s` of `trialSolution T h N` at any `t > 0`. -/
theorem hasDerivWithinAt_trialSolution_of_pos (T : ℝ) {h N : ℝ → E} {h' N' : E}
    {s : Set ℝ} {t : ℝ} (ht : 0 < t)
    (hh : HasDerivWithinAt h h' s t) (hN : HasDerivWithinAt N N' s t) :
    HasDerivWithinAt (trialSolution T h N) (h' + (1 / T) • N t + (t / T) • N') s t := by
  have hsmul : HasDerivWithinAt (fun r ↦ trialActivation T r • N r)
      ((1 / T) • N t + (t / T) • N') s t := by
    have hraw := (hasDerivAt_trialActivation_of_pos T ht).hasDerivWithinAt.fun_smul hN
    rw [trialActivation_eq_div_of_nonneg ht.le, add_comm] at hraw
    exact hraw
  have hsum := hh.fun_add hsmul
  rw [← add_assoc] at hsum
  exact hsum

/-- Lipschitz-1 control on `[0, T]` (`0 < T`): the difference between two trial solutions sharing
the same history `h` is bounded pointwise by the neural correction difference `‖N₁ t - N₂ t‖`. -/
theorem trialSolution_norm_sub_le {T : ℝ} (hT : 0 < T) (h N₁ N₂ : ℝ → E) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    ‖trialSolution T h N₁ t - trialSolution T h N₂ t‖ ≤ ‖N₁ t - N₂ t‖ := by
  have hdiff : trialSolution T h N₁ t - trialSolution T h N₂ t =
      trialActivation T t • (N₁ t - N₂ t) := by
    simp [trialSolution_apply, smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (trialActivation_nonneg hT.le t)]
  exact mul_le_of_le_one_left (norm_nonneg _) (trialActivation_le_one hT ht.2)

/-- Non-differentiability of `trialSolution T h N` at `t = 0` when `T ≠ 0`, `h` is
differentiable at `0`, `N` is continuous at `0`, and `N 0 ≠ 0`. -/
theorem not_differentiableAt_trialSolution_zero {T : ℝ} (hT : T ≠ 0) {h N : ℝ → E}
    (hh : DifferentiableAt ℝ h 0) (hNcont : ContinuousAt N 0) (hN0 : N 0 ≠ 0) :
    ¬ DifferentiableAt ℝ (trialSolution T h N) 0 := by
  intro hdiff
  have hsub : DifferentiableAt ℝ (fun t ↦ trialActivation T t • N t) 0 := by
    have heq : (fun t ↦ trialActivation T t • N t) = fun t ↦ trialSolution T h N t - h t := by
      ext t
      simp [trialSolution_apply]
    rw [heq]
    exact hdiff.sub hh
  let d : E := deriv (fun t ↦ trialActivation T t • N t) 0
  have hd : HasDerivAt (fun t ↦ trialActivation T t • N t) d 0 := hsub.hasDerivAt
  have hright : HasDerivWithinAt (fun t ↦ trialActivation T t • N t) d (Set.Ioi 0) 0 :=
    hd.hasDerivWithinAt
  have hleft : HasDerivWithinAt (fun t ↦ trialActivation T t • N t) d (Set.Iic 0) 0 :=
    hd.hasDerivWithinAt
  have hright_val : HasDerivWithinAt (fun t ↦ trialActivation T t • N t)
      ((1 / T) • N 0) (Set.Ioi 0) 0 := by
    have h0 : HasDerivWithinAt (trialActivation T) (1 / T) (Set.Ioi 0) 0 :=
      hasDerivWithinAt_trialActivation_Ioi T le_rfl
    have hsm := h0.smul_const (N 0)
    have hzero : HasDerivWithinAt (fun t ↦ trialActivation T t • (N t - N 0)) 0 (Set.Ioi 0) 0 := by
      rw [hasDerivWithinAt_iff_isLittleO]
      have h1 : (fun t : ℝ ↦ (trialActivation T t • (N t - N 0))) =o[nhdsWithin 0 (Set.Ioi 0)]
          (fun t : ℝ ↦ t - 0) := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        have hNlim : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖N t - N 0‖ ≤ c * |T| := by
          have hTpos : 0 < |T| := abs_pos.mpr hT
          simpa only [dist_eq_norm] using
            (hNcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
              (Metric.closedBall_mem_nhds (N 0) (mul_pos hc hTpos))
        filter_upwards [self_mem_nhdsWithin, hNlim] with t ht hNt
        have htpos : 0 < t := ht
        rw [trialActivation_eq_div_of_nonneg htpos.le, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos htpos, sub_zero, Real.norm_of_nonneg htpos.le, div_mul_eq_mul_div,
          div_le_iff₀ (abs_pos.mpr hT)]
        calc t * ‖N t - N 0‖ ≤ t * (c * |T|) := mul_le_mul_of_nonneg_left hNt htpos.le
          _ = c * t * |T| := by ring
      simpa using h1
    have hsum : HasDerivWithinAt (fun t ↦ trialActivation T t • N t)
        ((1 / T) • N 0) (Set.Ioi 0) 0 := by
      have hfun : (fun t ↦ trialActivation T t • N t) =
          fun t ↦ trialActivation T t • N 0 + trialActivation T t • (N t - N 0) := by
        ext t
        rw [← smul_add, add_sub_cancel]
      rw [hfun]
      simpa using hsm.fun_add hzero
    exact hsum
  have hleft_val : HasDerivWithinAt (fun t ↦ trialActivation T t • N t) 0 (Set.Iic 0) 0 := by
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : E)).congr ?_ ?_
    · intro t ht
      rw [trialActivation_eq_zero_of_nonpos ht, zero_smul]
    · simp
  have hr : d = (1 / T) • N 0 :=
    (hright.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))).symm.trans
      (hright_val.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ)))
  have hl : d = 0 :=
    (hleft.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))).symm.trans
      (hleft_val.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ)))
  have hsmul_zero : (1 / T) • N 0 = 0 := hr.symm.trans hl
  rcases smul_eq_zero.mp hsmul_zero with hinv | hNzero
  · exact one_div_ne_zero hT hinv
  · exact hN0 hNzero

end Analytic

end TrialSolution

/-! ### 2. Time-Normalized `tanh` MLP Neural Approximator -/

section TimeNormalize

/-- Affine time normalization `(t - a) / (b - a)` mapping an interval `[a, b]` to `[0, 1]`. -/
noncomputable def timeNormalize (a b t : ℝ) : ℝ :=
  (t - a) / (b - a)

/-- Definitional expansion of `timeNormalize`. -/
lemma timeNormalize_def (a b t : ℝ) : timeNormalize a b t = (t - a) / (b - a) := rfl

@[simp, grind =]
lemma timeNormalize_apply (a b t : ℝ) : timeNormalize a b t = (t - a) / (b - a) := rfl

/-- At the left endpoint `t = a`, `timeNormalize a b a = 0`. -/
theorem timeNormalize_left (a b : ℝ) : timeNormalize a b a = 0 := by
  simp

/-- At the right endpoint `t = b` (when `a ≠ b`), `timeNormalize a b b = 1`. -/
theorem timeNormalize_right {a b : ℝ} (hab : a ≠ b) : timeNormalize a b b = 1 := by
  rw [timeNormalize_apply, div_self (sub_ne_zero.mpr hab.symm)]

/-- For `a < b` and `t ∈ [a, b]`, `timeNormalize a b t` lies in `[0, 1]`. -/
theorem timeNormalize_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    timeNormalize a b t ∈ Set.Icc 0 1 := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hpos.le, ?_⟩
  rw [timeNormalize_apply, div_le_one hpos]
  exact sub_le_sub_right ht.2 a

/-- When `a = 0` and `b = T`, `timeNormalize 0 T t = t / T`. -/
theorem timeNormalize_zero_left (T t : ℝ) : timeNormalize 0 T t = t / T := by
  simp

/-- `timeNormalize a b` has derivative `1 / (b - a)` everywhere on `ℝ`. -/
theorem hasDerivAt_timeNormalize (a b t : ℝ) :
    HasDerivAt (timeNormalize a b) (1 / (b - a)) t := by
  have hfun : timeNormalize a b = fun s ↦ (s - a) / (b - a) := rfl
  rw [hfun]
  exact ((hasDerivAt_id t).sub_const a).div_const (b - a)

/-- `timeNormalize a b` is `ContDiff ℝ k` for every regularity order `k`. -/
theorem contDiff_timeNormalize (a b : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (timeNormalize a b) := by
  have hfun : timeNormalize a b = fun s ↦ (s - a) / (b - a) := rfl
  rw [hfun]
  exact (contDiff_id.sub contDiff_const).div_const (b - a)

end TimeNormalize

section MLPArchitecture

/-- Specification of a scalar-time fully connected MLP architecture with `1` input,
`hiddenLayers` hidden layers of uniform `width`, and `outDim` linear outputs, represented as
`Φ.dims = [1] ++ List.replicate hiddenLayers width ++ [outDim]`. -/
def IsMLPArchitecture (width hiddenLayers outDim : ℕ) (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [1] ++ List.replicate hiddenLayers width ++ [outDim]

/-- Definitional expansion of `IsMLPArchitecture`. -/
lemma isMLPArchitecture_def (width hiddenLayers outDim : ℕ) (Φ : NeuralNetwork.ANN) :
    IsMLPArchitecture width hiddenLayers outDim Φ ↔
      Φ.dims = [1] ++ List.replicate hiddenLayers width ++ [outDim] := Iff.rfl

@[simp, grind =]
lemma isMLPArchitecture_iff (width hiddenLayers outDim : ℕ) (Φ : NeuralNetwork.ANN) :
    IsMLPArchitecture width hiddenLayers outDim Φ ↔
      Φ.dims = [1] ++ List.replicate hiddenLayers width ++ [outDim] := Iff.rfl

namespace IsMLPArchitecture

/-- Every MLP matching `IsMLPArchitecture` has scalar time input (`Φ.inDim = 1`). -/
theorem inDim_eq {width hiddenLayers outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture width hiddenLayers outDim Φ) : Φ.inDim = 1 := by
  rw [← ANN.dimAt_zero Φ, ANN.dimAt_def, h]
  rfl

/-- Every MLP matching `IsMLPArchitecture` has output dimension `outDim`. -/
theorem outDim_eq {width hiddenLayers outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture width hiddenLayers outDim Φ) : Φ.outDim = outDim := by
  have hlen : Φ.length = hiddenLayers + 1 := by
    have hd := congrArg List.length h
    rw [ANN.length_dims, List.length_append, List.length_append, List.length_singleton,
      List.length_singleton, List.length_replicate] at hd
    omega
  rw [← ANN.dimAt_length Φ, ANN.dimAt_def, h, hlen]
  simp [List.getD_eq_getElem?_getD]

/-- Layer depth (`Φ.length = hiddenLayers + 1`) of an MLP matching `IsMLPArchitecture`. -/
theorem length_eq {width hiddenLayers outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture width hiddenLayers outDim Φ) : Φ.length = hiddenLayers + 1 := by
  have hd := congrArg List.length h
  rw [ANN.length_dims, List.length_append, List.length_append, List.length_singleton,
    List.length_singleton, List.length_replicate] at hd
  omega

/-- Hidden-layer count (`Φ.hiddenLength = hiddenLayers`) of an MLP matching
`IsMLPArchitecture`. -/
theorem hiddenLength_eq {width hiddenLayers outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture width hiddenLayers outDim Φ) : Φ.hiddenLength = hiddenLayers := by
  rw [ANN.hiddenLength_def, h.length_eq]
  omega

/-- Whenever `0 < width` and `0 < outDim`, every layer dimension in `Φ` is strictly positive. -/
theorem hasPosDims {width hiddenLayers outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture width hiddenLayers outDim Φ) (hw : 0 < width) (hout : 0 < outDim) :
    Φ.HasPosDims := by
  rw [ANN.hasPosDims_def, h]
  intro d hd
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hd
  rcases hd with (rfl | ⟨_, rfl⟩) | rfl
  · exact Nat.one_pos
  · exact hw
  · exact hout

private lemma dimAt_eq_of_isMLPArchitecture {width hiddenLayers outDim : ℕ}
    {Φ : NeuralNetwork.ANN} (h : IsMLPArchitecture width hiddenLayers outDim Φ) (k : ℕ) :
    Φ.dimAt k =
      if k = 0 then 1
      else if k ≤ hiddenLayers then width
      else if k = hiddenLayers + 1 then outDim
      else 0 := by
  rw [ANN.dimAt_def, h, List.getD_eq_getElem?_getD]
  have hcons : [1] ++ List.replicate hiddenLayers width ++ [outDim] =
      1 :: (List.replicate hiddenLayers width ++ [outDim]) := rfl
  rw [hcons]
  cases k with
  | zero => simp
  | succ k' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getElem?_cons_succ,
      Nat.add_right_cancel_iff]
    by_cases hk : k' < hiddenLayers
    · have hle : k' + 1 ≤ hiddenLayers := hk
      have hlt : k' < (List.replicate hiddenLayers width).length := by
        simpa [List.length_replicate] using hk
      rw [List.getElem?_append_left hlt, List.getElem?_replicate]
      simp [hk, hle]
    · have hge : (List.replicate hiddenLayers width).length ≤ k' := by
        simpa [List.length_replicate] using Nat.le_of_not_lt hk
      rw [List.getElem?_append_right hge, List.length_replicate]
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hk) with hEq | hGt
      · subst hEq
        simp
      · have hne : k' ≠ hiddenLayers := hGt.ne'
        have hkgt : 1 ≤ k' - hiddenLayers := by omega
        have hn : ([outDim] : List ℕ)[k' - hiddenLayers]? = none :=
          List.getElem?_eq_none (by simpa using hkgt)
        have hnotle : ¬ k' + 1 ≤ hiddenLayers := by omega
        simp [hn, hnotle, hne]

/-- Exact total parameter count for an MLP with `hiddenLayers = m + 1` hidden layers of uniform
`width` and `outDim` outputs: `2 * width + m * (width * (width + 1)) + outDim * (width + 1)`. -/
theorem paramCount_eq_succ {width m outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture width (m + 1) outDim Φ) :
    Φ.paramCount = 2 * width + m * (width * (width + 1)) + outDim * (width + 1) := by
  rw [ANN.paramCount_eq_sum_dimAt, h.length_eq, Finset.sum_range_succ, Finset.sum_range_succ']
  have hfirst : Φ.dimAt 1 * (Φ.dimAt 0 + 1) = 2 * width := by
    rw [dimAt_eq_of_isMLPArchitecture h 1, dimAt_eq_of_isMLPArchitecture h 0]
    simp [Nat.mul_comm]
  have hlast : Φ.dimAt (m + 1 + 1) * (Φ.dimAt (m + 1) + 1) = outDim * (width + 1) := by
    rw [dimAt_eq_of_isMLPArchitecture h (m + 2), dimAt_eq_of_isMLPArchitecture h (m + 1)]
    simp
  have hmid : ∑ k ∈ Finset.range m, Φ.dimAt (k + 1 + 1) * (Φ.dimAt (k + 1) + 1) =
      m * (width * (width + 1)) := by
    have hterm : ∀ k ∈ Finset.range m,
        Φ.dimAt (k + 1 + 1) * (Φ.dimAt (k + 1) + 1) = width * (width + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [dimAt_eq_of_isMLPArchitecture h (k + 2), dimAt_eq_of_isMLPArchitecture h (k + 1)]
      have h1 : k + 2 ≤ m + 1 := by omega
      have h2 : k + 1 ≤ m + 1 := by omega
      simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hfirst, hlast, hmid]
  ring

/-- Exact parameter count formula for arbitrary `width`, `hiddenLayers`, and `outDim`. -/
theorem paramCount_eq {width hiddenLayers outDim : ℕ} {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture width hiddenLayers outDim Φ) :
    Φ.paramCount =
      if hiddenLayers = 0 then 2 * outDim
      else 2 * width + (hiddenLayers - 1) * (width * (width + 1)) + outDim * (width + 1) := by
  cases hiddenLayers with
  | zero =>
    rw [ite_eq_left rfl, ANN.paramCount_eq_sum_dimAt, h.length_eq, Finset.sum_range_one]
    rw [dimAt_eq_of_isMLPArchitecture h 1, dimAt_eq_of_isMLPArchitecture h 0]
    simp [Nat.mul_comm]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), paramCount_eq_succ h]
    simp

/-- Parameter count specialization for the paper's baseline scalar architecture
`[1, 10, 10, 10, 10, 1]` (`361` parameters). -/
theorem paramCount_baseline_scalar {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture 10 4 1 Φ) : Φ.paramCount = 361 := by
  rw [paramCount_eq_succ h]

/-- Parameter count specialization for the 2-output architecture `[1, 10, 10, 10, 10, 2]`
(`372` parameters). -/
theorem paramCount_baseline_two {Φ : NeuralNetwork.ANN}
    (h : IsMLPArchitecture 10 4 2 Φ) : Φ.paramCount = 372 := by
  rw [paramCount_eq_succ h]

end IsMLPArchitecture

/-- Build an `ANNChain inDim outDim` with `hiddenLayers` hidden layers of uniform `width`, where
every affine layer has top-left weight entry `(0, 0)` equal to `c` and all other weights and
biases equal to `0`. -/
noncomputable def mkEntryChain (inDim width : ℕ) (c : ℝ) : (hiddenLayers outDim : ℕ) →
    NeuralNetwork.ANNChain inDim outDim
  | 0, _ => NeuralNetwork.ANNChain.single
      ⟨Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then c else 0, 0⟩
  | k + 1, _ => NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then c else 0, 0⟩
      (mkEntryChain width width c k _)

private lemma dims_mkEntryChain (inDim width : ℕ) (c : ℝ) (hiddenLayers outDim : ℕ) :
    (mkEntryChain inDim width c hiddenLayers outDim).dims =
      [inDim] ++ List.replicate hiddenLayers width ++ [outDim] := by
  induction hiddenLayers generalizing inDim with
  | zero =>
    simp [mkEntryChain]
  | succ k ih =>
    simp only [mkEntryChain, ANNChain.dims_cons, ih width, List.replicate_succ, List.cons_append,
      List.nil_append]

/-- Build a `NeuralNetwork.ANN` with `1` input, `hiddenLayers` hidden layers of uniform `width`,
and `outDim` outputs, placing `c` in the `(0, 0)` weight entry of each affine layer and `0`
elsewhere. -/
noncomputable def mkEntryMLP (width hiddenLayers outDim : ℕ) (c : ℝ) : NeuralNetwork.ANN :=
  ⟨1, outDim, mkEntryChain 1 width c hiddenLayers outDim⟩

private lemma isMLPArchitecture_mkEntryMLP (width hiddenLayers outDim : ℕ) (c : ℝ) :
    IsMLPArchitecture width hiddenLayers outDim (mkEntryMLP width hiddenLayers outDim c) := by
  rw [isMLPArchitecture_iff, mkEntryMLP, ANN.dims_mk, dims_mkEntryChain]

/-- Concrete zero-weight MLP with `1` input, `hiddenLayers` hidden layers of uniform `width`,
and `outDim` outputs. -/
noncomputable def mkZeroMLP (width hiddenLayers outDim : ℕ) : NeuralNetwork.ANN :=
  mkEntryMLP width hiddenLayers outDim 0

/-- Concrete baseline MLP (`[1, 10, 10, 10, 10, 1]`, four `10`-neuron hidden layers, scalar
output, `361` parameters) initialized with zero weights and biases. -/
noncomputable def mkBaselineMLP : NeuralNetwork.ANN :=
  mkZeroMLP 10 4 1

/-- Every `mkZeroMLP width hiddenLayers outDim` satisfies `IsMLPArchitecture`. -/
theorem isMLPArchitecture_mkZeroMLP (width hiddenLayers outDim : ℕ) :
    IsMLPArchitecture width hiddenLayers outDim (mkZeroMLP width hiddenLayers outDim) :=
  isMLPArchitecture_mkEntryMLP width hiddenLayers outDim 0

/-- `mkBaselineMLP` satisfies the baseline architecture `IsMLPArchitecture 10 4 1`. -/
theorem isMLPArchitecture_mkBaselineMLP : IsMLPArchitecture 10 4 1 mkBaselineMLP :=
  isMLPArchitecture_mkZeroMLP 10 4 1

/-- Existence witness: for every `width`, `hiddenLayers`, and `outDim`, there exists an `ANN`
realizing `IsMLPArchitecture width hiddenLayers outDim`. -/
theorem exists_isMLPArchitecture (width hiddenLayers outDim : ℕ) :
    ∃ Φ : NeuralNetwork.ANN, IsMLPArchitecture width hiddenLayers outDim Φ :=
  ⟨mkZeroMLP width hiddenLayers outDim, isMLPArchitecture_mkZeroMLP width hiddenLayers outDim⟩

/-- Negative witness: there exists a scalar-input, scalar-output `ANN` with non-uniform hidden
widths `[1, 2, 3, 1]` that fails `IsMLPArchitecture width hiddenLayers outDim` for every
`(width, hiddenLayers, outDim)`. -/
theorem exists_not_isMLPArchitecture :
    ∃ Φ : NeuralNetwork.ANN,
      Φ.inDim = 1 ∧ Φ.outDim = 1 ∧
        ∀ width hiddenLayers outDim, ¬ IsMLPArchitecture width hiddenLayers outDim Φ := by
  let c : ANNChain 1 1 :=
    ANNChain.cons (⟨0, 0⟩ : AffineLayer 1 2)
      (ANNChain.cons (⟨0, 0⟩ : AffineLayer 2 3)
        (ANNChain.single (⟨0, 0⟩ : AffineLayer 3 1)))
  refine ⟨⟨1, 1, c⟩, rfl, rfl, ?_⟩
  intro width hiddenLayers outDim h
  rw [isMLPArchitecture_iff, ANN.dims_mk] at h
  have hdims : c.dims = [1, 2, 3, 1] := rfl
  rw [hdims] at h
  have hlen := congrArg List.length h
  simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at hlen
  have hhid : hiddenLayers = 2 := by omega
  subst hhid
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
    List.cons.injEq] at h
  omega

end MLPArchitecture

section EvalNormalizedMLP

/-- Evaluate a `Real.tanh`-activated MLP `Φ` (`Φ.inDim = 1`, `Φ.outDim = n`) on time `t` after
affine normalization `timeNormalize a b t` of `[a, b]` to `[0, 1]`, returning a vector in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def evalNormalizedMLP (a b : ℝ) (Φ : NeuralNetwork.ANN) {n : ℕ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Φ.realizeAt Real.tanh hin hout fun _ ↦ timeNormalize a b t)

/-- Definitional expansion of `evalNormalizedMLP`. -/
lemma evalNormalizedMLP_def (a b : ℝ) (Φ : NeuralNetwork.ANN) {n : ℕ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) (t : ℝ) :
    evalNormalizedMLP a b Φ hin hout t =
      WithLp.toLp 2 (Φ.realizeAt Real.tanh hin hout fun _ ↦ timeNormalize a b t) := rfl

@[simp, grind =]
lemma evalNormalizedMLP_apply (a b : ℝ) (Φ : NeuralNetwork.ANN) {n : ℕ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) (t : ℝ) (i : Fin n) :
    evalNormalizedMLP a b Φ hin hout t i =
      Φ.realizeAt Real.tanh hin hout (fun _ ↦ timeNormalize a b t) i := rfl

@[simp, grind =]
lemma ofLp_evalNormalizedMLP (a b : ℝ) (Φ : NeuralNetwork.ANN) {n : ℕ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) (t : ℝ) :
    (evalNormalizedMLP a b Φ hin hout t).ofLp =
      Φ.realizeAt Real.tanh hin hout fun _ ↦ timeNormalize a b t := rfl

/-- `evalNormalizedMLP` is `ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞` (in
particular `C^∞`). -/
theorem contDiff_evalNormalizedMLP (a b : ℝ) (Φ : NeuralNetwork.ANN) {n : ℕ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (evalNormalizedMLP a b Φ hin hout) := by
  have hnorm : ContDiff ℝ k (fun t : ℝ ↦ (fun _ : Fin 1 ↦ timeNormalize a b t)) :=
    contDiff_pi.mpr fun _ ↦ contDiff_timeNormalize a b
  have hreal : ContDiff ℝ k (Φ.realizeAt Real.tanh hin hout) :=
    Φ.contDiff_realizeAt contDiff_tanh hin hout
  have hfun : evalNormalizedMLP a b Φ hin hout =
      fun t ↦ WithLp.toLp 2 (Φ.realizeAt Real.tanh hin hout fun _ ↦ timeNormalize a b t) := rfl
  rw [hfun]
  exact (PiLp.contDiff_toLp (p := 2)).comp (hreal.comp hnorm)

/-- `evalNormalizedMLP` is globally differentiable on `ℝ`. -/
theorem differentiable_evalNormalizedMLP (a b : ℝ) (Φ : NeuralNetwork.ANN) {n : ℕ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) :
    Differentiable ℝ (evalNormalizedMLP a b Φ hin hout) :=
  (contDiff_evalNormalizedMLP a b Φ hin hout (k := 1)).differentiable (by simp)

/-- `evalNormalizedMLP` is globally continuous on `ℝ`. -/
theorem continuous_evalNormalizedMLP (a b : ℝ) (Φ : NeuralNetwork.ANN) {n : ℕ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) :
    Continuous (evalNormalizedMLP a b Φ hin hout) :=
  (contDiff_evalNormalizedMLP a b Φ hin hout (k := 0)).continuous

private lemma annChain_realize_tanh_eq_zero {m n : ℕ} (c : ANNChain m n)
    (hc : ∀ j < c.length,
      (∀ p q, (c.layerAt j).weight p q = 0) ∧ (∀ p, (c.layerAt j).bias p = 0))
    (x : Fin m → ℝ) : c.realize Real.tanh x = 0 := by
  induction c with
  | single L =>
    have h0 := hc 0 (by simp)
    rw [ANNChain.layerAt_single_zero] at h0
    ext i
    simp only [ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      Pi.zero_apply]
    rw [h0.2 i, add_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h0.1 i j, zero_mul]
  | cons head tail ih =>
    have htail : ∀ j < tail.length,
        (∀ p q, (tail.layerAt j).weight p q = 0) ∧ (∀ p, (tail.layerAt j).bias p = 0) := by
      intro j hj
      have h' := hc (j + 1) (by simp; omega)
      rw [ANNChain.layerAt_cons_succ] at h'
      exact h'
    rw [ANNChain.realize_cons]
    exact ih htail _

/-- When every affine layer in `Φ` has zero weights and zero biases, `evalNormalizedMLP`
vanishes identically for all `t`. -/
theorem evalNormalizedMLP_zero (a b : ℝ) (Φ : NeuralNetwork.ANN) {n : ℕ}
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n)
    (hΦ : ∀ j < Φ.length, (Φ.layerAt j).weight = 0 ∧ (Φ.layerAt j).bias = 0)
    (t : ℝ) :
    evalNormalizedMLP a b Φ hin hout t = 0 := by
  rcases Φ with ⟨inD, outD, c⟩
  ext i
  rw [evalNormalizedMLP_apply, ANN.realizeAt_apply, ANN.realize_mk]
  have hc : ∀ j < c.length,
      (∀ p q, (c.layerAt j).weight p q = 0) ∧ (∀ p, (c.layerAt j).bias p = 0) := by
    intro j hj
    have hj' := hΦ j (by simpa using hj)
    rw [ANN.layerAt_mk] at hj'
    exact ⟨fun p q ↦ by rw [hj'.1]; rfl, fun p ↦ by rw [hj'.2]; rfl⟩
  rw [annChain_realize_tanh_eq_zero c hc]
  rfl

/-- Zero-parameter MLP `mkZeroMLP` evaluates identically to `0`. -/
theorem evalNormalizedMLP_mkZeroMLP (a b : ℝ) (width hiddenLayers outDim : ℕ)
    (hin : (mkZeroMLP width hiddenLayers outDim).inDim = 1)
    (hout : (mkZeroMLP width hiddenLayers outDim).outDim = outDim) (t : ℝ) :
    evalNormalizedMLP a b (mkZeroMLP width hiddenLayers outDim) hin hout t = 0 := by
  have hchain : ∀ (inD width hiddenLayers outDim j : ℕ),
      j < (mkEntryChain inD width 0 hiddenLayers outDim).length →
      (∀ p q, ((mkEntryChain inD width 0 hiddenLayers outDim).layerAt j).weight p q = 0) ∧
      (∀ p, ((mkEntryChain inD width 0 hiddenLayers outDim).layerAt j).bias p = 0) := by
    intro inD w hl od j hj
    induction hl generalizing inD j with
    | zero =>
      cases j with
      | zero => exact ⟨fun p q ↦ by simp [mkEntryChain]; rfl, fun p ↦ rfl⟩
      | succ j' => simp [mkEntryChain] at hj
    | succ k ih =>
      cases j with
      | zero => exact ⟨fun p q ↦ by simp [mkEntryChain]; rfl, fun p ↦ rfl⟩
      | succ j' => exact ih w j' (by simpa [mkEntryChain] using hj)
  ext i
  rw [evalNormalizedMLP_apply, ANN.realizeAt_apply]
  simp only [mkZeroMLP, mkEntryMLP, ANN.realize_mk]
  rw [annChain_realize_tanh_eq_zero _ (hchain 1 width hiddenLayers outDim)]
  rfl

/-- Baseline zero-parameter MLP `mkBaselineMLP` evaluates identically to `0`. -/
theorem evalNormalizedMLP_mkBaselineMLP (a b : ℝ)
    (hin : mkBaselineMLP.inDim = 1) (hout : mkBaselineMLP.outDim = 1) (t : ℝ) :
    evalNormalizedMLP a b mkBaselineMLP hin hout t = 0 :=
  evalNormalizedMLP_mkZeroMLP a b 10 4 1 hin hout t

private lemma realize_mkEntryChain_one {inD width : ℕ} (hin : 0 < inD) (hw : 0 < width)
    (c : ℝ) : ∀ (hl outD : ℕ) (hout : 0 < outD) (x : Fin inD → ℝ),
    (mkEntryChain inD width c hl outD).realize Real.tanh x ⟨0, hout⟩ =
      (fun r ↦ c * Real.tanh r)^[hl] (c * x ⟨0, hin⟩)
  | 0, outD, hout, x => by
    simp only [Function.iterate_zero, id_eq, mkEntryChain, ANNChain.realize_single,
      AffineLayer.eval_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨0, hin⟩]
    · simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]
    · simp
  | k + 1, outD, hout, x => by
    rw [mkEntryChain, ANNChain.realize_cons, realize_mkEntryChain_one hw hw c k outD hout,
      Function.iterate_succ_apply]
    congr 2
    simp only [multidimAct_apply, AffineLayer.eval_apply, Pi.zero_apply, add_zero,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨0, hin⟩]
    · simp
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]
    · simp

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- Concrete non-zero-weight witness: there exists a `tanh` MLP `Φ` of the baseline
architecture `[1, 10, 10, 10, 10, 1]` (`361` parameters) such that for any `T > 0`,
`evalNormalizedMLP 0 T Φ hin hout T` is nonzero (with output coordinate `Real.tanh^[4] 1 > 0`). -/
theorem exists_nonzero_evalNormalizedMLP :
    ∃ Φ : NeuralNetwork.ANN,
      IsMLPArchitecture 10 4 1 Φ ∧
      Φ.paramCount = 361 ∧
      ∃ hin : Φ.inDim = 1, ∃ hout : Φ.outDim = 1,
      ∀ {T : ℝ}, 0 < T →
        evalNormalizedMLP (n := 1) 0 T Φ hin hout T ≠ 0 ∧
        0 < evalNormalizedMLP (n := 1) 0 T Φ hin hout T 0 := by
  let Φ : NeuralNetwork.ANN := mkEntryMLP 10 4 1 1
  have harch : IsMLPArchitecture 10 4 1 Φ := isMLPArchitecture_mkEntryMLP 10 4 1 1
  have hin : Φ.inDim = 1 := rfl
  have hout : Φ.outDim = 1 := rfl
  refine ⟨Φ, harch, harch.paramCount_baseline_scalar, hin, hout, ?_⟩
  intro T hT
  have hval : evalNormalizedMLP (n := 1) 0 T Φ hin hout T 0 = Real.tanh^[4] 1 := by
    rw [evalNormalizedMLP_apply, ANN.realizeAt_apply]
    have heq : (Φ.realize Real.tanh (castVec hin fun _ ↦ timeNormalize 0 T T)
        ((0 : Fin 1).cast hout.symm)) =
        (mkEntryChain 1 10 1 4 1).realize Real.tanh (fun _ ↦ timeNormalize 0 T T) 0 := rfl
    rw [heq]
    have h0 : (0 : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
    rw [h0, realize_mkEntryChain_one (width := 10) Nat.one_pos (by decide) 1 4 1 Nat.one_pos]
    simp [hT.ne']
  have hpos : 0 < evalNormalizedMLP (n := 1) 0 T Φ hin hout T 0 := by
    rw [hval]
    exact tanh_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos one_pos)))
  refine ⟨fun h0 ↦ ?_, hpos⟩
  have hz : evalNormalizedMLP (n := 1) 0 T Φ hin hout T 0 = 0 := by rw [h0]; rfl
  linarith

end EvalNormalizedMLP

section MLPTrialSolution

/-- Normalized `tanh`-MLP trial solution
`û(t) = h(t) + trialActivation T t • evalNormalizedMLP 0 T Φ hin hout t`. -/
noncomputable def mlpTrialSolution (T : ℝ) {n : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin n)) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  trialSolution T h (evalNormalizedMLP 0 T Φ hin hout) t

/-- Definitional expansion of `mlpTrialSolution`. -/
lemma mlpTrialSolution_def (T : ℝ) {n : ℕ} (h : ℝ → EuclideanSpace ℝ (Fin n))
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = n) (t : ℝ) :
    mlpTrialSolution T h Φ hin hout t =
      trialSolution T h (evalNormalizedMLP 0 T Φ hin hout) t := rfl

@[grind =]
lemma mlpTrialSolution_apply (T : ℝ) {n : ℕ} (h : ℝ → EuclideanSpace ℝ (Fin n))
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = n) (t : ℝ) :
    mlpTrialSolution T h Φ hin hout t =
      h t + trialActivation T t • evalNormalizedMLP 0 T Φ hin hout t := rfl

/-- Exact history enforcement on `(-∞, 0]` for `mlpTrialSolution`. -/
theorem mlpTrialSolution_eq_history_of_nonpos (T : ℝ) {n : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin n)) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) {t : ℝ} (ht : t ≤ 0) :
    mlpTrialSolution T h Φ hin hout t = h t :=
  trialSolution_eq_history_of_nonpos T h _ ht

/-- Exact history enforcement on `[-τ, 0]` for `mlpTrialSolution`. -/
theorem mlpTrialSolution_eqOn_history (T τ : ℝ) {n : ℕ}
    (h : ℝ → EuclideanSpace ℝ (Fin n)) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) :
    Set.EqOn (mlpTrialSolution T h Φ hin hout) h (Set.Icc (-τ) 0) :=
  trialSolution_eqOn_history T τ h _

/-- At `t = 0`, `mlpTrialSolution T h Φ hin hout 0 = h 0`. -/
@[simp, grind =]
theorem mlpTrialSolution_zero (T : ℝ) {n : ℕ} (h : ℝ → EuclideanSpace ℝ (Fin n))
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = n) :
    mlpTrialSolution T h Φ hin hout 0 = h 0 :=
  trialSolution_zero T h _

/-- Continuity of `mlpTrialSolution` on `[-τ, T]` whenever the history function `h` is
continuous on `[-τ, T]`. -/
theorem continuousOn_mlpTrialSolution (T τ : ℝ) {n : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin n)} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n)
    (hh : ContinuousOn h (Set.Icc (-τ) T)) :
    ContinuousOn (mlpTrialSolution T h Φ hin hout) (Set.Icc (-τ) T) :=
  continuousOn_trialSolution hh (continuous_evalNormalizedMLP 0 T Φ hin hout).continuousOn

/-- Smoothness (`ContDiffOn ℝ k`, including `k = ⊤` i.e. `C^∞`) of `mlpTrialSolution` on
`(0, ∞)` whenever `h` is `ContDiffOn ℝ k` on `(0, ∞)`. -/
theorem contDiffOn_mlpTrialSolution_Ioi (T : ℝ) {n : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin n)} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = n) {k : WithTop ℕ∞}
    (hh : ContDiffOn ℝ k h (Set.Ioi 0)) :
    ContDiffOn ℝ k (mlpTrialSolution T h Φ hin hout) (Set.Ioi 0) := by
  have hmlp : ContDiff ℝ k (fun t : ℝ ↦ (t / T) • evalNormalizedMLP 0 T Φ hin hout t) :=
    (contDiff_id.div_const T).smul (contDiff_evalNormalizedMLP 0 T Φ hin hout)
  have hsum : ContDiffOn ℝ k
      (fun t ↦ h t + (t / T) • evalNormalizedMLP 0 T Φ hin hout t) (Set.Ioi 0) :=
    hh.add hmlp.contDiffOn
  refine hsum.congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  rw [mlpTrialSolution_apply, trialActivation_eq_div_of_nonneg ht0]

/-- Exact derivative of `mlpTrialSolution` at any `t > 0` when `HasDerivAt h h' t`. -/
theorem hasDerivAt_mlpTrialSolution_of_pos (T : ℝ) {n : ℕ}
    {h : ℝ → EuclideanSpace ℝ (Fin n)} {h' : EuclideanSpace ℝ (Fin n)}
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = n)
    {t : ℝ} (ht : 0 < t) (hh : HasDerivAt h h' t) :
    HasDerivAt (mlpTrialSolution T h Φ hin hout)
      (h' + (1 / T) • evalNormalizedMLP 0 T Φ hin hout t +
        (t / T) • deriv (evalNormalizedMLP 0 T Φ hin hout) t) t :=
  hasDerivAt_trialSolution_of_pos T ht hh
    (differentiable_evalNormalizedMLP 0 T Φ hin hout t).hasDerivAt

end MLPTrialSolution

/-! ### 3. Differentiable History Switch and Gradient-Stopping Decoupling -/

section HistorySwitch

section BasicSwitch

variable {E : Type*}

/-- Differentiable history switch for delayed state evaluation `u(t - τ)`: returns `h (t - τ)`
when `t - τ ≤ 0` and `u (t - τ)` when `0 < t - τ`. -/
noncomputable def historySwitch (h u : ℝ → E) (τ t : ℝ) : E :=
  if t - τ ≤ 0 then h (t - τ) else u (t - τ)

/-- Definitional expansion of `historySwitch`. -/
lemma historySwitch_def (h u : ℝ → E) (τ t : ℝ) :
    historySwitch h u τ t = if t - τ ≤ 0 then h (t - τ) else u (t - τ) := rfl

@[grind =]
lemma historySwitch_apply (h u : ℝ → E) (τ t : ℝ) :
    historySwitch h u τ t = if t - τ ≤ 0 then h (t - τ) else u (t - τ) := rfl

/-- When `t ≤ τ` (so `t - τ ≤ 0`), `historySwitch h u τ t = h (t - τ)`. -/
theorem historySwitch_eq_history (h u : ℝ → E) {τ t : ℝ} (ht : t ≤ τ) :
    historySwitch h u τ t = h (t - τ) := by
  rw [historySwitch_apply, ite_eq_left (sub_nonpos.mpr ht)]

/-- When `τ < t` (so `0 < t - τ`), `historySwitch h u τ t = u (t - τ)`. -/
theorem historySwitch_eq_state (h u : ℝ → E) {τ t : ℝ} (ht : τ < t) :
    historySwitch h u τ t = u (t - τ) := by
  rw [historySwitch_apply, ite_eq_right (not_le.mpr (sub_pos.mpr ht))]

end BasicSwitch

/-- Compatibility with the trial solution: `historySwitch h (trialSolution T h N) τ t` equals
`trialSolution T h N (t - τ)` for all `T, τ, t`. -/
@[simp, grind =]
theorem historySwitch_trialSolution {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ) (h N : ℝ → E) (τ t : ℝ) :
    historySwitch h (trialSolution T h N) τ t = trialSolution T h N (t - τ) := by
  by_cases ht : t - τ ≤ 0
  · rw [historySwitch_eq_history h _ (sub_nonpos.mp ht),
      trialSolution_eq_history_of_nonpos T h N ht]
  · rw [historySwitch_eq_state h _ (sub_pos.mp (lt_of_not_ge ht))]

section SwitchContinuity

variable {E : Type*} [TopologicalSpace E]

/-- Continuity of `historySwitch h u τ` across `[0, T]` when `0 ≤ τ`, `h` is continuous on
`[-τ, 0]`, `u` is continuous on `[0, T]`, and `u 0 = h 0`. -/
theorem continuousOn_historySwitch {h u : ℝ → E} {τ T : ℝ} (hτ : 0 ≤ τ)
    (hh : ContinuousOn h (Set.Icc (-τ) 0)) (hu : ContinuousOn u (Set.Icc 0 T))
    (hu0 : u 0 = h 0) :
    ContinuousOn (historySwitch h u τ) (Set.Icc 0 T) := by
  by_cases hτT : T ≤ τ
  · have hhshift : ContinuousOn (fun t : ℝ ↦ h (t - τ)) (Set.Icc 0 T) := by
      refine hh.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_
      exact ⟨by linarith [ht.1], by linarith [ht.2, hτT]⟩
    refine hhshift.congr fun t ht ↦ ?_
    exact historySwitch_eq_history h u (ht.2.trans hτT)
  · have hτlt : τ < T := lt_of_not_ge hτT
    have hunion : Set.Icc 0 T = Set.Icc 0 τ ∪ Set.Icc τ T :=
      (Set.Icc_union_Icc_eq_Icc hτ hτlt.le).symm
    rw [hunion]
    have hleft : ContinuousOn (historySwitch h u τ) (Set.Icc 0 τ) := by
      have hhshift : ContinuousOn (fun t : ℝ ↦ h (t - τ)) (Set.Icc 0 τ) := by
        refine hh.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hhshift.congr fun t ht ↦ historySwitch_eq_history h u ht.2
    have hright : ContinuousOn (historySwitch h u τ) (Set.Icc τ T) := by
      have hushift : ContinuousOn (fun t : ℝ ↦ u (t - τ)) (Set.Icc τ T) := by
        refine hu.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_
        exact ⟨by linarith [ht.1], by linarith [ht.2, hτ]⟩
      refine hushift.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rw [historySwitch_eq_history h u le_rfl]
        simp [sub_self, hu0]
      · exact historySwitch_eq_state h u hlt
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

end SwitchContinuity

section SwitchRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity of `historySwitch h (trialSolution T h N) τ` on `[0, T]` when `0 ≤ τ`, `h` is
continuous on `[-τ, T]`, and `N` is continuous on `[0, T]`. -/
theorem continuousOn_historySwitch_trialSolution {T τ : ℝ} (hτ : 0 ≤ τ)
    {h N : ℝ → E} (hh : ContinuousOn h (Set.Icc (-τ) T))
    (hN : ContinuousOn N (Set.Icc 0 T)) :
    ContinuousOn (historySwitch h (trialSolution T h N) τ) (Set.Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · refine continuousOn_historySwitch hτ
      (hh.mono (Set.Icc_subset_Icc_right hT))
      (continuousOn_trialSolution (hh.mono (Set.Icc_subset_Icc_left (neg_nonpos.mpr hτ))) hN)
      (trialSolution_zero T h N)
  · have hempty : Set.Icc (0 : ℝ) T = ∅ := Set.Icc_eq_empty (by linarith)
    simp [hempty]

/-- Away from the switch boundary, for `t < τ`, `historySwitch h u τ` has derivative `h'`
whenever `HasDerivAt h h' (t - τ)`. -/
theorem hasDerivAt_historySwitch_of_lt {h u : ℝ → E} {h' : E} {τ t : ℝ}
    (ht : t < τ) (hh : HasDerivAt h h' (t - τ)) :
    HasDerivAt (historySwitch h u τ) h' t := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ h (s - τ)) h' t := hh.comp_sub_const t τ
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds ht] with s hs
  exact historySwitch_eq_history h u hs.le

/-- Away from the switch boundary, for `τ < t`, `historySwitch h u τ` has derivative `u'`
whenever `HasDerivAt u u' (t - τ)`. -/
theorem hasDerivAt_historySwitch_of_gt {h u : ℝ → E} {u' : E} {τ t : ℝ}
    (ht : τ < t) (hu : HasDerivAt u u' (t - τ)) :
    HasDerivAt (historySwitch h u τ) u' t := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ u (s - τ)) u' t := hu.comp_sub_const t τ
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact historySwitch_eq_state h u hs

end SwitchRegularity

end HistorySwitch

section StoppedDelay

/-- Stopped-gradient delayed state evaluation on a segment `[a, b]` with left endpoint
`a = t_{k-1}`, delay `τ`, history function `h`, frozen previous-segment predictor `prevSubmodel`,
and current segment submodel `curSubmodel w`:
- for `t - τ ≤ 0`, evaluates the prescribed history `h (t - τ)`;
- for `0 < t - τ < a`, evaluates the stopped-gradient previous predictor `prevSubmodel (t - τ)`;
- for `a ≤ t - τ`, evaluates the current segment submodel `curSubmodel w (t - τ)`. -/
noncomputable def stoppedDelayValue {E W : Type*} (prevSubmodel : ℝ → E) (h : ℝ → E) (a τ t : ℝ)
    (curSubmodel : W → ℝ → E) (w : W) : E :=
  if t - τ ≤ 0 then h (t - τ)
  else if t - τ < a then prevSubmodel (t - τ)
  else curSubmodel w (t - τ)

/-- Definitional expansion of `stoppedDelayValue`. -/
lemma stoppedDelayValue_def {E W : Type*} (prevSubmodel : ℝ → E) (h : ℝ → E) (a τ t : ℝ)
    (curSubmodel : W → ℝ → E) (w : W) :
    stoppedDelayValue prevSubmodel h a τ t curSubmodel w =
      if t - τ ≤ 0 then h (t - τ)
      else if t - τ < a then prevSubmodel (t - τ)
      else curSubmodel w (t - τ) := rfl

/-- In the history region `t - τ ≤ 0`, `stoppedDelayValue` returns `h (t - τ)`. -/
theorem stoppedDelayValue_eq_history {E W : Type*} (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a τ t : ℝ} (curSubmodel : W → ℝ → E) (w : W) (ht : t - τ ≤ 0) :
    stoppedDelayValue prevSubmodel h a τ t curSubmodel w = h (t - τ) := by
  rw [stoppedDelayValue_def, ite_eq_left ht]

/-- When `0 < t - τ` and `t - τ < a`, `stoppedDelayValue` returns the frozen previous predictor
`prevSubmodel (t - τ)`. -/
theorem stoppedDelayValue_eq_prev {E W : Type*} (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a τ t : ℝ} (curSubmodel : W → ℝ → E) (w : W) (htpos : 0 < t - τ) (hta : t - τ < a) :
    stoppedDelayValue prevSubmodel h a τ t curSubmodel w = prevSubmodel (t - τ) := by
  rw [stoppedDelayValue_def, ite_eq_right (not_le.mpr htpos), ite_eq_left hta]

/-- When `0 < t - τ` and `a ≤ t - τ`, `stoppedDelayValue` returns the current submodel
`curSubmodel w (t - τ)`. -/
theorem stoppedDelayValue_eq_cur {E W : Type*} (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a τ t : ℝ} (curSubmodel : W → ℝ → E) (w : W) (htpos : 0 < t - τ) (hta : a ≤ t - τ) :
    stoppedDelayValue prevSubmodel h a τ t curSubmodel w = curSubmodel w (t - τ) := by
  rw [stoppedDelayValue_def, ite_eq_right (not_le.mpr htpos), ite_eq_right (not_lt.mpr hta)]

/-- Whenever `t - τ ≤ 0` or `t - τ < a`, `stoppedDelayValue` is constant with respect to the
current segment parameter `w`. -/
theorem stoppedDelayValue_eq_const_of_le_or_lt {E W : Type*} (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a τ t : ℝ} (curSubmodel : W → ℝ → E) (ht : t - τ ≤ 0 ∨ t - τ < a) (w₁ w₂ : W) :
    stoppedDelayValue prevSubmodel h a τ t curSubmodel w₁ =
      stoppedDelayValue prevSubmodel h a τ t curSubmodel w₂ := by
  rcases ht with hle | hlt
  · rw [stoppedDelayValue_eq_history _ _ _ _ hle, stoppedDelayValue_eq_history _ _ _ _ hle]
  · by_cases h0 : t - τ ≤ 0
    · rw [stoppedDelayValue_eq_history _ _ _ _ h0, stoppedDelayValue_eq_history _ _ _ _ h0]
    · have hpos : 0 < t - τ := lt_of_not_ge h0
      rw [stoppedDelayValue_eq_prev _ _ _ _ hpos hlt,
        stoppedDelayValue_eq_prev _ _ _ _ hpos hlt]

section GradientDecoupling

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Whenever `t - τ ≤ 0` or `t - τ < a`, the weight-dependence `w ↦ stoppedDelayValue ... w`
is constant and therefore has Fréchet derivative `0` at every parameter `w : W`. -/
theorem hasFDerivAt_stoppedDelayValue_of_le_or_lt (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a τ t : ℝ} (curSubmodel : W → ℝ → E) (ht : t - τ ≤ 0 ∨ t - τ < a) (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w')
      (0 : W →L[ℝ] E) w := by
  have hconst : (fun w' ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w') =
      fun _ ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w := by
    ext w'
    exact stoppedDelayValue_eq_const_of_le_or_lt prevSubmodel h curSubmodel ht w' w
  rw [hconst]
  exact hasFDerivAt_const _ w

/-- Segment-delay decoupling on closed segments `[a, b]` of length `b - a < τ`: for every
`t ∈ [a, b]` and every weight `w : W`, `t - τ < a`, so `stoppedDelayValue` has zero Fréchet
derivative with respect to `w`. -/
theorem hasFDerivAt_stoppedDelayValue_Icc_of_sub_lt (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a b τ t : ℝ} (curSubmodel : W → ℝ → E) (hlen : b - a < τ) (ht : t ∈ Set.Icc a b) (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w')
      (0 : W →L[ℝ] E) w :=
  hasFDerivAt_stoppedDelayValue_of_le_or_lt prevSubmodel h curSubmodel
    (Or.inr (by linarith [ht.2])) w

/-- Segment-delay decoupling on half-open segments `[a, b)` of length `b - a ≤ τ`: for every
`t ∈ [a, b)` and every weight `w : W`, `t - τ < a`, so `stoppedDelayValue` has zero Fréchet
derivative with respect to `w`. -/
theorem hasFDerivAt_stoppedDelayValue_Ico_of_sub_le (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a b τ t : ℝ} (curSubmodel : W → ℝ → E) (hlen : b - a ≤ τ) (ht : t ∈ Set.Ico a b) (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w')
      (0 : W →L[ℝ] E) w :=
  hasFDerivAt_stoppedDelayValue_of_le_or_lt prevSubmodel h curSubmodel
    (Or.inr (by linarith [ht.2])) w

/-- Initial-segment decoupling: when `b ≤ τ`, every `t ∈ [a, b]` satisfies
`t - τ ≤ 0` and hence uses the prescribed history `h`, giving zero Fréchet derivative in `w`. -/
theorem hasFDerivAt_stoppedDelayValue_firstSegment (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a b τ t : ℝ} (curSubmodel : W → ℝ → E) (hb : b ≤ τ) (ht : t ∈ Set.Icc a b) (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w')
      (0 : W →L[ℝ] E) w :=
  hasFDerivAt_stoppedDelayValue_of_le_or_lt prevSubmodel h curSubmodel
    (Or.inl (by linarith [ht.2])) w

/-- **Segment-Delay Gradient Decoupling Theorem**: on segment `I_k = [a, b]`, if either
`b - a < τ` with `t ∈ [a, b]`, or `b - a ≤ τ` with `t ∈ [a, b)`, or `t - τ ≤ 0`, then
`stoppedDelayValue` is constant in the current segment weights `w`, so its Fréchet derivative
with respect to `w` is identically `0` (and `fderiv ℝ ... w = 0`) for every `w : W`. -/
theorem segmentDelay_gradient_decoupling (prevSubmodel : ℝ → E) (h : ℝ → E)
    {a b τ t : ℝ} (curSubmodel : W → ℝ → E)
    (hcase : (b - a < τ ∧ t ∈ Set.Icc a b) ∨
      (b - a ≤ τ ∧ t ∈ Set.Ico a b) ∨
      t - τ ≤ 0) (w : W) :
    HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w')
      (0 : W →L[ℝ] E) w ∧
    fderiv ℝ (fun w' ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w') w = 0 := by
  have hfd : HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h a τ t curSubmodel w')
      (0 : W →L[ℝ] E) w := by
    rcases hcase with ⟨hlen, ht⟩ | ⟨hlen, ht⟩ | hhist
    · exact hasFDerivAt_stoppedDelayValue_Icc_of_sub_lt prevSubmodel h curSubmodel hlen ht w
    · exact hasFDerivAt_stoppedDelayValue_Ico_of_sub_le prevSubmodel h curSubmodel hlen ht w
    · exact hasFDerivAt_stoppedDelayValue_of_le_or_lt prevSubmodel h curSubmodel
        (Or.inl hhist) w
  exact ⟨hfd, hfd.fderiv⟩

/-- Non-vacuity witness on Euclidean parameter and state spaces (`W = EuclideanSpace ℝ (Fin 1)`,
`E = EuclideanSpace ℝ (Fin 1)`): for the logistic-DDE segment `[a, b] = [1, 2]` with delay
`τ = 2` (`b - a = 1 < 2`), a parameterized `evalNormalizedMLP` submodel has zero Fréchet
derivative in the stopped delay branch across the entire closed segment `[1, 2]`. -/
theorem exists_segmentDelay_decoupling_euclid :
    ∃ (prevSubmodel h : ℝ → EuclideanSpace ℝ (Fin 1))
      (curSubmodel : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1)),
      ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ w : EuclideanSpace ℝ (Fin 1),
        HasFDerivAt
          (fun w' ↦ stoppedDelayValue prevSubmodel h 1 2 t curSubmodel w')
          (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) w := by
  let Φof : EuclideanSpace ℝ (Fin 1) → NeuralNetwork.ANN :=
    fun w ↦ mkEntryMLP 1 0 1 (w 0)
  let curSubmodel : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun w t ↦ evalNormalizedMLP (n := 1) 0 10 (Φof w) rfl rfl t
  refine ⟨fun _ ↦ 0, fun _ ↦ WithLp.toLp 2 (fun _ ↦ (5 : ℝ)), curSubmodel, fun t ht w ↦ ?_⟩
  exact hasFDerivAt_stoppedDelayValue_Icc_of_sub_lt _ _ curSubmodel (by norm_num) ht w

/-- Sharpness witness for the half-open condition `[a, b)` when `b - a = τ`: on `[1, 3]` with
`τ = 2` (`b - a = 2 = τ`) and `a = 1 > 0`, at the right endpoint `t = 3` (`t - τ = 1 = a`),
a linear weight-dependent submodel falls in the active branch and has nonzero Fréchet
derivative with respect to `w`. -/
theorem exists_stoppedDelayValue_nonzero_fderiv_at_rightEndpoint :
    ∃ (prevSubmodel h : ℝ → ℝ) (curSubmodel : ℝ → ℝ → ℝ) (f' : ℝ →L[ℝ] ℝ),
      f' ≠ 0 ∧
      HasFDerivAt (fun w' ↦ stoppedDelayValue prevSubmodel h 1 2 3 curSubmodel w') f' 0 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun w _ ↦ w, ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · intro hf
    have h1 := ContinuousLinearMap.ext_iff.mp hf 1
    simp at h1
  · refine (hasFDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦ ?_)
    exact stoppedDelayValue_eq_cur _ _ _ w' (by norm_num) (by norm_num)

end GradientDecoupling

end StoppedDelay

end SegmentedTrialPINN

