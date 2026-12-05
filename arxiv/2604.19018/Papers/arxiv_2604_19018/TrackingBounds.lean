module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Skifstad, Xinyue Annie Yang, Glen
   Chou, "Local Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal
   Control", arXiv:2604.19018 (v1), https://arxiv.org/abs/2604.19018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.HessianTaylor
public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2604_19018.LinearFeatureSetpoint

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Trajectory and Feature-Strength Tracking Error Bounds

Formalization of Section 4.3 (`Theoretical Analysis of A-LQR`) and Appendix A Theorem A.2 and
Corollary A.3 of Julian Skifstad, Xinyue Annie Yang, and Glen Chou, *"Local
Linearity of LLMs Enables Activation Steering via Model-Based Linear Optimal Control"*
(`arXiv:2604.19018v1`):

- **Control residual and canonical Taylor remainder**:
  nominal control residual `Papers.arxiv_2604_19018.controlResidual`
  ($\varepsilon_k = \bar{z}_{k+1} - \phi_k(\bar{z}_k)$) and first-order Taylor remainder
  `Papers.arxiv_2604_19018.layerRemainder`
  ($r_k(\delta z) = \phi_k(\bar{z}_k + \delta z) - \phi_k(\bar{z}_k) - D\phi_k(\bar{z}_k)\delta z$)
  defined directly via `Convex.taylorRemainder` (`PaperLib.Analysis.Convex.HessianTaylor`),
  together with the $C^2$ local quadratic bound bridge
  `Papers.arxiv_2604_19018.exists_quadratic_taylorRemainder_bound_of_contDiff` and
  `Papers.arxiv_2604_19018.exists_nhds_quadratic_taylorRemainder_bound_of_contDiff`, plus the
  mean-value bound `Papers.arxiv_2604_19018.norm_taylorRemainder_le_of_fderiv_sub_le`.
- **Closed-loop nonlinear deviation dynamics and transition operators**:
  closed-loop operator `Papers.arxiv_2604_19018.closedLoopOperator` ($\hat{A}_k = A_k - K_k$),
  transition operator `Papers.arxiv_2604_19018.closedLoopTransition` ($\hat{\Phi}_{k,j}$),
  closed-loop rollout `Papers.arxiv_2604_19018.closedLoopTrackingRollout`, state deviation
  `Papers.arxiv_2604_19018.stateDeviation` ($\delta z_k = z_k - \bar{z}_k$), exact one-step
  nonlinear recursion `Papers.arxiv_2604_19018.stateDeviation_succ_eq`, and exact unrolled
  deviation formulas `Papers.arxiv_2604_19018.stateDeviation_eq_unrolled` and
  `Papers.arxiv_2604_19018.stateDeviation_oneIndexed_eq_unrolled`.
- **Closed-Loop Tracking Error Bound** (Theorem 4.2 `\label{thm:tracking}`, and Theorem A.2
  `\label{ap:thm:tracking}`):
  intermediate triangle-inequality bound `Papers.arxiv_2604_19018.norm_stateDeviation_le_sum_sub`
  (with $\|r_i(\delta z_i) - \varepsilon_i\|$), quadratic tracking bounds
  `Papers.arxiv_2604_19018.norm_stateDeviation_le_quadratic_bound`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_le_of_mem_nhds`, and
  `Papers.arxiv_2604_19018.norm_stateDeviation_le_of_contDiff_nhds`, plus 1-indexed versions
  (`Papers.arxiv_2604_19018.norm_stateDeviation_oneIndexed_le_of_contDiff_nhds`).
- **Feature Strength Tracking Error Bound** (Corollary 4.3 `\label{thm:feature_tracking}`, and
  Corollary A.3):
  `Papers.arxiv_2604_19018.featureTrackingError` ($\epsilon_k = v_k^\top z_k - \beta_k^*$),
  covector transition functional `Papers.arxiv_2604_19018.featureTransitionFunctional`
  ($v_k^\top \hat{\Phi}_{k,j}$), unrolled representation, repaired bounds
  `Papers.arxiv_2604_19018.abs_featureTrackingError_le_sum_sub`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_le_quadratic_bound`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_le_of_contDiff_nhds`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_le_general`, and 1-indexed versions
  (`Papers.arxiv_2604_19018.abs_featureTrackingError_oneIndexed_le_of_contDiff_nhds`).
- **Discrepancy counterexamples** (`README.md#formalization-notes`):
  non-degenerate `EuclideanSpace ℝ (Fin 2)` Riccati-coupled `transformerBlock` counterexamples
  `Papers.arxiv_2604_19018.counterexample_tracking_bound_plus_sign` and
  `Papers.arxiv_2604_19018.counterexample_feature_tracking_outer_index_and_nominal`.

## Main declarations

- `Papers.arxiv_2604_19018.controlResidual`, `Papers.arxiv_2604_19018.layerRemainder`,
  `Papers.arxiv_2604_19018.exists_quadratic_taylorRemainder_bound_of_contDiff`,
  `Papers.arxiv_2604_19018.exists_nhds_quadratic_taylorRemainder_bound_of_contDiff`,
  `Papers.arxiv_2604_19018.norm_taylorRemainder_le_of_fderiv_sub_le`.
- `Papers.arxiv_2604_19018.closedLoopOperator`,
  `Papers.arxiv_2604_19018.closedLoopTransition`,
  `Papers.arxiv_2604_19018.closedLoopTrackingRollout`,
  `Papers.arxiv_2604_19018.stateDeviation`,
  `Papers.arxiv_2604_19018.stateDeviation_succ_eq`,
  `Papers.arxiv_2604_19018.stateDeviation_eq_unrolled`.
- `Papers.arxiv_2604_19018.trackingErrorBound`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_le_sum_sub`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_le_quadratic_bound`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_le_trackingErrorBound`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_le_of_mem_nhds`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_le_of_contDiff_nhds`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_oneIndexed_le_sum_sub`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_oneIndexed_le_quadratic_bound`,
  `Papers.arxiv_2604_19018.norm_stateDeviation_oneIndexed_le_of_contDiff_nhds`.
- `Papers.arxiv_2604_19018.featureTrackingError`,
  `Papers.arxiv_2604_19018.featureTransitionFunctional`,
  `Papers.arxiv_2604_19018.featureTrackingError_eq_unrolled`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_le_sum_sub`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_le_quadratic_bound`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_le_of_contDiff_nhds`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_le_general`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_oneIndexed_le_quadratic_bound`,
  `Papers.arxiv_2604_19018.abs_featureTrackingError_oneIndexed_le_of_contDiff_nhds`.
- `Papers.arxiv_2604_19018.counterexample_tracking_bound_plus_sign`,
  `Papers.arxiv_2604_19018.counterexample_feature_tracking_outer_index_and_nominal`.

## Source correspondence

- `arxiv_version.tex`, Section 4.3, and Appendix A.

## Formalization Notes

- In Theorem 4.2 (`\label{thm:tracking}`, Eq. (15a), `arxiv_version.tex:331`), Theorem A.2
  (`\label{ap:thm:tracking}`, Eq. (23a), `arxiv_version.tex:910`), Corollary 4.3
  (`\label{thm:feature_tracking}`, Eq. (16a), `arxiv_version.tex:342`), and Corollary A.3
  (Eq. (25a), `arxiv_version.tex:992`), the intermediate display writes
  $\|r_i(\delta z_i) + \varepsilon_i\|$ with a plus sign, whereas the proof's unrolled formula has
  $r_i(\delta z_i) - \varepsilon_i$.
- In Corollary 4.3 (Eq. (16b), `arxiv_version.tex:343`) and Corollary A.3 (Eq. (25b),
  `arxiv_version.tex:993`), the summand writes $\|\varepsilon_k\|$ instead of $\|\varepsilon_i\|$,
  and the proof (`arxiv_version.tex:1009`) uses the LFS nominal alignment hypothesis
  $v_k^\top \bar{z}_k = \beta_k^*$. See `README.md#formalization-notes`.
-/

public section

open scoped RealInnerProductSpace Matrix
open Filter

namespace Papers.arxiv_2604_19018

/-! ### 1. Control residual, Taylor remainder, and $C^2$ local quadratic bounds -/

section ResidualAndRemainder

variable {E : Type*}

/-- Control residual $\varepsilon_k := \bar{z}_{k+1} - \phi_k(\bar{z}_k)$ required for the nominal
trajectory $\{\bar{z}_k\}$ to satisfy $\bar{z}_{k+1} = \phi_k(\bar{z}_k) + \varepsilon_k$
(Theorem 4.2, `arxiv_version.tex:316`). -/
def controlResidual [Sub E] (ϕ : ℕ → E → E) (zBar : ℕ → E) (k : ℕ) : E :=
  zBar (k + 1) - ϕ k (zBar k)

theorem controlResidual_def [Sub E] (ϕ : ℕ → E → E) (zBar : ℕ → E) (k : ℕ) :
    controlResidual ϕ zBar k = zBar (k + 1) - ϕ k (zBar k) := by rfl

@[simp, grind =]
lemma phi_add_controlResidual [AddCommGroup E] (ϕ : ℕ → E → E) (zBar : ℕ → E) (k : ℕ) :
    ϕ k (zBar k) + controlResidual ϕ zBar k = zBar (k + 1) :=
  add_sub_cancel (ϕ k (zBar k)) (zBar (k + 1))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order Taylor remainder
$r_k(\delta z) := \phi_k(\bar{z}_k + \delta z) - \phi_k(\bar{z}_k) - D\phi_k(\bar{z}_k)\delta z$
expressed via canonical `Convex.taylorRemainder` (`PaperLib.Analysis.Convex.HessianTaylor`,
Eq. `\eqref{eq:remainder}`). -/
noncomputable def layerRemainder (ϕ : E → E) (zBar δz : E) : E :=
  Convex.taylorRemainder ϕ (zBar + δz) zBar

theorem layerRemainder_eq_taylorRemainder (ϕ : E → E) (zBar δz : E) :
    layerRemainder ϕ zBar δz = Convex.taylorRemainder ϕ (zBar + δz) zBar := by rfl

theorem layerRemainder_def (ϕ : E → E) (zBar δz : E) :
    layerRemainder ϕ zBar δz = ϕ (zBar + δz) - ϕ zBar - fderiv ℝ ϕ zBar δz := by
  rw [layerRemainder_eq_taylorRemainder, Convex.taylorRemainder_def, add_sub_cancel_left]

@[simp, grind =]
lemma layerRemainder_zero (ϕ : E → E) (zBar : E) :
    layerRemainder ϕ zBar 0 = 0 := by
  simp [layerRemainder_def]

theorem layerRemainder_eq_of_hasFDerivAt {ϕ : E → E} {A : E →L[ℝ] E} {zBar : E}
    (hϕ : HasFDerivAt ϕ A zBar) (δz : E) :
    layerRemainder ϕ zBar δz = ϕ (zBar + δz) - ϕ zBar - A δz := by
  rw [layerRemainder_def, hϕ.fderiv]

/-- Exact first-order Taylor expansion $\phi(\bar{z} + \delta z) = \phi(\bar{z}) +
D\phi(\bar{z})\delta z + r(\delta z)$ (Appendix A, proof of Theorem A.2, line 931). -/
theorem apply_add_eq_add_layerRemainder (ϕ : E → E) (zBar δz : E) :
    ϕ (zBar + δz) = ϕ zBar + fderiv ℝ ϕ zBar δz + layerRemainder ϕ zBar δz := by
  rw [layerRemainder_def]
  abel

/-- **Quadratic Taylor remainder bound on a closed ball from $C^2$ regularity**: on any proper
real normed space $E$ (such as finite-dimensional $\mathbb{R}^d$ under any vector norm), if
$\phi \in C^2(E, E)$ then for every radius $\rho \ge 0$ there exists $L \ge 0$ such that
$\|r(\delta z)\| \le \frac{1}{2} L \|\delta z\|^2$ for all $\|\delta z\| \le \rho$
(using `Convex.norm_taylorRemainder_le_of_convex`). -/
theorem exists_quadratic_taylorRemainder_bound_of_contDiff [ProperSpace E]
    {ϕ : E → E} (hϕ : ContDiff ℝ 2 ϕ) (zBar : E) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ L ≥ 0, ∀ δz ∈ Metric.closedBall (0 : E) ρ,
      ‖layerRemainder ϕ zBar δz‖ ≤ L / 2 * ‖δz‖ ^ 2 := by
  have hcont_hess : Continuous (fun z ↦ ‖fderiv ℝ (fderiv ℝ ϕ) z‖) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ ϕ) := hϕ.fderiv_right (by norm_num)
    have h0 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ ϕ)) := h1.fderiv_right (by norm_num)
    exact continuous_norm.comp h0.continuous
  have hcpt : IsCompact (Metric.closedBall zBar ρ) := isCompact_closedBall zBar ρ
  have hne : (Metric.closedBall zBar ρ).Nonempty := ⟨zBar, Metric.mem_closedBall_self hρ⟩
  obtain ⟨z₀, hz₀, hmax⟩ := hcpt.exists_isMaxOn hne hcont_hess.continuousOn
  refine ⟨‖fderiv ℝ (fderiv ℝ ϕ) z₀‖, norm_nonneg _, fun δz hδz ↦ ?_⟩
  have hx : zBar + δz ∈ Metric.closedBall zBar ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp hδz
  have hconv := Convex.norm_taylorRemainder_le_of_convex (f := ϕ) (U := Set.univ)
    (K₁ := Metric.closedBall zBar ρ) isOpen_univ hϕ.contDiffOn
    (convex_closedBall zBar ρ) (Set.subset_univ _)
    (fun z hz ↦ hmax hz) hx (Metric.mem_closedBall_self hρ)
  simpa only [layerRemainder_eq_taylorRemainder, add_sub_cancel_left] using hconv

/-- **Neighborhood quadratic Taylor remainder bound from $C^2$ regularity** (Theorem 4.2, Eq.
`\eqref{eq:remainder}`): on any proper real normed space $E$, every $\phi \in C^2(E, E)$ satisfies
$\|r(\delta z)\| \le \frac{1}{2} L \|\delta z\|^2$ on some neighborhood $U \in \mathcal{N}(0)$
for some $L \ge 0$. -/
theorem exists_nhds_quadratic_taylorRemainder_bound_of_contDiff [ProperSpace E]
    {ϕ : E → E} (hϕ : ContDiff ℝ 2 ϕ) (zBar : E) :
    ∃ U ∈ nhds (0 : E), ∃ L ≥ 0, ∀ δz ∈ U,
      ‖layerRemainder ϕ zBar δz‖ ≤ L / 2 * ‖δz‖ ^ 2 := by
  obtain ⟨L, hL, hbound⟩ :=
    exists_quadratic_taylorRemainder_bound_of_contDiff hϕ zBar zero_le_one
  exact ⟨Metric.closedBall (0 : E) 1, Metric.closedBall_mem_nhds 0 zero_lt_one, L, hL, hbound⟩

private lemma exists_finset_nhds_quadratic_layerRemainder_bound [ProperSpace E]
    (ϕ : ℕ → E → E) (zBar : ℕ → E) (s : Finset ℕ) (hϕ : ∀ i ∈ s, ContDiff ℝ 2 (ϕ i)) :
    ∃ (U : ℕ → Set E) (L : ℕ → ℝ),
      (∀ i ∈ s, U i ∈ nhds (0 : E)) ∧ (∀ i ∈ s, 0 ≤ L i) ∧
      ∀ i ∈ s, ∀ δz ∈ U i, ‖layerRemainder (ϕ i) (zBar i) δz‖ ≤ L i / 2 * ‖δz‖ ^ 2 := by
  have hloc : ∀ i : ℕ, ∃ U ∈ nhds (0 : E), ∃ L ≥ 0,
      i ∈ s → ∀ δz ∈ U, ‖layerRemainder (ϕ i) (zBar i) δz‖ ≤ L / 2 * ‖δz‖ ^ 2 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨U, hU, L, hL, hbd⟩ :=
        exists_nhds_quadratic_taylorRemainder_bound_of_contDiff (hϕ i hi) (zBar i)
      exact ⟨U, hU, L, hL, fun _ ↦ hbd⟩
    · exact ⟨Set.univ, Filter.univ_mem, 0, le_rfl, fun h ↦ absurd h hi⟩
  choose U hU L hL hbd using hloc
  exact ⟨U, L, fun i _ ↦ hU i, fun i _ ↦ hL i, hbd⟩

/-- **Mean-value derivation of the quadratic Taylor remainder bound** on an arbitrary real normed
space $E$: if $\phi$ is differentiable along $[\bar{z}, \bar{z} + \delta z]$ and
$\|D\phi(z) - D\phi(\bar{z})\| \le \frac{1}{2} L \|\delta z\|$ on that segment, then
$\|r(\delta z)\| \le \frac{1}{2} L \|\delta z\|^2$ (Eq. `\eqref{eq:remainder}`). -/
theorem norm_taylorRemainder_le_of_fderiv_sub_le (ϕ : E → E) (zBar : E) {L : ℝ} (δz : E)
    (hdiff : ∀ z ∈ segment ℝ zBar (zBar + δz), DifferentiableAt ℝ ϕ z)
    (hlip : ∀ z ∈ segment ℝ zBar (zBar + δz),
      ‖fderiv ℝ ϕ z - fderiv ℝ ϕ zBar‖ ≤ L / 2 * ‖δz‖) :
    ‖layerRemainder ϕ zBar δz‖ ≤ L / 2 * ‖δz‖ ^ 2 := by
  let A : E →L[ℝ] E := fderiv ℝ ϕ zBar
  let g : E → E := fun z ↦ ϕ z - A z
  have hg_fderiv : ∀ z ∈ segment ℝ zBar (zBar + δz),
      HasFDerivWithinAt g (fderiv ℝ ϕ z - A) (segment ℝ zBar (zBar + δz)) z := fun z hz ↦
    ((hdiff z hz).hasFDerivAt.sub A.hasFDerivAt).hasFDerivWithinAt
  have hbound := (convex_segment zBar (zBar + δz)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_fderiv hlip (left_mem_segment ℝ zBar (zBar + δz))
    (right_mem_segment ℝ zBar (zBar + δz))
  have hgsub : g (zBar + δz) - g zBar = layerRemainder ϕ zBar δz := by
    dsimp only [g, A]
    rw [map_add, layerRemainder_def]
    abel
  have hsub : zBar + δz - zBar = δz := add_sub_cancel_left zBar δz
  rw [hgsub, hsub] at hbound
  calc ‖layerRemainder ϕ zBar δz‖ ≤ L / 2 * ‖δz‖ * ‖δz‖ := hbound
    _ = L / 2 * ‖δz‖ ^ 2 := by ring

end ResidualAndRemainder

/-! ### 2. Closed-loop deviation dynamics and transition operators -/

section ClosedLoopTracking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed-loop linearized layer operator $\hat{A}_k := A_k - K_k$ under linear state-feedback
gain $K_k \colon E \toL[\mathbb{R}] E$ (Theorem 4.2, line 318). -/
def closedLoopOperator (A K : E →L[ℝ] E) : E →L[ℝ] E :=
  A - K

theorem closedLoopOperator_def (A K : E →L[ℝ] E) :
    closedLoopOperator A K = A - K := by rfl

@[simp, grind =]
lemma closedLoopOperator_apply (A K : E →L[ℝ] E) (x : E) :
    closedLoopOperator A K x = A x - K x := by rfl

/-- Closed-loop transition operator $\hat{\Phi}_{k,j} := \hat{A}_{k-1} \cdots \hat{A}_j$ for
$k > j$ and $\hat{\Phi}_{k,j} := I$ for $k \le j$ (Eqs. `\eqref{eq:transition_matrices}` and
`\eqref{eq:app_transition_matrices}`). -/
def closedLoopTransition (Ahat : ℕ → E →L[ℝ] E) : ℕ → ℕ → E →L[ℝ] E
  | 0, _ => ContinuousLinearMap.id ℝ E
  | k + 1, j =>
      if j < k + 1 then (Ahat k).comp (closedLoopTransition Ahat k j)
      else ContinuousLinearMap.id ℝ E

theorem closedLoopTransition_def (Ahat : ℕ → E →L[ℝ] E) (k j : ℕ) :
    closedLoopTransition Ahat k j =
      Nat.rec (fun _ ↦ ContinuousLinearMap.id ℝ E)
        (fun m rec j' ↦
          if j' < m + 1 then (Ahat m).comp (rec j') else ContinuousLinearMap.id ℝ E) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    change (if j < k + 1 then (Ahat k).comp (closedLoopTransition Ahat k j)
        else ContinuousLinearMap.id ℝ E) = _
    rw [ih]

@[simp, grind =]
lemma closedLoopTransition_self (Ahat : ℕ → E →L[ℝ] E) (k : ℕ) :
    closedLoopTransition Ahat k k = ContinuousLinearMap.id ℝ E := by
  cases k with
  | zero => rfl
  | succ k => simp [closedLoopTransition]

@[simp, grind =]
lemma closedLoopTransition_of_le (Ahat : ℕ → E →L[ℝ] E) {k j : ℕ} (hkj : k ≤ j) :
    closedLoopTransition Ahat k j = ContinuousLinearMap.id ℝ E := by
  cases k with
  | zero => rfl
  | succ k => simp [closedLoopTransition, not_lt_of_ge hkj]

/-- One-step forward recursion $\hat{\Phi}_{k+1,j} = \hat{A}_k \circ \hat{\Phi}_{k,j}$ whenever
$j \le k$ (Eq. `\eqref{eq:app_transition_matrices}`). -/
@[simp, grind =]
theorem closedLoopTransition_succ_of_le (Ahat : ℕ → E →L[ℝ] E) {k j : ℕ} (hjk : j ≤ k) :
    closedLoopTransition Ahat (k + 1) j =
      (Ahat k).comp (closedLoopTransition Ahat k j) := by
  have hlt : j < k + 1 := Nat.lt_succ_of_le hjk
  simp [closedLoopTransition, hlt]

@[grind =]
lemma closedLoopTransition_succ_self (Ahat : ℕ → E →L[ℝ] E) (j : ℕ) :
    closedLoopTransition Ahat (j + 1) j = Ahat j := by
  rw [closedLoopTransition_succ_of_le Ahat le_rfl, closedLoopTransition_self,
    ContinuousLinearMap.comp_id]

/-- Closed-loop state rollout $z_{k+1} = \phi_k(z_k) - K_k(z_k - \bar{z}_k)$ under linear state
feedback $\delta u_k = -K_k \delta z_k$ with $\bar{u}_k = 0$ (`steeredRollout`, Theorem 4.2,
`arxiv_version.tex:316-318`). -/
def closedLoopTrackingRollout (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) (z₀ : E) :
    ℕ → E :=
  steeredRollout ϕ (fun k z ↦ -(K k (z - zBar k))) z₀

theorem closedLoopTrackingRollout_def (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E)
    (z₀ : E) :
    closedLoopTrackingRollout ϕ zBar K z₀ =
      steeredRollout ϕ (fun k z ↦ -(K k (z - zBar k))) z₀ := by rfl

@[simp, grind =]
lemma closedLoopTrackingRollout_zero (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E)
    (z₀ : E) :
    closedLoopTrackingRollout ϕ zBar K z₀ 0 = z₀ := by
  rw [closedLoopTrackingRollout_def, steeredRollout_zero]

@[simp, grind =]
lemma closedLoopTrackingRollout_succ (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E)
    (z₀ : E) (k : ℕ) :
    closedLoopTrackingRollout ϕ zBar K z₀ (k + 1) =
      ϕ k (closedLoopTrackingRollout ϕ zBar K z₀ k) -
        K k (closedLoopTrackingRollout ϕ zBar K z₀ k - zBar k) := by
  rw [closedLoopTrackingRollout_def, steeredRollout_succ]
  exact (sub_eq_add_neg _ _).symm

/-- Closed-loop state deviation $\delta z_k := z_k - \bar{z}_k$ from the nominal trajectory
$\bar{z}_k$ under linear state feedback $\delta u_k = -K_k \delta z_k$ (Theorem 4.2 / A.2). -/
def stateDeviation (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) (z₀ : E) (k : ℕ) : E :=
  closedLoopTrackingRollout ϕ zBar K z₀ k - zBar k

theorem stateDeviation_def (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) (z₀ : E)
    (k : ℕ) :
    stateDeviation ϕ zBar K z₀ k = closedLoopTrackingRollout ϕ zBar K z₀ k - zBar k := by rfl

@[simp, grind =]
lemma stateDeviation_zero (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) (z₀ : E) :
    stateDeviation ϕ zBar K z₀ 0 = z₀ - zBar 0 := by
  rw [stateDeviation_def, closedLoopTrackingRollout_zero]

@[simp, grind =]
lemma zBar_add_stateDeviation (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) (z₀ : E)
    (k : ℕ) :
    zBar k + stateDeviation ϕ zBar K z₀ k = closedLoopTrackingRollout ϕ zBar K z₀ k := by
  rw [stateDeviation_def]
  exact add_sub_cancel (zBar k) _

/-- **Exact one-step nonlinear closed-loop deviation dynamics** (Appendix A, proof of Theorem A.2,
lines 920–945):
$\delta z_{k+1} = \hat{A}_k \delta z_k + r_k(\delta z_k) - \varepsilon_k$ with
$A_k = D\phi_k(\bar{z}_k)$ and $\hat{A}_k = A_k - K_k$. -/
theorem stateDeviation_succ_eq (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) (z₀ : E)
    (k : ℕ) :
    stateDeviation ϕ zBar K z₀ (k + 1) =
      closedLoopOperator (fderiv ℝ (ϕ k) (zBar k)) (K k) (stateDeviation ϕ zBar K z₀ k) +
        layerRemainder (ϕ k) (zBar k) (stateDeviation ϕ zBar K z₀ k) -
        controlResidual ϕ zBar k := by
  rw [stateDeviation_def, closedLoopTrackingRollout_succ, ← stateDeviation_def,
    ← zBar_add_stateDeviation ϕ zBar K z₀ k,
    apply_add_eq_add_layerRemainder (ϕ k) (zBar k) (stateDeviation ϕ zBar K z₀ k),
    closedLoopOperator_apply, controlResidual_def]
  abel

/-- **Exact unrolled closed-loop deviation recursion** (Appendix A, proof of Theorem A.2, lines
947–972, and Corollary A.3, line 1002): for every layer $k \in \mathbb{N}$ with
$A_i = D\phi_i(\bar{z}_i)$,
$\delta z_k = \hat{\Phi}_{k,0} \delta z_0 + \sum_{i=0}^{k-1} \hat{\Phi}_{k,i+1}
(r_i(\delta z_i) - \varepsilon_i)$. -/
theorem stateDeviation_eq_unrolled (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E)
    (z₀ : E) (k : ℕ) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := stateDeviation ϕ zBar K z₀
    δz k =
      closedLoopTransition Ahat k 0 (δz 0) +
        ∑ i ∈ Finset.range k,
          closedLoopTransition Ahat k (i + 1)
            (layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i) := by
  intro Ahat δz
  induction k with
  | zero => simp [δz]
  | succ k ih =>
    have hstep : δz (k + 1) =
        Ahat k (δz k) +
          (layerRemainder (ϕ k) (zBar k) (δz k) - controlResidual ϕ zBar k) := by
      dsimp only [Ahat, δz]
      rw [stateDeviation_succ_eq ϕ zBar K z₀ k, add_sub_assoc]
    have hAhat :
        Ahat k (δz k) =
          closedLoopTransition Ahat (k + 1) 0 (δz 0) +
            ∑ i ∈ Finset.range k,
              closedLoopTransition Ahat (k + 1) (i + 1)
                (layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i) := by
      rw [ih, map_add, map_sum, closedLoopTransition_succ_of_le Ahat (Nat.zero_le k),
        ContinuousLinearMap.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      rw [closedLoopTransition_succ_of_le Ahat hik, ContinuousLinearMap.comp_apply]
    rw [hstep, hAhat, Finset.sum_range_succ, closedLoopTransition_self,
      ContinuousLinearMap.id_apply, add_assoc]

/-- **Theorem 4.2 / A.2 (First tracking error bound, repaired Eq. (15a) / (23a))**: for any norm
`‖·‖` on $E$,
$\|\delta z_k\| \le \|\hat{\Phi}_{k,0}\| \|\delta z_0\| + \sum_{i=0}^{k-1} \|\hat{\Phi}_{k,i+1}\|
\|r_i(\delta z_i) - \varepsilon_i\|$. -/
theorem norm_stateDeviation_le_sum_sub (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E)
    (z₀ : E) (k : ℕ) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := stateDeviation ϕ zBar K z₀
    ‖δz k‖ ≤
      ‖closedLoopTransition Ahat k 0‖ * ‖δz 0‖ +
        ∑ i ∈ Finset.range k,
          ‖closedLoopTransition Ahat k (i + 1)‖ *
            ‖layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i‖ := by
  intro Ahat δz
  dsimp only [Ahat, δz]
  rw [stateDeviation_eq_unrolled ϕ zBar K z₀ k]
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact ContinuousLinearMap.le_opNorm _ _

private lemma norm_layerRemainder_sub_controlResidual_le (ϕ : E → E) (zBar δz ε : E) {L : ℝ}
    (hrem : ‖layerRemainder ϕ zBar δz‖ ≤ L / 2 * ‖δz‖ ^ 2) :
    ‖layerRemainder ϕ zBar δz - ε‖ ≤ ‖ε‖ + L / 2 * ‖δz‖ ^ 2 := by
  calc ‖layerRemainder ϕ zBar δz - ε‖
      ≤ ‖layerRemainder ϕ zBar δz‖ + ‖ε‖ := norm_sub_le _ _
    _ ≤ L / 2 * ‖δz‖ ^ 2 + ‖ε‖ := add_le_add hrem le_rfl
    _ = ‖ε‖ + L / 2 * ‖δz‖ ^ 2 := add_comm _ _

/-- Worst-case closed-loop trajectory tracking error upper bound
$\|\hat{\Phi}_{k,0}\| \|\delta z_0\| + \sum_{i=0}^{k-1} \|\hat{\Phi}_{k,i+1}\|
(\|\varepsilon_i\| + \frac{L_i}{2} \|\delta z_i\|^2)$ (Eq. `\eqref{eq:tracking_error_bound}`). -/
noncomputable def trackingErrorBound (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E)
    (L : ℕ → ℝ) (z₀ : E) (k : ℕ) : ℝ :=
  let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
  let δz := stateDeviation ϕ zBar K z₀
  ‖closedLoopTransition Ahat k 0‖ * ‖δz 0‖ + ∑ i ∈ Finset.range k,
    ‖closedLoopTransition Ahat k (i + 1)‖ * (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2)

theorem trackingErrorBound_def (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E)
    (L : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    trackingErrorBound ϕ zBar K L z₀ k =
      let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
      let δz := stateDeviation ϕ zBar K z₀
      ‖closedLoopTransition Ahat k 0‖ * ‖δz 0‖ + ∑ i ∈ Finset.range k,
        ‖closedLoopTransition Ahat k (i + 1)‖ *
          (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2) := by rfl

/-- **Theorem 4.2 / A.2 (Closed-Loop Tracking Error Bound, Eq. (15b) / (23b))**: if the
Taylor remainders satisfy $\|r_i(\delta z_i)\| \le \frac{1}{2} L_i \|\delta z_i\|^2$ for $i < k$,
then
$\|\delta z_k\| \le \|\hat{\Phi}_{k,0}\| \|\delta z_0\| + \sum_{i=0}^{k-1} \|\hat{\Phi}_{k,i+1}\|
(\|\varepsilon_i\| + \frac{L_i}{2} \|\delta z_i\|^2)$. -/
theorem norm_stateDeviation_le_quadratic_bound (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (L : ℕ → ℝ) (z₀ : E) {k : ℕ}
    (hrem : ∀ i < k,
      ‖layerRemainder (ϕ i) (zBar i) (stateDeviation ϕ zBar K z₀ i)‖ ≤
        L i / 2 * ‖stateDeviation ϕ zBar K z₀ i‖ ^ 2) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := stateDeviation ϕ zBar K z₀
    ‖δz k‖ ≤
      ‖closedLoopTransition Ahat k 0‖ * ‖δz 0‖ +
        ∑ i ∈ Finset.range k,
          ‖closedLoopTransition Ahat k (i + 1)‖ *
            (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2) := by
  intro Ahat δz
  refine (norm_stateDeviation_le_sum_sub ϕ zBar K z₀ k).trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (norm_layerRemainder_sub_controlResidual_le (ϕ i) (zBar i) (δz i)
      (controlResidual ϕ zBar i) (hrem i (Finset.mem_range.mp hi))) (norm_nonneg _)

/-- Concise `trackingErrorBound` formulation of Theorem 4.2 / A.2. -/
theorem norm_stateDeviation_le_trackingErrorBound (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (L : ℕ → ℝ) (z₀ : E) {k : ℕ}
    (hrem : ∀ i < k,
      ‖layerRemainder (ϕ i) (zBar i) (stateDeviation ϕ zBar K z₀ i)‖ ≤
        L i / 2 * ‖stateDeviation ϕ zBar K z₀ i‖ ^ 2) :
    ‖stateDeviation ϕ zBar K z₀ k‖ ≤ trackingErrorBound ϕ zBar K L z₀ k :=
  norm_stateDeviation_le_quadratic_bound ϕ zBar K L z₀ hrem

/-- Neighborhood version of **Theorem 4.2 / A.2**: when the quadratic
Taylor remainder bound $\|r_i(\delta z)\| \le \frac{1}{2} L_i \|\delta z\|^2$ holds for $\delta z$
in a neighborhood $U_i$ of $0$ and the deviations satisfy $\delta z_i \in U_i$ for $i < k$,
`trackingErrorBound` holds. -/
theorem norm_stateDeviation_le_of_mem_nhds (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (L : ℕ → ℝ) (U : ℕ → Set E) (z₀ : E) {k : ℕ}
    (hrem : ∀ i < k, ∀ δz ∈ U i,
      ‖layerRemainder (ϕ i) (zBar i) δz‖ ≤ L i / 2 * ‖δz‖ ^ 2)
    (hmem : ∀ i < k, stateDeviation ϕ zBar K z₀ i ∈ U i) :
    ‖stateDeviation ϕ zBar K z₀ k‖ ≤ trackingErrorBound ϕ zBar K L z₀ k :=
  norm_stateDeviation_le_trackingErrorBound ϕ zBar K L z₀ fun i hi ↦ hrem i hi _ (hmem i hi)

/-- **$C^2$-derived version of Theorem 4.2 / A.2**: on a proper real
normed space $E$, assuming only $\phi_i \in C^2(E, E)$ for $i < k$ produces neighborhoods
$U_i \in \mathcal{N}(0)$ and constants $L_i \ge 0$ such that for any initial condition $z_0$ whose
trajectory deviations satisfy $\delta z_i \in U_i$ for $i < k$, `trackingErrorBound` holds. -/
theorem norm_stateDeviation_le_of_contDiff_nhds [ProperSpace E]
    (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) {k : ℕ}
    (hϕ : ∀ i < k, ContDiff ℝ 2 (ϕ i)) :
    ∃ (U : ℕ → Set E) (L : ℕ → ℝ),
      (∀ i < k, U i ∈ nhds (0 : E)) ∧
      (∀ i < k, 0 ≤ L i) ∧
      ∀ z₀ : E, (∀ i < k, stateDeviation ϕ zBar K z₀ i ∈ U i) →
        ‖stateDeviation ϕ zBar K z₀ k‖ ≤ trackingErrorBound ϕ zBar K L z₀ k := by
  obtain ⟨U, L, hU, hL, hbd⟩ := exists_finset_nhds_quadratic_layerRemainder_bound
    ϕ zBar (Finset.range k) fun i hi ↦ hϕ i (Finset.mem_range.mp hi)
  exact ⟨U, L, fun i hi ↦ hU i (Finset.mem_range.mpr hi),
    fun i hi ↦ hL i (Finset.mem_range.mpr hi), fun z₀ hmem ↦
      norm_stateDeviation_le_of_mem_nhds ϕ zBar K L U z₀
        (fun i hik ↦ hbd i (Finset.mem_range.mpr hik)) hmem⟩

/-- **1-indexed unrolled closed-loop deviation formula** matching $k \in \{1, \dots, \ell\}$
(`arxiv_version.tex:966-972`):
$\delta z_k = \hat{\Phi}_{k,1} \delta z_1 + \sum_{i=1}^{k-1} \hat{\Phi}_{k,i+1}
(r_i(\delta z_i) - \varepsilon_i)$. -/
theorem stateDeviation_oneIndexed_eq_unrolled (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (z₁ : E) {k : ℕ} (hk : 1 ≤ k) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := fun j ↦ stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
      (fun m ↦ K (m + 1)) z₁ (j - 1)
    δz k =
      closedLoopTransition Ahat k 1 (δz 1) +
        ∑ i ∈ Finset.Ico 1 k,
          closedLoopTransition Ahat k (i + 1)
            (layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i) := by
  intro Ahat δz
  have hshift_trans : ∀ m j,
      closedLoopTransition (fun i ↦ Ahat (i + 1)) m j =
        closedLoopTransition Ahat (m + 1) (j + 1) := by
    intro m j
    induction m generalizing j with
    | zero =>
      rw [closedLoopTransition, closedLoopTransition_of_le Ahat (Nat.le_add_left 1 j)]
    | succ m ih =>
      by_cases hjm : j ≤ m
      · rw [closedLoopTransition_succ_of_le _ hjm,
          closedLoopTransition_succ_of_le Ahat (Nat.add_le_add_right hjm 1), ih j]
      · have hle : m + 1 ≤ j := Nat.succ_le_of_lt (lt_of_not_ge hjm)
        rw [closedLoopTransition_of_le _ hle,
          closedLoopTransition_of_le Ahat (Nat.add_le_add_right hle 1)]
  have hunroll := stateDeviation_eq_unrolled (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
    (fun m ↦ K (m + 1)) z₁ (k - 1)
  dsimp only at hunroll
  change δz k = _
  dsimp only [δz, Ahat]
  rw [hunroll, hshift_trans (k - 1) 0, Nat.sub_add_cancel hk]
  congr 1
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hshift_trans (k - 1) (i + 1), Nat.sub_add_cancel hk, add_comm 1 i]
  rfl

/-- **1-indexed Theorem 4.2 / A.2 (Repaired Eq. (15a) / (23a))**: for
$k \ge 1$ with $\Delta_1 = \|\hat{\Phi}_{k,1}\| \|\delta z_1\|$,
$\|\delta z_k\| \le \Delta_1 + \sum_{i=1}^{k-1} \|\hat{\Phi}_{k,i+1}\|
\|r_i(\delta z_i) - \varepsilon_i\|$. -/
theorem norm_stateDeviation_oneIndexed_le_sum_sub (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (z₁ : E) {k : ℕ} (hk : 1 ≤ k) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := fun j ↦ stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
      (fun m ↦ K (m + 1)) z₁ (j - 1)
    ‖δz k‖ ≤
      ‖closedLoopTransition Ahat k 1‖ * ‖δz 1‖ +
        ∑ i ∈ Finset.Ico 1 k,
          ‖closedLoopTransition Ahat k (i + 1)‖ *
            ‖layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i‖ := by
  intro Ahat δz
  have hunroll := stateDeviation_oneIndexed_eq_unrolled ϕ zBar K z₁ hk
  dsimp only at hunroll
  change ‖δz k‖ ≤ _
  dsimp only [δz, Ahat]
  rw [hunroll]
  refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact ContinuousLinearMap.le_opNorm _ _

/-- **1-indexed Theorem 4.2 / A.2 (Eq. (15b) / (23b))**: for
$k \ge 1$ with $\Delta_1 = \|\hat{\Phi}_{k,1}\| \|\delta z_1\|$, if
$\|r_i(\delta z_i)\| \le \frac{1}{2} L_i \|\delta z_i\|^2$ for $1 \le i < k$, then
$\|\delta z_k\| \le \Delta_1 + \sum_{i=1}^{k-1} \|\hat{\Phi}_{k,i+1}\|
(\|\varepsilon_i\| + \frac{L_i}{2} \|\delta z_i\|^2)$. -/
theorem norm_stateDeviation_oneIndexed_le_quadratic_bound (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (L : ℕ → ℝ) (z₁ : E) {k : ℕ} (hk : 1 ≤ k)
    (hrem : ∀ i ∈ Finset.Ico 1 k,
      let δz := stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
        (fun m ↦ K (m + 1)) z₁ (i - 1)
      ‖layerRemainder (ϕ i) (zBar i) δz‖ ≤ L i / 2 * ‖δz‖ ^ 2) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := fun j ↦ stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
      (fun m ↦ K (m + 1)) z₁ (j - 1)
    ‖δz k‖ ≤
      ‖closedLoopTransition Ahat k 1‖ * ‖δz 1‖ +
        ∑ i ∈ Finset.Ico 1 k,
          ‖closedLoopTransition Ahat k (i + 1)‖ *
            (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2) := by
  intro Ahat δz
  refine (norm_stateDeviation_oneIndexed_le_sum_sub ϕ zBar K z₁ hk).trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (norm_layerRemainder_sub_controlResidual_le (ϕ i) (zBar i) (δz i)
      (controlResidual ϕ zBar i) (hrem i hi)) (norm_nonneg _)

/-- **1-indexed $C^2$-derived Theorem 4.2**: on a proper real normed
space $E$, assuming only $\phi_i \in C^2(E, E)$ for $1 \le i < k$ produces neighborhoods
$U_i \in \mathcal{N}(0)$ and constants $L_i \ge 0$ such that the 1-indexed tracking error bound
holds whenever $\delta z_i \in U_i$ for $1 \le i < k$. -/
theorem norm_stateDeviation_oneIndexed_le_of_contDiff_nhds [ProperSpace E]
    (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) {k : ℕ} (hk : 1 ≤ k)
    (hϕ : ∀ i ∈ Finset.Ico 1 k, ContDiff ℝ 2 (ϕ i)) :
    ∃ (U : ℕ → Set E) (L : ℕ → ℝ),
      (∀ i ∈ Finset.Ico 1 k, U i ∈ nhds (0 : E)) ∧
      (∀ i ∈ Finset.Ico 1 k, 0 ≤ L i) ∧
      ∀ z₁ : E,
        let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
        let δz := fun j ↦ stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
          (fun m ↦ K (m + 1)) z₁ (j - 1)
        (∀ i ∈ Finset.Ico 1 k, δz i ∈ U i) →
          ‖δz k‖ ≤
            ‖closedLoopTransition Ahat k 1‖ * ‖δz 1‖ +
              ∑ i ∈ Finset.Ico 1 k,
                ‖closedLoopTransition Ahat k (i + 1)‖ *
                  (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2) := by
  obtain ⟨U, L, hU, hL, hbd⟩ :=
    exists_finset_nhds_quadratic_layerRemainder_bound ϕ zBar (Finset.Ico 1 k) hϕ
  exact ⟨U, L, hU, hL, fun z₁ hmem ↦
    norm_stateDeviation_oneIndexed_le_quadratic_bound ϕ zBar K L z₁ hk
      fun i hi ↦ hbd i hi _ (hmem i hi)⟩

end ClosedLoopTracking

/-! ### 3. Feature strength tracking error bound (Corollary 4.3 `\label{thm:feature_tracking}`) -/

section FeatureStrengthTracking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Feature strength tracking error $\epsilon_k := v_k^\top z_k - \beta_k^*$ between the realized
feature strength $v_k^\top z_k$ and the target feature strength $\beta_k^*$
(Corollary 4.3, `arxiv_version.tex:339`). -/
def featureTrackingError (v : E) (βStar : ℝ) (z : E) : ℝ :=
  featureStrength v z - βStar

theorem featureTrackingError_def (v : E) (βStar : ℝ) (z : E) :
    featureTrackingError v βStar z = ⟪v, z⟫ - βStar := by
  rw [featureTrackingError, featureStrength_def]

@[simp, grind =]
lemma featureTrackingError_eq_neg_featureDeviation (v : E) (βStar : ℝ) (z : E) :
    featureTrackingError v βStar z = -featureDeviation v βStar z := by
  rw [featureTrackingError_def, featureDeviation_def, neg_sub]

/-- Continuous linear functional $v_k^\top \hat{\Phi}_{k,j} \colon E \toL[\mathbb{R}] \mathbb{R}$
mapping $x \in E$ to $\langle v_k, \hat{\Phi}_{k,j} x \rangle$, with dual norm
$\|v_k^\top \hat{\Phi}_{k,j}\|$ (Eq. `\eqref{eq:feature_tracking_corollary}`). -/
noncomputable def featureTransitionFunctional (v : E) (Ahat : ℕ → E →L[ℝ] E) (k j : ℕ) :
    E →L[ℝ] ℝ :=
  (innerSL ℝ v).comp (closedLoopTransition Ahat k j)

theorem featureTransitionFunctional_def (v : E) (Ahat : ℕ → E →L[ℝ] E) (k j : ℕ) :
    featureTransitionFunctional v Ahat k j =
      (innerSL ℝ v).comp (closedLoopTransition Ahat k j) := by rfl

@[simp, grind =]
lemma featureTransitionFunctional_apply (v : E) (Ahat : ℕ → E →L[ℝ] E) (k j : ℕ) (x : E) :
    featureTransitionFunctional v Ahat k j x = ⟪v, closedLoopTransition Ahat k j x⟫ := by rfl

/-- When the nominal state $\bar{z}_k$ satisfies the LFS setpoint alignment
$v_k^\top \bar{z}_k = \beta_k^*$, $\epsilon_k = v_k^\top \delta z_k$ (Appendix A, proof of
Corollary A.3, lines 1005–1011). -/
theorem featureTrackingError_eq_inner_stateDeviation (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (z₀ : E) (k : ℕ) {v : E} {βStar : ℝ}
    (hnom : featureStrength v (zBar k) = βStar) :
    featureTrackingError v βStar (closedLoopTrackingRollout ϕ zBar K z₀ k) =
      ⟪v, stateDeviation ϕ zBar K z₀ k⟫ := by
  rw [featureTrackingError_def, stateDeviation_def, inner_sub_right, ← hnom, featureStrength_def]

/-- **Unrolled feature strength tracking error formula** (Appendix A, proof of Corollary A.3, line
1016): under $v_k^\top \bar{z}_k = \beta_k^*$,
$\epsilon_k = v_k^\top \hat{\Phi}_{k,0} \delta z_0 + \sum_{i=0}^{k-1} v_k^\top \hat{\Phi}_{k,i+1}
(r_i(\delta z_i) - \varepsilon_i)$. -/
theorem featureTrackingError_eq_unrolled (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (z₀ : E) (k : ℕ) {v : E} {βStar : ℝ}
    (hnom : featureStrength v (zBar k) = βStar) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := stateDeviation ϕ zBar K z₀
    featureTrackingError v βStar (closedLoopTrackingRollout ϕ zBar K z₀ k) =
      featureTransitionFunctional v Ahat k 0 (δz 0) +
        ∑ i ∈ Finset.range k,
          featureTransitionFunctional v Ahat k (i + 1)
            (layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i) := by
  intro Ahat δz
  rw [featureTrackingError_eq_inner_stateDeviation ϕ zBar K z₀ k hnom]
  have hunroll := stateDeviation_eq_unrolled ϕ zBar K z₀ k
  dsimp only at hunroll
  rw [hunroll, inner_add_right, inner_sum]
  rfl

/-- **Corollary 4.3 / A.3 (First feature strength tracking bound, repaired Eq. (16a) / (25a))**:
under $v_k^\top \bar{z}_k = \beta_k^*$,
$|\epsilon_k| \le |v_k^\top \hat{\Phi}_{k,0} \delta z_0| + \sum_{i=0}^{k-1}
\|v_k^\top \hat{\Phi}_{k,i+1}\| \|r_i(\delta z_i) - \varepsilon_i\|$. -/
theorem abs_featureTrackingError_le_sum_sub (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (z₀ : E) (k : ℕ) {v : E} {βStar : ℝ}
    (hnom : featureStrength v (zBar k) = βStar) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := stateDeviation ϕ zBar K z₀
    |featureTrackingError v βStar (closedLoopTrackingRollout ϕ zBar K z₀ k)| ≤
      |featureTransitionFunctional v Ahat k 0 (δz 0)| +
        ∑ i ∈ Finset.range k,
          ‖featureTransitionFunctional v Ahat k (i + 1)‖ *
            ‖layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i‖ := by
  intro Ahat δz
  rw [featureTrackingError_eq_unrolled ϕ zBar K z₀ k hnom]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa only [Real.norm_eq_abs] using
    (featureTransitionFunctional v Ahat k (i + 1)).le_opNorm
      (layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i)

/-- **Corollary 4.3 / A.3 (Feature Strength Tracking Error Bound, repaired Eq. (16b) / (25b))**:
under $v_k^\top
\bar{z}_k = \beta_k^*$ and $\|r_i(\delta z_i)\| \le \frac{1}{2} L_i \|\delta z_i\|^2$ for
$i < k$,
$|\epsilon_k| \le |v_k^\top \hat{\Phi}_{k,0} \delta z_0| + \sum_{i=0}^{k-1}
\|v_k^\top \hat{\Phi}_{k,i+1}\| (\|\varepsilon_i\| + \frac{L_i}{2} \|\delta z_i\|^2)$. -/
theorem abs_featureTrackingError_le_quadratic_bound (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (L : ℕ → ℝ) (z₀ : E) {k : ℕ} {v : E} {βStar : ℝ}
    (hnom : featureStrength v (zBar k) = βStar)
    (hrem : ∀ i < k,
      ‖layerRemainder (ϕ i) (zBar i) (stateDeviation ϕ zBar K z₀ i)‖ ≤
        L i / 2 * ‖stateDeviation ϕ zBar K z₀ i‖ ^ 2) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := stateDeviation ϕ zBar K z₀
    |featureTrackingError v βStar (closedLoopTrackingRollout ϕ zBar K z₀ k)| ≤
      |featureTransitionFunctional v Ahat k 0 (δz 0)| +
        ∑ i ∈ Finset.range k,
          ‖featureTransitionFunctional v Ahat k (i + 1)‖ *
            (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2) := by
  intro Ahat δz
  refine (abs_featureTrackingError_le_sum_sub ϕ zBar K z₀ k hnom).trans (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (norm_layerRemainder_sub_controlResidual_le (ϕ i) (zBar i) (δz i)
      (controlResidual ϕ zBar i) (hrem i (Finset.mem_range.mp hi))) (norm_nonneg _)

/-- **$C^2$-derived Corollary 4.3**: on a proper real
inner-product space $E$, assuming only $\phi_i \in C^2(E, E)$ for $i < k$ and nominal setpoint
alignment $v_k^\top \bar{z}_k = \beta_k^*$, there exist neighborhoods $U_i \in \mathcal{N}(0)$ and
constants $L_i \ge 0$ such that the feature-strength tracking error bound holds whenever
$\delta z_i \in U_i$ for $i < k$. -/
theorem abs_featureTrackingError_le_of_contDiff_nhds [ProperSpace E]
    (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) {k : ℕ} {v : E} {βStar : ℝ}
    (hnom : featureStrength v (zBar k) = βStar)
    (hϕ : ∀ i < k, ContDiff ℝ 2 (ϕ i)) :
    ∃ (U : ℕ → Set E) (L : ℕ → ℝ),
      (∀ i < k, U i ∈ nhds (0 : E)) ∧
      (∀ i < k, 0 ≤ L i) ∧
      ∀ z₀ : E,
        let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
        let δz := stateDeviation ϕ zBar K z₀
        (∀ i < k, δz i ∈ U i) →
          |featureTrackingError v βStar (closedLoopTrackingRollout ϕ zBar K z₀ k)| ≤
            |featureTransitionFunctional v Ahat k 0 (δz 0)| +
              ∑ i ∈ Finset.range k,
                ‖featureTransitionFunctional v Ahat k (i + 1)‖ *
                  (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2) := by
  obtain ⟨U, L, hU, hL, hbd⟩ := exists_finset_nhds_quadratic_layerRemainder_bound
    ϕ zBar (Finset.range k) fun i hi ↦ hϕ i (Finset.mem_range.mp hi)
  exact ⟨U, L, fun i hi ↦ hU i (Finset.mem_range.mpr hi),
    fun i hi ↦ hL i (Finset.mem_range.mpr hi), fun z₀ hmem ↦
      abs_featureTrackingError_le_quadratic_bound ϕ zBar K L z₀ hnom
        fun i hi ↦ hbd i (Finset.mem_range.mpr hi) _ (hmem i hi)⟩

/-- **General feature strength tracking error bound without nominal setpoint alignment**: for any
nominal trajectory $\bar{z}_k$ (not necessarily satisfying $v_k^\top \bar{z}_k = \beta_k^*$),
$|\epsilon_k| \le |v_k^\top \bar{z}_k - \beta_k^*| + |v_k^\top \hat{\Phi}_{k,0} \delta z_0| +
\sum_{i=0}^{k-1} \|v_k^\top \hat{\Phi}_{k,i+1}\|
(\|\varepsilon_i\| + \frac{L_i}{2} \|\delta z_i\|^2)$. -/
theorem abs_featureTrackingError_le_general (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (L : ℕ → ℝ) (z₀ : E) {k : ℕ} (v : E) (βStar : ℝ)
    (hrem : ∀ i < k,
      ‖layerRemainder (ϕ i) (zBar i) (stateDeviation ϕ zBar K z₀ i)‖ ≤
        L i / 2 * ‖stateDeviation ϕ zBar K z₀ i‖ ^ 2) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let δz := stateDeviation ϕ zBar K z₀
    |featureTrackingError v βStar (closedLoopTrackingRollout ϕ zBar K z₀ k)| ≤
      |featureStrength v (zBar k) - βStar| +
        (|featureTransitionFunctional v Ahat k 0 (δz 0)| +
          ∑ i ∈ Finset.range k,
            ‖featureTransitionFunctional v Ahat k (i + 1)‖ *
              (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2)) := by
  intro Ahat δz
  have hsplit :
      featureTrackingError v βStar (closedLoopTrackingRollout ϕ zBar K z₀ k) =
        (featureStrength v (zBar k) - βStar) +
          featureTrackingError v (featureStrength v (zBar k))
            (closedLoopTrackingRollout ϕ zBar K z₀ k) := by
    simp only [featureTrackingError_def, featureStrength_def]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    (abs_featureTrackingError_le_quadratic_bound ϕ zBar K L z₀ rfl hrem))

/-- **1-indexed Corollary 4.3 / A.3 (Repaired Eq. (16a) / (25a))**: for $k \ge 1$ with
$\Delta_1^v = |v_k^\top \hat{\Phi}_{k,1} \delta z_1|$ and $v_k^\top \bar{z}_k = \beta_k^*$,
$|\epsilon_k| \le \Delta_1^v + \sum_{i=1}^{k-1} \|v_k^\top \hat{\Phi}_{k,i+1}\|
\|r_i(\delta z_i) - \varepsilon_i\|$. -/
theorem abs_featureTrackingError_oneIndexed_le_sum_sub (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (z₁ : E) {k : ℕ} (hk : 1 ≤ k) {v : E} {βStar : ℝ}
    (hnom : featureStrength v (zBar k) = βStar) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let z := fun j ↦ closedLoopTrackingRollout (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
      (fun m ↦ K (m + 1)) z₁ (j - 1)
    let δz := fun j ↦ stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
      (fun m ↦ K (m + 1)) z₁ (j - 1)
    |featureTrackingError v βStar (z k)| ≤
      |featureTransitionFunctional v Ahat k 1 (δz 1)| +
        ∑ i ∈ Finset.Ico 1 k,
          ‖featureTransitionFunctional v Ahat k (i + 1)‖ *
            ‖layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i‖ := by
  intro Ahat z δz
  have herr : featureTrackingError v βStar (z k) = ⟪v, δz k⟫ := by
    dsimp only [z, δz]
    have hzk : zBar (k - 1 + 1) = zBar k := congrArg zBar (Nat.sub_add_cancel hk)
    exact featureTrackingError_eq_inner_stateDeviation (fun m ↦ ϕ (m + 1))
      (fun m ↦ zBar (m + 1)) (fun m ↦ K (m + 1)) z₁ (k - 1) (hzk.symm ▸ hnom)
  have hunroll := stateDeviation_oneIndexed_eq_unrolled ϕ zBar K z₁ hk
  dsimp only at hunroll
  change |featureTrackingError v βStar (z k)| ≤ _
  rw [herr]
  dsimp only [δz, Ahat]
  rw [hunroll, inner_add_right, inner_sum]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa only [Real.norm_eq_abs, featureTransitionFunctional_apply] using
    (featureTransitionFunctional v Ahat k (i + 1)).le_opNorm
      (layerRemainder (ϕ i) (zBar i) (δz i) - controlResidual ϕ zBar i)

/-- **1-indexed Corollary 4.3 / A.3 (Repaired Eq. (16b) / (25b))**: for $k \ge 1$ with
$\Delta_1^v = |v_k^\top \hat{\Phi}_{k,1} \delta z_1|$ and $v_k^\top \bar{z}_k = \beta_k^*$,
$|\epsilon_k| \le \Delta_1^v + \sum_{i=1}^{k-1} \|v_k^\top \hat{\Phi}_{k,i+1}\|
(\|\varepsilon_i\| + \frac{L_i}{2} \|\delta z_i\|^2)$. -/
theorem abs_featureTrackingError_oneIndexed_le_quadratic_bound (ϕ : ℕ → E → E) (zBar : ℕ → E)
    (K : ℕ → E →L[ℝ] E) (L : ℕ → ℝ) (z₁ : E) {k : ℕ} (hk : 1 ≤ k) {v : E} {βStar : ℝ}
    (hnom : featureStrength v (zBar k) = βStar)
    (hrem : ∀ i ∈ Finset.Ico 1 k,
      let δz := stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
        (fun m ↦ K (m + 1)) z₁ (i - 1)
      ‖layerRemainder (ϕ i) (zBar i) δz‖ ≤ L i / 2 * ‖δz‖ ^ 2) :
    let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
    let z := fun j ↦ closedLoopTrackingRollout (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
      (fun m ↦ K (m + 1)) z₁ (j - 1)
    let δz := fun j ↦ stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
      (fun m ↦ K (m + 1)) z₁ (j - 1)
    |featureTrackingError v βStar (z k)| ≤
      |featureTransitionFunctional v Ahat k 1 (δz 1)| +
        ∑ i ∈ Finset.Ico 1 k,
          ‖featureTransitionFunctional v Ahat k (i + 1)‖ *
            (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2) := by
  intro Ahat z δz
  refine (abs_featureTrackingError_oneIndexed_le_sum_sub ϕ zBar K z₁ hk hnom).trans
    (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    (norm_layerRemainder_sub_controlResidual_le (ϕ i) (zBar i) (δz i)
      (controlResidual ϕ zBar i) (hrem i hi)) (norm_nonneg _)

/-- **1-indexed $C^2$-derived Corollary 4.3**: on a proper real
inner-product space $E$, assuming $\phi_i \in C^2(E, E)$ for $1 \le i < k$ and nominal setpoint
alignment $v_k^\top \bar{z}_k = \beta_k^*$, there exist neighborhoods $U_i \in \mathcal{N}(0)$ and
constants $L_i \ge 0$ such that the 1-indexed feature-strength tracking error bound holds whenever
$\delta z_i \in U_i$ for $1 \le i < k$. -/
theorem abs_featureTrackingError_oneIndexed_le_of_contDiff_nhds [ProperSpace E]
    (ϕ : ℕ → E → E) (zBar : ℕ → E) (K : ℕ → E →L[ℝ] E) {k : ℕ} (hk : 1 ≤ k)
    {v : E} {βStar : ℝ} (hnom : featureStrength v (zBar k) = βStar)
    (hϕ : ∀ i ∈ Finset.Ico 1 k, ContDiff ℝ 2 (ϕ i)) :
    ∃ (U : ℕ → Set E) (L : ℕ → ℝ),
      (∀ i ∈ Finset.Ico 1 k, U i ∈ nhds (0 : E)) ∧
      (∀ i ∈ Finset.Ico 1 k, 0 ≤ L i) ∧
      ∀ z₁ : E,
        let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
        let δz := fun j ↦ stateDeviation (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
          (fun m ↦ K (m + 1)) z₁ (j - 1)
        (∀ i ∈ Finset.Ico 1 k, δz i ∈ U i) →
          |featureTrackingError v βStar
            (closedLoopTrackingRollout (fun m ↦ ϕ (m + 1)) (fun m ↦ zBar (m + 1))
              (fun m ↦ K (m + 1)) z₁ (k - 1))| ≤
            |featureTransitionFunctional v Ahat k 1 (δz 1)| +
              ∑ i ∈ Finset.Ico 1 k,
                ‖featureTransitionFunctional v Ahat k (i + 1)‖ *
                  (‖controlResidual ϕ zBar i‖ + L i / 2 * ‖δz i‖ ^ 2) := by
  obtain ⟨U, L, hU, hL, hbd⟩ :=
    exists_finset_nhds_quadratic_layerRemainder_bound ϕ zBar (Finset.Ico 1 k) hϕ
  exact ⟨U, L, hU, hL, fun z₁ hmem ↦
    abs_featureTrackingError_oneIndexed_le_quadratic_bound ϕ zBar K L z₁ hk hnom
      fun i hi ↦ hbd i hi _ (hmem i hi)⟩

end FeatureStrengthTracking

/-! ### 4. Riccati-coupled `transformerBlock` counterexamples (`README.md#formalization-notes`) -/

section ErrataCounterexamples

private noncomputable def ceBlock (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  transformerBlock id id (fun x ↦ ((1 / 4 : ℝ) * (x 0) ^ 2) • e₀) z

private lemma ceBlock_apply (z : EuclideanSpace ℝ (Fin 2)) :
    ceBlock z = (2 : ℝ) • z + ((z 0) ^ 2) • EuclideanSpace.single 0 (1 : ℝ) := by
  rw [ceBlock, transformerBlock_def, attnResidual_def]
  dsimp only [id_eq]
  rw [← two_smul ℝ z]
  have h0 : ((2 : ℝ) • z) 0 = 2 * z 0 := by simp [PiLp.smul_apply]
  rw [h0]
  congr 1
  rw [show (1 / 4 : ℝ) * (2 * z 0) ^ 2 = (z 0) ^ 2 by ring]

private lemma contDiff_ceBlock : ContDiff ℝ 2 ceBlock := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have heq : ceBlock = fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) z +
        (π₀ z ^ 2) • e₀ := by
    ext z i
    rw [ceBlock_apply]
    rfl
  rw [heq]
  exact (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff).add
    ((π₀.contDiff.pow 2).smul contDiff_const)

private lemma hasFDerivAt_ceBlock (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceBlock
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        ((2 * z 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).smulRight
          (EuclideanSpace.single 0 (1 : ℝ))) z := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have heq : ceBlock = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (2 : ℝ) • x + (π₀ x ^ 2) • e₀ := by
    ext x i
    rw [ceBlock_apply]
    rfl
  rw [heq]
  have hpow : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ π₀ x ^ 2) ((2 * z 0) • π₀) z := by
    have h := π₀.hasFDerivAt.pow 2 (x := z)
    simpa [π₀] using h
  exact ((hasFDerivAt_id z).const_smul (2 : ℝ)).add (hpow.smul_const e₀)

private lemma hasFDerivAt_ceBlock_zero :
    HasFDerivAt ceBlock ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
  simpa using hasFDerivAt_ceBlock 0

private lemma layerRemainder_ceBlock (zBar δz : EuclideanSpace ℝ (Fin 2)) :
    layerRemainder ceBlock zBar δz = ((δz 0) ^ 2) • EuclideanSpace.single 0 (1 : ℝ) := by
  rw [layerRemainder_def, (hasFDerivAt_ceBlock zBar).fderiv, ceBlock_apply, ceBlock_apply]
  ext i
  fin_cases i
  · simp [PiLp.add_apply, PiLp.smul_apply]
    ring
  · simp [PiLp.add_apply, PiLp.smul_apply]

private lemma norm_layerRemainder_ceBlock_le (zBar δz : EuclideanSpace ℝ (Fin 2)) :
    ‖layerRemainder ceBlock zBar δz‖ ≤ (2 : ℝ) / 2 * ‖δz‖ ^ 2 := by
  have he₀ : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  rw [layerRemainder_ceBlock, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_sq]
  have h0 := PiLp.norm_apply_le δz 0
  rw [Real.norm_eq_abs] at h0
  nlinarith [sq_abs (δz 0), abs_nonneg (δz 0), norm_nonneg δz]

private lemma linearizedLayerMatrix_ceBlock_zero
    (zBar : ℕ → EuclideanSpace ℝ (Fin 2)) (hz0 : zBar 0 = 0) :
    linearizedLayerMatrix (fun _ ↦ ceBlock) zBar 0 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [linearizedLayerMatrix_def, hz0, hasFDerivAt_ceBlock_zero.fderiv]
  apply Matrix.toEuclideanLin.symm_apply_eq.mpr
  ext z i
  simp [Matrix.toEuclideanLin]

private lemma inv_two_smul_one :
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  norm_num

private lemma alqrRiccatiGain_ceBlock_zero
    (zBar : ℕ → EuclideanSpace ℝ (Fin 2)) (hz0 : zBar 0 = 0) :
    alqrRiccatiGain (fun _ ↦ ceBlock) zBar (fun _ ↦ 1) (fun _ ↦ 1) 1 0 = 1 := by
  rw [alqrRiccatiGain_def, ltvGain_def, ltvGamma_def, ltvRiccatiMatrix_self,
    linearizedLayerMatrix_ceBlock_zero zBar hz0, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, show (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from (two_smul ℝ _).symm,
    inv_two_smul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  norm_num

/-- **Counterexample to the `+ \varepsilon_i` sign in Eq. (15a)/(23a) of Theorem 4.2 / A.2 and
Eq. (16a)/(25a) of Corollary 4.3 / A.3**: on `EuclideanSpace ℝ (Fin 2)`, taking the nonlinear
pre-norm transformer block $\phi_k(z) = \mathrm{transformerBlock}(\mathrm{id}, \mathrm{id},
x \mapsto \frac{1}{4} x_0^2 e_0) = 2z + z_0^2 e_0$ ($\in C^2$), nominal states $\bar{z}_0 = 0$,
$\bar{z}_1 = -e_0$ ($\varepsilon_0 = -e_0$), Riccati gain
$K_0 = \mathrm{alqrRiccatiGain}(\phi, \bar{z}, I, I, 1, 0) = I \neq 0$ (so $\hat{A}_0 = 2I - I =
I \neq 0$), $L_0 = 2$ (globally), $v = e_0$, $\beta_1^* = v^\top \bar{z}_1 = -1$, and $z_0 = e_0$:
all hypotheses hold, $r_0(\delta z_0) + \varepsilon_0 = e_0 + (-e_0) = 0$, so the literal
`+ \varepsilon_i` bounds evaluate to $\Delta_1 = 1$ and $\Delta_1^v = 1$, whereas
$\|\delta z_1\| = 3 > 1$ and $|\epsilon_1| = 3 > 1$. -/
theorem counterexample_tracking_bound_plus_sign :
    ∃ (ϕ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (zBar : ℕ → EuclideanSpace ℝ (Fin 2))
      (K : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (L : ℕ → ℝ) (z₀ v : EuclideanSpace ℝ (Fin 2)) (βStar : ℝ),
      (∀ k, ContDiff ℝ 2 (ϕ k)) ∧
      K 0 ≠ 0 ∧
      closedLoopOperator (fderiv ℝ (ϕ 0) (zBar 0)) (K 0) ≠ 0 ∧
      (∀ k, 0 ≤ L k) ∧
      (∀ k δz, ‖layerRemainder (ϕ k) (zBar k) δz‖ ≤ L k / 2 * ‖δz‖ ^ 2) ∧
      ‖v‖ = 1 ∧
      featureStrength v (zBar 1) = βStar ∧
      (let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
       let δz := stateDeviation ϕ zBar K z₀
       ¬ (‖δz 1‖ ≤
            ‖closedLoopTransition Ahat 1 0‖ * ‖δz 0‖ +
              ∑ i ∈ Finset.range 1,
                ‖closedLoopTransition Ahat 1 (i + 1)‖ *
                  ‖layerRemainder (ϕ i) (zBar i) (δz i) + controlResidual ϕ zBar i‖) ∧
       ¬ (|featureTrackingError v βStar (closedLoopTrackingRollout ϕ zBar K z₀ 1)| ≤
            |featureTransitionFunctional v Ahat 1 0 (δz 0)| +
              ∑ i ∈ Finset.range 1,
                ‖featureTransitionFunctional v Ahat 1 (i + 1)‖ *
                  ‖layerRemainder (ϕ i) (zBar i) (δz i) + controlResidual ϕ zBar i‖)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let ϕ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ ceBlock
  let zBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then 0 else -e₀
  let Kmat := alqrRiccatiGain ϕ zBar (fun _ ↦ 1) (fun _ ↦ 1) 1
  let K : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ (Matrix.toEuclideanLin (Kmat k)).toContinuousLinearMap
  have hK0_mat : Kmat 0 = 1 := alqrRiccatiGain_ceBlock_zero zBar rfl
  have hK0 : K 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext z i
    simp [K, hK0_mat]
  have hA0 : fderiv ℝ (ϕ 0) (zBar 0) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    change fderiv ℝ ceBlock 0 = _
    exact hasFDerivAt_ceBlock_zero.fderiv
  have hAhat0 : closedLoopOperator (fderiv ℝ (ϕ 0) (zBar 0)) (K 0) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [closedLoopOperator_def, hA0, hK0, two_smul, add_sub_cancel_right]
  have hK0_ne : K 0 ≠ 0 := by
    intro h
    have h1 := congrArg (fun f ↦ f e₀) h
    simp [hK0, e₀] at h1
  have hAhat0_ne : closedLoopOperator (fderiv ℝ (ϕ 0) (zBar 0)) (K 0) ≠ 0 := by
    intro h
    have h1 := congrArg (fun f ↦ f e₀) h
    simp [hAhat0, e₀] at h1
  refine ⟨ϕ, zBar, K, fun _ ↦ 2, e₀, e₀, -1, fun _ ↦ contDiff_ceBlock, hK0_ne, hAhat0_ne,
    fun _ ↦ by norm_num, fun k δz ↦ norm_layerRemainder_ceBlock_le (zBar k) δz, he₀_norm, ?_, ?_⟩
  · rw [featureStrength_def]
    have hz1 : zBar 1 = -e₀ := rfl
    rw [hz1, inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  · have hδz0 : stateDeviation ϕ zBar K e₀ 0 = e₀ := by
      simp [stateDeviation, zBar]
    have hrem0 : layerRemainder (ϕ 0) (zBar 0) e₀ = e₀ := by
      change layerRemainder ceBlock 0 e₀ = e₀
      rw [layerRemainder_ceBlock]
      simp [e₀]
    have hres0 : controlResidual ϕ zBar 0 = -e₀ := by
      rw [controlResidual_def]
      change zBar 1 - ceBlock (zBar 0) = -e₀
      have hz0 : zBar 0 = 0 := rfl
      have hz1 : zBar 1 = -e₀ := rfl
      rw [hz0, hz1, ceBlock_apply]
      simp [e₀]
    have hδz1 : stateDeviation ϕ zBar K e₀ 1 = (3 : ℝ) • e₀ := by
      rw [stateDeviation_succ_eq ϕ zBar K e₀ 0, hδz0, hrem0, hres0, hAhat0]
      simp only [ContinuousLinearMap.id_apply, sub_neg_eq_add]
      module
    have hnorm_δz1 : ‖stateDeviation ϕ zBar K e₀ 1‖ = 3 := by
      rw [hδz1, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      norm_num
    have hΦ10 : closedLoopTransition
        (fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)) 1 0 =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [closedLoopTransition_succ_self, hAhat0]
    have hcancel :
        layerRemainder (ϕ 0) (zBar 0) (stateDeviation ϕ zBar K e₀ 0) +
          controlResidual ϕ zBar 0 = 0 := by
      rw [hδz0, hrem0, hres0, add_neg_cancel]
    have herr1 : featureTrackingError e₀ (-1) (closedLoopTrackingRollout ϕ zBar K e₀ 1) = 3 := by
      have hnom1 : featureStrength e₀ (zBar 1) = -1 := by
        rw [featureStrength_def]
        have hz1 : zBar 1 = -e₀ := rfl
        rw [hz1, inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm]
        norm_num
      rw [featureTrackingError_eq_inner_stateDeviation ϕ zBar K e₀ 1 hnom1, hδz1,
        inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_one, hcancel, norm_zero, mul_zero, add_zero, hnorm_δz1, hΦ10, hδz0,
        he₀_norm, mul_one, ContinuousLinearMap.norm_id]
      norm_num
    · rw [Finset.sum_range_one, hcancel, norm_zero, mul_zero, add_zero, herr1,
        featureTransitionFunctional_apply, hΦ10, ContinuousLinearMap.id_apply, hδz0,
        real_inner_self_eq_norm_sq, he₀_norm]
      norm_num

/-- **Counterexample to the outer-index typo $\|\varepsilon_k\|$ in Eq. (16b)/(25b) of Corollary
4.3 / A.3 and to omitting the LFS nominal alignment hypothesis $v_k^\top \bar{z}_k = \beta_k^*$**:
on `EuclideanSpace ℝ (Fin 2)` using `ceBlock` and nontrivial Riccati feedback `alqrRiccatiGain`
(so $K_0 = I \neq 0$, $\hat{A}_0 = I \neq 0$), taking $\bar{z}_0 = 0$, $\bar{z}_1 = -e_0$,
$\bar{z}_2 = \phi_1(-e_0)$ (so $\varepsilon_0 = -e_0$ while $\varepsilon_1 = 0$), $z_0 = 0$,
$v = e_0$, and $\beta_1^* = -1$:
1. The literal outer-index bound with $\|\varepsilon_1\| = 0$ evaluates to $0$, whereas
   $|\epsilon_1| = |v^\top z_1 - (-1)| = 1 > 0$.
2. For nominal $\bar{z}' \equiv 0$, $z_0' = 0$, and unaligned setpoint $\beta_1^* = 1 \neq 0 =
   v^\top \bar{z}'_1$, the aligned formula evaluates to $0$ while $|\epsilon_1| = 1 > 0$. -/
theorem counterexample_feature_tracking_outer_index_and_nominal :
    ∃ (ϕ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (zBar : ℕ → EuclideanSpace ℝ (Fin 2))
      (K : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (L : ℕ → ℝ) (z₀ v : EuclideanSpace ℝ (Fin 2)),
      (∀ k, ContDiff ℝ 2 (ϕ k)) ∧
      K 0 ≠ 0 ∧
      closedLoopOperator (fderiv ℝ (ϕ 0) (zBar 0)) (K 0) ≠ 0 ∧
      (∀ k, 0 ≤ L k) ∧
      (∀ k δz, ‖layerRemainder (ϕ k) (zBar k) δz‖ ≤ L k / 2 * ‖δz‖ ^ 2) ∧
      ‖v‖ = 1 ∧
      featureStrength v (zBar 1) = -1 ∧
      (let Ahat := fun i ↦ closedLoopOperator (fderiv ℝ (ϕ i) (zBar i)) (K i)
       let δz := stateDeviation ϕ zBar K z₀
       ¬ (|featureTrackingError v (-1) (closedLoopTrackingRollout ϕ zBar K z₀ 1)| ≤
            |featureTransitionFunctional v Ahat 1 0 (δz 0)| +
              ∑ i ∈ Finset.range 1,
                ‖featureTransitionFunctional v Ahat 1 (i + 1)‖ *
                  (‖controlResidual ϕ zBar 1‖ + L i / 2 * ‖δz i‖ ^ 2)) ∧
       ¬ (|featureTrackingError v 1 (closedLoopTrackingRollout ϕ (fun _ ↦ 0) K 0 1)| ≤
            |featureTransitionFunctional v (fun i ↦
                closedLoopOperator (fderiv ℝ (ϕ i) 0) (K i)) 1 0
                (stateDeviation ϕ (fun _ ↦ 0) K 0 0)| +
              ∑ i ∈ Finset.range 1,
                ‖featureTransitionFunctional v (fun i ↦
                    closedLoopOperator (fderiv ℝ (ϕ i) 0) (K i)) 1 (i + 1)‖ *
                  (‖controlResidual ϕ (fun _ ↦ 0) i‖ +
                    L i / 2 * ‖stateDeviation ϕ (fun _ ↦ 0) K 0 i‖ ^ 2))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let ϕ : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ ceBlock
  let zBar : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if k = 0 then 0 else if k = 1 then -e₀ else ceBlock (-e₀)
  let Kmat := alqrRiccatiGain ϕ zBar (fun _ ↦ 1) (fun _ ↦ 1) 1
  let K : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ (Matrix.toEuclideanLin (Kmat k)).toContinuousLinearMap
  have hK0_mat : Kmat 0 = 1 := alqrRiccatiGain_ceBlock_zero zBar rfl
  have hK0 : K 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext z i
    simp [K, hK0_mat]
  have hA0 : fderiv ℝ (ϕ 0) (zBar 0) =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    change fderiv ℝ ceBlock 0 = _
    exact hasFDerivAt_ceBlock_zero.fderiv
  have hAhat0 : closedLoopOperator (fderiv ℝ (ϕ 0) (zBar 0)) (K 0) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [closedLoopOperator_def, hA0, hK0, two_smul, add_sub_cancel_right]
  have hK0_ne : K 0 ≠ 0 := by
    intro h
    have h1 := congrArg (fun f ↦ f e₀) h
    simp [hK0, e₀] at h1
  have hAhat0_ne : closedLoopOperator (fderiv ℝ (ϕ 0) (zBar 0)) (K 0) ≠ 0 := by
    intro h
    have h1 := congrArg (fun f ↦ f e₀) h
    simp [hAhat0, e₀] at h1
  refine ⟨ϕ, zBar, K, fun _ ↦ 2, 0, e₀, fun _ ↦ contDiff_ceBlock, hK0_ne, hAhat0_ne,
    fun _ ↦ by norm_num, fun k δz ↦ norm_layerRemainder_ceBlock_le (zBar k) δz, he₀_norm, ?_, ?_⟩
  · rw [featureStrength_def]
    have hz1 : zBar 1 = -e₀ := rfl
    rw [hz1, inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  · have hce0 : ceBlock 0 = 0 := by
      rw [ceBlock_apply]
      simp
    have hδz0 : stateDeviation ϕ zBar K 0 0 = 0 := by
      simp [stateDeviation, zBar]
    have hroll1 : closedLoopTrackingRollout ϕ zBar K 0 1 = 0 := by
      rw [closedLoopTrackingRollout_succ, closedLoopTrackingRollout_zero]
      have hz0 : zBar 0 = 0 := rfl
      rw [hz0, sub_zero, map_zero, sub_zero]
      exact hce0
    have hroll0 : closedLoopTrackingRollout ϕ (fun _ ↦ 0) K 0 1 = 0 := by
      rw [closedLoopTrackingRollout_succ, closedLoopTrackingRollout_zero, sub_zero, map_zero,
        sub_zero]
      exact hce0
    have hε1 : controlResidual ϕ zBar 1 = 0 := by
      rw [controlResidual_def]
      have hz1 : zBar 1 = -e₀ := rfl
      have hz2 : zBar 2 = ceBlock (-e₀) := rfl
      rw [hz1, hz2, sub_self]
    have herr_aligned :
        featureTrackingError e₀ (-1) (closedLoopTrackingRollout ϕ zBar K 0 1) = 1 := by
      rw [hroll1, featureTrackingError_def, inner_zero_right, zero_sub, neg_neg]
    have herr_unaligned :
        featureTrackingError e₀ 1 (closedLoopTrackingRollout ϕ (fun _ ↦ 0) K 0 1) = -1 := by
      rw [hroll0, featureTrackingError_def, inner_zero_right, zero_sub]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_one, herr_aligned, hδz0, map_zero, abs_zero, hε1, norm_zero]
      norm_num
    · rw [Finset.sum_range_one, herr_unaligned]
      have hdev0 : stateDeviation ϕ (fun _ ↦ 0) K 0 0 = 0 := by simp [stateDeviation]
      have hres0 : controlResidual ϕ (fun _ ↦ 0) 0 = 0 := by
        rw [controlResidual_def]
        simp [ϕ, hce0]
      rw [hdev0, map_zero, abs_zero, hres0, norm_zero]
      norm_num

end ErrataCounterexamples

end Papers.arxiv_2604_19018
