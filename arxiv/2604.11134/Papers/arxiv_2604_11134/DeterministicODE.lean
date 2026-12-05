module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_11134.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.BernoulliVerhulst
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic ODE Flow, Trapping Annulus, and Polar Lift

Forward well-posedness, radial barrier bounds, trapping annulus invariance and attraction,
polar coordinate lift, angular velocity equation `(2.5)`, and Lipschitz dependence on initial
conditions for the deterministic gradient descent-ascent ODE system `(2.1)` in
Jean-Christophe Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the mean-field
Langevin descent-ascent flow* (`arXiv:2604.11134`,
`wasserstein_gda.tex`, Section 2).

## Main declarations

- `IsForwardDetTrajectory`: forward-in-time solution predicate on $[0, \infty)$ for `(2.1)`.
- `existsUnique_forwardDetTrajectory`, `detTrajectory`: global forward existence, uniqueness,
  semigroup flow property, and $\pi/2$-rotation equivariance.
- `hasDerivWithinAt_norm_sq_det`, `norm_sq_deriv_bounds`: radial differential identity `(2.4)`
  and upper/lower radial comparison bounds.
- `detTrajectory_eq_zero_iff`, `detTrajectory_mem_annulus_of_mem`,
  `eventually_detTrajectory_norm_sq_bounds`: non-vanishing of nontrivial trajectories, forward
  invariance of $\mathcal{A} = \{3 \le m^2 + n^2 \le 6\}$, and asymptotic attraction to
  $[3 - \eta, 6 + \eta]$.
- `detAngle`, `hasDerivAt_detAngle`, `detTrajectory_eq_polar`, `detAngle_deriv_eq_sin_four`,
  `detAngle_deriv_bounds_of_mem_annulus`: continuous polar angle lift, angular velocity formula
  $\partial_t \theta = \alpha + (r^2 / 12) \sin(4\theta)$ (`(2.5)`), and bounds on $\mathcal{A}$.
- `norm_detTrajectory_sub_le`: Gronwall Lipschitz bound on `detTrajectory` with respect to
  initial conditions.

## Source correspondence

- Equations `(2.1)–(2.5)` and Section 2 radial/angular estimates in
  `wasserstein_gda.tex`.

-/

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2604_11134

public section

/-! ### Forward deterministic trajectories -/

/-- A forward-in-time solution $t \mapsto \gamma(t) \in \mathbb{R}^2$ on $[0, \infty)$ to the
deterministic descent-ascent system $\partial_t \gamma(t) = F_\alpha(\gamma(t))$. -/
def IsForwardDetTrajectory (α : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (driftVec α (γ t)) (Set.Ici 0) t

@[simp]
theorem isForwardDetTrajectory_iff (α : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsForwardDetTrajectory α γ ↔
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt γ (driftVec α (γ t)) (Set.Ici 0) t := Iff.rfl

/-- At strictly positive times `t > 0`, a forward trajectory has an ordinary derivative. -/
theorem IsForwardDetTrajectory.hasDerivAt_of_pos {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsForwardDetTrajectory α γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt γ (driftVec α (γ t)) t :=
  (hγ t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- A forward deterministic trajectory is continuous on `[0, ∞)`. -/
theorem IsForwardDetTrajectory.continuousOn {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsForwardDetTrajectory α γ) : ContinuousOn γ (Set.Ici 0) :=
  fun t ht ↦ (hγ t ht).continuousWithinAt

/-- Nonnegative time-shifts preserve forward deterministic trajectories. -/
theorem IsForwardDetTrajectory.shift {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsForwardDetTrajectory α γ) {s : ℝ} (hs : 0 ≤ s) :
    IsForwardDetTrajectory α (fun t ↦ γ (t + s)) := by
  intro t ht
  have h1 : HasDerivWithinAt (fun u : ℝ ↦ u + s) 1 (Set.Ici 0) t :=
    ((hasDerivAt_id t).add_const s).hasDerivWithinAt
  have hcomp := HasDerivWithinAt.scomp t (hγ (t + s) (add_nonneg ht hs)) h1
    (fun _ hu ↦ add_nonneg hu hs)
  rwa [one_smul] at hcomp

/-- Quarter-turn rotation `rot90` maps forward trajectories to forward trajectories. -/
theorem IsForwardDetTrajectory.rot90_traj {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsForwardDetTrajectory α γ) :
    IsForwardDetTrajectory α (fun t ↦ rot90 (γ t)) := by
  intro t ht
  have hcomp := rot90CLM.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
  convert hcomp using 1
  · ext s
    simp
  · simp [driftVec_rot90]

/-! ### Radial differential identity `(2.4)` and comparison inequalities -/

private lemma hasDerivWithinAt_norm_sq_of_hasDerivWithinAt {α : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (driftVec α (γ t)) s t) :
    HasDerivWithinAt (fun u ↦ ‖γ u‖ ^ 2)
      (2 * ‖γ t‖ ^ 2 - 2 / 3 * (γ t 0 ^ 4 + γ t 1 ^ 4)) s t := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have h0 : HasDerivWithinAt (fun u ↦ γ u 0) (driftVec α (γ t) 0) s t :=
    p0.hasFDerivAt.comp_hasDerivWithinAt t hγ
  have h1 : HasDerivWithinAt (fun u ↦ γ u 1) (driftVec α (γ t) 1) s t :=
    p1.hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hsum := (h0.pow 2).add (h1.pow 2)
  refine (hsum.congr_of_eventuallyEq
    (.of_forall fun u ↦ norm_sq_eq_sum_sq (γ u)) (norm_sq_eq_sum_sq (γ t))).congr_deriv ?_
  simp only [driftVec_apply_zero, driftVec_apply_one, norm_sq_eq_sum_sq]
  ring

/-- Radial squared-norm differential identity:
$\partial_t (r^2) = 2 r^2 - \frac{2}{3}(m^4 + n^4)$ along forward solutions of the flow. -/
theorem hasDerivWithinAt_norm_sq_det {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsForwardDetTrajectory α γ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ ‖γ u‖ ^ 2)
      (2 * ‖γ t‖ ^ 2 - 2 / 3 * (γ t 0 ^ 4 + γ t 1 ^ 4)) (Set.Ici 0) t :=
  hasDerivWithinAt_norm_sq_of_hasDerivWithinAt (hγ t ht)

/-- Pointwise radial squared-norm derivative at strictly positive times `t > 0`. -/
theorem hasDerivAt_norm_sq_det_of_pos {α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsForwardDetTrajectory α γ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ ‖γ u‖ ^ 2)
      (2 * ‖γ t‖ ^ 2 - 2 / 3 * (γ t 0 ^ 4 + γ t 1 ^ 4)) t :=
  (hasDerivWithinAt_norm_sq_det hγ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Radial comparison inequalities:
$2 r^2 (1 - r^2 / 3) \le 2 r^2 - \frac{2}{3}(m^4 + n^4) \le r^2 (2 - r^2 / 3)$. -/
theorem norm_sq_deriv_bounds (p : EuclideanSpace ℝ (Fin 2)) :
    2 * ‖p‖ ^ 2 * (1 - ‖p‖ ^ 2 / 3) ≤
        2 * ‖p‖ ^ 2 - 2 / 3 * (p 0 ^ 4 + p 1 ^ 4) ∧
      2 * ‖p‖ ^ 2 - 2 / 3 * (p 0 ^ 4 + p 1 ^ 4) ≤
        ‖p‖ ^ 2 * (2 - ‖p‖ ^ 2 / 3) := by
  rw [norm_sq_eq_sum_sq p]
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p 0 ^ 2 - p 1 ^ 2)]
  · have hid : (p 0 ^ 2 + p 1 ^ 2) * (2 - (p 0 ^ 2 + p 1 ^ 2) / 3) -
        (2 * (p 0 ^ 2 + p 1 ^ 2) - 2 / 3 * (p 0 ^ 4 + p 1 ^ 4)) =
        1 / 3 * (p 0 ^ 2 - p 1 ^ 2) ^ 2 := by ring
    have hsq : 0 ≤ 1 / 3 * (p 0 ^ 2 - p 1 ^ 2) ^ 2 := by positivity
    linarith

/-! ### Global forward existence, uniqueness, and flow properties -/

private lemma contDiff_driftVec (α : ℝ) : ContDiff ℝ 1 (driftVec α) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have h0 : ContDiff ℝ 1 p0 := p0.contDiff
  have h1 : ContDiff ℝ 1 p1 := p1.contDiff
  have hc0 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ -α * p 1 + p 0 - p 0 ^ 3 / 3) :=
    (((contDiff_const.mul h1).add h0).sub ((h0.pow 3).div_const 3))
  have hc1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ α * p 0 + p 1 - p 1 ^ 3 / 3) :=
    (((contDiff_const.mul h0).add h1).sub ((h1.pow 3).div_const 3))
  have hpi : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ (driftVec α p : Fin 2 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using hc0
    · simpa using hc1
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.contDiff.comp hpi

/-- Global forward existence and uniqueness on `[0, ∞)` for the deterministic descent-ascent
ODE system. -/
theorem existsUnique_forwardDetTrajectory (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = p₀ ∧ IsForwardDetTrajectory α γ ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 2),
        δ 0 = p₀ → IsForwardDetTrajectory α δ → Set.EqOn δ γ (Set.Ici 0) := by
  let R : ℝ := max ‖p₀‖ 3
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hR_ge3 : 3 ≤ R := le_max_right _ _
  have hp₀R : ‖p₀‖ ≤ R := le_max_left _ _
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → γ 0 = p₀ →
      (∀ t ∈ Set.Ico 0 T, γ t ∈ Set.univ ∧
        HasDerivWithinAt γ (driftVec α (γ t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, γ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
    intro T γ _ hγ0 hγ
    let y : ℝ → ℝ := fun t ↦ ‖γ t‖ ^ 2
    let y' : ℝ → ℝ := fun t ↦ 2 * ‖γ t‖ ^ 2 - 2 / 3 * (γ t 0 ^ 4 + γ t 1 ^ 4)
    have hy_cont : ContinuousOn y (Set.Ico 0 T) := fun s hs ↦
      (((hγ s hs).2.continuousWithinAt.mono Set.Ico_subset_Ici_self).norm).pow 2
    have hyd : ∀ s ∈ Set.Ico 0 T, HasDerivWithinAt y (y' s) (Set.Ici s) s := fun s hs ↦
      hasDerivWithinAt_norm_sq_of_hasDerivWithinAt
        ((hγ s hs).2.mono (Set.Ici_subset_Ici.mpr hs.1))
    have hy0 : y 0 ≤ R ^ 2 := by
      dsimp [y]
      rw [hγ0]
      exact pow_le_pow_left₀ (norm_nonneg p₀) hp₀R 2
    have hdec : ∀ s ∈ Set.Ico 0 T, R ^ 2 < y s → y' s ≤ 0 := by
      intro s _ hgt
      have h6 : 6 < y s := by nlinarith
      have hys_nn : 0 ≤ y s := sq_nonneg _
      have hub := (norm_sq_deriv_bounds (γ s)).2
      dsimp [y, y'] at hgt h6 hys_nn ⊢
      nlinarith
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hyd hy0 hdec
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    have hyt := hle t ht
    dsimp [y] at hyt
    nlinarith [norm_nonneg (γ t)]
  obtain ⟨γ, hγ0, hγ_sol, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ (contDiff_driftVec α).contDiffOn (Set.mem_univ p₀)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) (Set.subset_univ _) htrap
  refine ⟨γ, hγ0, fun t ht ↦ (hγ_sol t ht).2.2.hasDerivWithinAt,
    fun δ hδ0 hδ ↦ huniq δ hδ0 fun t ht ↦ ⟨Set.mem_univ _, hδ t ht⟩⟩

/-- The unique global forward trajectory `t ↦ detTrajectory α p₀ t` on `[0, ∞)` starting at `p₀`. -/
noncomputable def detTrajectory (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  (existsUnique_forwardDetTrajectory α p₀).choose

@[simp]
theorem detTrajectory_zero (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    detTrajectory α p₀ 0 = p₀ :=
  (existsUnique_forwardDetTrajectory α p₀).choose_spec.1

/-- The canonical flow `detTrajectory α p₀` solves the forward deterministic ODE. -/
theorem isForwardDetTrajectory_detTrajectory (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    IsForwardDetTrajectory α (detTrajectory α p₀) :=
  (existsUnique_forwardDetTrajectory α p₀).choose_spec.2.1

/-- Pointwise differentiability of `detTrajectory α p₀` at strictly positive times `t > 0`. -/
theorem hasDerivAt_detTrajectory_of_pos {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detTrajectory α p₀) (driftVec α (detTrajectory α p₀ t)) t :=
  (isForwardDetTrajectory_detTrajectory α p₀).hasDerivAt_of_pos ht

/-- Continuity of `detTrajectory α p₀` on `[0, ∞)`. -/
theorem continuousOn_detTrajectory (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (detTrajectory α p₀) (Set.Ici 0) :=
  (isForwardDetTrajectory_detTrajectory α p₀).continuousOn

/-- Uniqueness on `[0, ∞)`: any forward solution starting at `p₀` coincides with
`detTrajectory α p₀`. -/
theorem eqOn_detTrajectory_of_isForwardDetTrajectory {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ0 : γ 0 = p₀)
    (hγ : IsForwardDetTrajectory α γ) :
    Set.EqOn γ (detTrajectory α p₀) (Set.Ici 0) :=
  (existsUnique_forwardDetTrajectory α p₀).choose_spec.2.2 γ hγ0 hγ

/-- Semigroup flow property of `detTrajectory α` for nonnegative times `s, t ≥ 0`. -/
theorem detTrajectory_add (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    detTrajectory α p₀ (s + t) = detTrajectory α (detTrajectory α p₀ s) t := by
  have hshift : IsForwardDetTrajectory α (fun u ↦ detTrajectory α p₀ (u + s)) :=
    (isForwardDetTrajectory_detTrajectory α p₀).shift hs
  have h0 : detTrajectory α p₀ (0 + s) = detTrajectory α p₀ s := by simp
  have heq := eqOn_detTrajectory_of_isForwardDetTrajectory h0 hshift ht
  simpa [add_comm] using heq

/-- Equivariance of the deterministic flow under quarter-turn rotation `rot90`. -/
theorem detTrajectory_rot90 (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : 0 ≤ t) :
    detTrajectory α (rot90 p₀) t = rot90 (detTrajectory α p₀ t) := by
  have hrot : IsForwardDetTrajectory α (fun u ↦ rot90 (detTrajectory α p₀ u)) :=
    (isForwardDetTrajectory_detTrajectory α p₀).rot90_traj
  have h0 : rot90 (detTrajectory α p₀ 0) = rot90 p₀ := by simp
  exact (eqOn_detTrajectory_of_isForwardDetTrajectory h0 hrot ht).symm

/-- Equilibrium at the origin: `detTrajectory α 0 t = 0` for all `t ≥ 0`. -/
theorem detTrajectory_zero_init (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    detTrajectory α 0 t = 0 := by
  have hconst : IsForwardDetTrajectory α (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) := by
    intro s _
    simpa [driftVec_zero] using
      (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt
  exact (eqOn_detTrajectory_of_isForwardDetTrajectory rfl hconst ht).symm

private noncomputable def detNormSq (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  ‖detTrajectory α p₀ s‖ ^ 2

private noncomputable def detNormSqDeriv (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  2 * ‖detTrajectory α p₀ s‖ ^ 2 -
    2 / 3 * (detTrajectory α p₀ s 0 ^ 4 + detTrajectory α p₀ s 1 ^ 4)

private lemma continuousOn_detNormSq (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (detNormSq α p₀) (Set.Ici 0) :=
  (continuousOn_detTrajectory α p₀).norm.pow 2

private lemma hasDerivWithinAt_detNormSq_Ici (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    {s : ℝ} (hs : s ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (detNormSq α p₀) (detNormSqDeriv α p₀ s) (Set.Ici s) s :=
  (hasDerivWithinAt_norm_sq_det (isForwardDetTrajectory_detTrajectory α p₀) hs).mono
    (Set.Ici_subset_Ici.mpr hs)

private lemma hasDerivWithinAt_exp_neg_two_mul (s : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-2 * x)) (Real.exp (-2 * s) * (-2)) (Set.Ici s) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) s := by
    simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
  exact hlin.exp.hasDerivWithinAt

/-- Global norm bound `‖detTrajectory α p₀ t‖ ≤ max ‖p₀‖ 3` for all `t ≥ 0`. -/
theorem norm_detTrajectory_le_max (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖detTrajectory α p₀ t‖ ≤ max ‖p₀‖ 3 := by
  let R : ℝ := max ‖p₀‖ 3
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hR_ge3 : 3 ≤ R := le_max_right _ _
  have hy0 : detNormSq α p₀ 0 ≤ R ^ 2 := by
    dsimp [detNormSq]
    rw [detTrajectory_zero]
    exact pow_le_pow_left₀ (norm_nonneg p₀) (le_max_left _ _) 2
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), R ^ 2 < detNormSq α p₀ s → detNormSqDeriv α p₀ s ≤ 0 := by
    intro s _ hgt
    have h6 : 6 < detNormSq α p₀ s := by nlinarith
    have hys_nn : 0 ≤ detNormSq α p₀ s := sq_nonneg _
    have hub := (norm_sq_deriv_bounds (detTrajectory α p₀ s)).2
    dsimp [detNormSq, detNormSqDeriv] at hgt h6 hys_nn ⊢
    nlinarith
  have hyt := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    (continuousOn_detNormSq α p₀) (fun s hs ↦ hasDerivWithinAt_detNormSq_Ici α p₀ hs) hy0 hdec t ht
  dsimp [detNormSq] at hyt
  nlinarith [norm_nonneg (detTrajectory α p₀ t)]

/-! ### Non-vanishing, annulus invariance, and asymptotic attraction -/

/-- A forward trajectory hits the origin at time `t ≥ 0` if and only if it starts at `0`. -/
theorem detTrajectory_eq_zero_iff (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2))
    {t : ℝ} (ht : 0 ≤ t) :
    detTrajectory α p₀ t = 0 ↔ p₀ = 0 := by
  constructor
  · intro ht0
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using ht0
    · let δ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ detTrajectory α p₀ (t - s)
      let R : ℝ := max ‖p₀‖ 3
      let L : ℝ := Real.sqrt 2 * (|α| + 1 + R ^ 2)
      have hL_nn : 0 ≤ L := by positivity
      have hδ_deriv : ∀ s ∈ Set.Icc 0 t,
          HasDerivWithinAt δ (-driftVec α (δ s)) (Set.Icc 0 t) s := by
        intro s hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        have hlin : HasDerivWithinAt (fun u : ℝ ↦ t - u) (-1) (Set.Icc 0 t) s :=
          ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
        have hcomp := HasDerivWithinAt.scomp s
          (isForwardDetTrajectory_detTrajectory α p₀ (t - s) hts) hlin
          (fun _ hu ↦ sub_nonneg.mpr hu.2)
        refine hcomp.congr_deriv ?_
        dsimp [δ]
        rw [neg_one_smul]
      let V : ℝ → ℝ := fun s ↦ ‖δ s‖ ^ 2
      have hV_cont : ContinuousOn V (Set.Icc 0 t) := fun s hs ↦
        ((hδ_deriv s hs).continuousWithinAt.norm).pow 2
      have hVd : ∀ s ∈ Set.Ico 0 t,
          HasDerivWithinAt V (2 * inner ℝ (δ s) (-driftVec α (δ s))) (Set.Ici s) s := by
        intro s hs
        have hnhds : Set.Icc 0 t ∈ 𝓝[Set.Ici s] s := mem_of_superset
          (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hs.2))
          fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.le⟩
        exact ODE.hasDerivWithinAt_norm_sq
          ((hδ_deriv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin hnhds)
      have hVle : ∀ s ∈ Set.Ico 0 t,
          2 * inner ℝ (δ s) (-driftVec α (δ s)) ≤ -(-(2 * L)) * V s := by
        intro s hs
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
        have hδsR : ‖δ s‖ ≤ R := norm_detTrajectory_le_max α p₀ hts
        have h0R : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ R := by
          rw [norm_zero]
          exact le_trans (by norm_num) (le_max_right _ _)
        have hlip : ‖-driftVec α (δ s)‖ ≤ L * ‖δ s‖ := by
          rw [norm_neg]
          simpa [driftVec_zero, sub_zero, L] using norm_driftVec_sub_le_of_ball h0R hδsR
        have hcs : inner ℝ (δ s) (-driftVec α (δ s)) ≤ ‖δ s‖ * ‖-driftVec α (δ s)‖ :=
          real_inner_le_norm _ _
        have hmul : ‖δ s‖ * ‖-driftVec α (δ s)‖ ≤ L * V s := by
          calc ‖δ s‖ * ‖-driftVec α (δ s)‖
            _ ≤ ‖δ s‖ * (L * ‖δ s‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
            _ = L * V s := by dsimp [V]; ring
        linarith
      have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
        hV_cont hVd hVle ⟨ht_pos.le, le_rfl⟩
      have hV0 : V 0 = 0 := by
        dsimp [V, δ]
        rw [sub_zero, ht0, norm_zero, sq, mul_zero]
      rw [hV0, zero_mul] at hVt
      have hp₀_sq : ‖p₀‖ ^ 2 ≤ 0 := by
        simpa [V, δ] using hVt
      have hp₀_norm : ‖p₀‖ = 0 := le_antisymm (by nlinarith [norm_nonneg p₀]) (norm_nonneg p₀)
      exact norm_eq_zero.mp hp₀_norm
  · rintro rfl
    exact detTrajectory_zero_init α ht

/-- Nonzero initial points stay away from the origin for all forward times `t ≥ 0`. -/
theorem detTrajectory_ne_zero {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    detTrajectory α p₀ t ≠ 0 :=
  fun h ↦ hp₀ ((detTrajectory_eq_zero_iff α p₀ ht).mp h)

/-- Forward invariance of the trapping annulus $\mathcal{A} = \{3 \le m^2 + n^2 \le 6\}$. -/
theorem detTrajectory_mem_annulus_of_mem (α : ℝ) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ annulus) {t : ℝ} (ht : 0 ≤ t) :
    detTrajectory α p₀ t ∈ annulus := by
  rw [mem_annulus_iff] at hp₀ ⊢
  have hup : detNormSq α p₀ t ≤ 6 := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (continuousOn_detNormSq α p₀) (fun s hs ↦ hasDerivWithinAt_detNormSq_Ici α p₀ hs)
      ?_ ?_ t ht
    · simpa [detNormSq] using hp₀.2
    · intro s _ hgt
      have hys_nn : 0 ≤ detNormSq α p₀ s := sq_nonneg _
      have hub := (norm_sq_deriv_bounds (detTrajectory α p₀ s)).2
      dsimp [detNormSq, detNormSqDeriv] at hgt hys_nn ⊢
      nlinarith
  have hlow : 3 ≤ detNormSq α p₀ t := by
    have hneg := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ -detNormSq α p₀ s) (y' := fun s ↦ -detNormSqDeriv α p₀ s) (B := -3)
      (continuousOn_detNormSq α p₀).neg
      (fun s hs ↦ (hasDerivWithinAt_detNormSq_Ici α p₀ hs).neg)
      (by simpa [detNormSq] using neg_le_neg hp₀.1)
      (fun s _ hgt ↦ by
        have hlt3 : detNormSq α p₀ s < 3 := by linarith
        have hys_nn : 0 ≤ detNormSq α p₀ s := sq_nonneg _
        have hlb := (norm_sq_deriv_bounds (detTrajectory α p₀ s)).1
        dsimp [detNormSq, detNormSqDeriv] at hlt3 hys_nn ⊢
        nlinarith)
      t ht
    dsimp [detNormSq] at hneg ⊢
    linarith
  exact ⟨hlow, hup⟩

/-- Asymptotic attraction to the trapping annulus: for any `p₀ ≠ 0` and `η > 0`,
`3 - η ≤ ‖detTrajectory α p₀ t‖ ^ 2 ≤ 6 + η` for all sufficiently large `t`. -/
theorem eventually_detTrajectory_norm_sq_bounds (α : ℝ) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in Filter.atTop,
      3 - η ≤ ‖detTrajectory α p₀ t‖ ^ 2 ∧ ‖detTrajectory α p₀ t‖ ^ 2 ≤ 6 + η := by
  have hy0_pos : 0 < detNormSq α p₀ 0 := by
    dsimp [detNormSq]
    rw [detTrajectory_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr hp₀)
  have hexp_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (-2 * s)) (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  let l0 : ℝ := min (detNormSq α p₀ 0) 3
  have hl0_pos : 0 < l0 := lt_min hy0_pos (by norm_num)
  have hl0_le3 : l0 ≤ 3 := min_le_right _ _
  let l : ℝ → ℝ := ODE.bernoulliVerhulstSol 2 3 1 0 l0
  have hl_sol := ODE.isBernoulliVerhulstSol_of_le_carryingCapacity
    (r := 2) (t₀ := 0) (by norm_num : (0 : ℝ) < 1) hl0_pos hl0_le3
  have hl_le_y : ∀ t ∈ Set.Ici (0 : ℝ), l t ≤ detNormSq α p₀ t := by
    let W : ℝ → ℝ := fun s ↦ (l s - detNormSq α p₀ s) * Real.exp (-2 * s)
    have hW_cont : ContinuousOn W (Set.Ici 0) :=
      (hl_sol.continuous.continuousOn.sub (continuousOn_detNormSq α p₀)).mul hexp_cont
    have hWd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt W
          ((2 * l s * (1 - (l s / 3) ^ (1 : ℝ)) - detNormSqDeriv α p₀ s -
            2 * (l s - detNormSq α p₀ s)) * Real.exp (-2 * s)) (Set.Ici s) s := by
      intro s hs
      have hsub : HasDerivWithinAt (fun x ↦ l x - detNormSq α p₀ x)
          (2 * l s * (1 - (l s / 3) ^ (1 : ℝ)) - detNormSqDeriv α p₀ s) (Set.Ici s) s :=
        ((hl_sol s).hasDerivWithinAt).sub (hasDerivWithinAt_detNormSq_Ici α p₀ hs)
      refine (hsub.fun_mul (hasDerivWithinAt_exp_neg_two_mul s)).congr_deriv ?_
      ring
    have hW0 : W 0 ≤ 0 := by
      dsimp [W, l, l0]
      rw [ODE.bernoulliVerhulstSol_self]
      have hmin : min (detNormSq α p₀ 0) 3 ≤ detNormSq α p₀ 0 := min_le_left _ _
      nlinarith [Real.exp_pos (-2 * (0 : ℝ))]
    have hW_le0 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hW_cont hWd hW0 fun s _ hgt ↦ by
      have hexp_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
      have hly : detNormSq α p₀ s < l s := by
        have hpos : 0 < l s - detNormSq α p₀ s := pos_of_mul_pos_left hgt hexp_pos.le
        linarith
      have hys_nn : 0 ≤ detNormSq α p₀ s := sq_nonneg _
      have hlb := (norm_sq_deriv_bounds (detTrajectory α p₀ s)).1
      rw [Real.rpow_one]
      have hfac : 2 * l s * (1 - l s / 3) - detNormSqDeriv α p₀ s -
          2 * (l s - detNormSq α p₀ s) ≤ 0 := by
        dsimp [detNormSq, detNormSqDeriv] at hly hys_nn ⊢
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hfac hexp_pos.le
    intro t ht
    have hWt := hW_le0 t ht
    have hnonpos : l t - detNormSq α p₀ t ≤ 0 := nonpos_of_mul_nonpos_left hWt (Real.exp_pos _)
    linarith
  let u0 : ℝ := max (detNormSq α p₀ 0) 6
  have hu0_pos : 0 < u0 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 6) (le_max_right _ _)
  let u : ℝ → ℝ := ODE.bernoulliVerhulstSol 2 6 1 0 u0
  have hu_sol := ODE.isBernoulliVerhulstSolOn_Ici
    (t₀ := 0) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (0 : ℝ) < 1) hu0_pos
  have hy_le_u : ∀ t ∈ Set.Ici (0 : ℝ), detNormSq α p₀ t ≤ u t := by
    let Z : ℝ → ℝ := fun s ↦ (detNormSq α p₀ s - u s) * Real.exp (-2 * s)
    have hZ_cont : ContinuousOn Z (Set.Ici 0) :=
      ((continuousOn_detNormSq α p₀).sub hu_sol.continuousOn).mul hexp_cont
    have hZd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt Z
          ((detNormSqDeriv α p₀ s - 2 * u s * (1 - (u s / 6) ^ (1 : ℝ)) -
            2 * (detNormSq α p₀ s - u s)) * Real.exp (-2 * s)) (Set.Ici s) s := by
      intro s hs
      have hsub : HasDerivWithinAt (fun x ↦ detNormSq α p₀ x - u x)
          (detNormSqDeriv α p₀ s - 2 * u s * (1 - (u s / 6) ^ (1 : ℝ))) (Set.Ici s) s :=
        (hasDerivWithinAt_detNormSq_Ici α p₀ hs).sub
          ((hu_sol s hs).mono (Set.Ici_subset_Ici.mpr hs))
      refine (hsub.fun_mul (hasDerivWithinAt_exp_neg_two_mul s)).congr_deriv ?_
      ring
    have hZ0 : Z 0 ≤ 0 := by
      dsimp [Z, u, u0]
      rw [ODE.bernoulliVerhulstSol_self]
      have hmax : detNormSq α p₀ 0 ≤ max (detNormSq α p₀ 0) 6 := le_max_left _ _
      nlinarith [Real.exp_pos (-2 * (0 : ℝ))]
    have hZ_le0 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hZ_cont hZd hZ0 fun s hs hgt ↦ by
      have hexp_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
      have hyu : u s < detNormSq α p₀ s := by
        have hpos : 0 < detNormSq α p₀ s - u s := pos_of_mul_pos_left hgt hexp_pos.le
        linarith
      have hus_pos : 0 < u s := ODE.bernoulliVerhulstSol_pos_of_le
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 6)
        (by norm_num : (0 : ℝ) < 1) hu0_pos hs
      have hub := (norm_sq_deriv_bounds (detTrajectory α p₀ s)).2
      rw [Real.rpow_one]
      have hfac : detNormSqDeriv α p₀ s - 2 * u s * (1 - u s / 6) -
          2 * (detNormSq α p₀ s - u s) ≤ 0 := by
        dsimp [detNormSq, detNormSqDeriv] at hyu ⊢
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hfac hexp_pos.le
    intro t ht
    have hZt := hZ_le0 t ht
    have hnonpos : detNormSq α p₀ t - u t ≤ 0 := nonpos_of_mul_nonpos_left hZt (Real.exp_pos _)
    linarith
  have hl_lim : Tendsto l Filter.atTop (𝓝 3) :=
    ODE.tendsto_bernoulliVerhulstSol_atTop
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 1) hl0_pos
  have hu_lim : Tendsto u Filter.atTop (𝓝 6) :=
    ODE.tendsto_bernoulliVerhulstSol_atTop
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 6)
      (by norm_num : (0 : ℝ) < 1) hu0_pos
  have hev_low : ∀ᶠ t in Filter.atTop, 3 - η < l t :=
    hl_lim.eventually (Ioi_mem_nhds (by linarith))
  have hev_up : ∀ᶠ t in Filter.atTop, u t < 6 + η :=
    hu_lim.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hev_low, hev_up] with t ht hlt hgt
  exact ⟨(hlt.trans_le (hl_le_y t ht)).le, (hy_le_u t ht).trans hgt.le⟩

/-! ### Polar coordinate lift and angular ODE `(2.5)` -/

/-- Continuous polar angle lift $\theta(t)$ along `detTrajectory α p₀` for `p₀ ≠ 0`, defined by
integrating the angular velocity $\alpha + \frac{m n (m^2 - n^2)}{3 r^2}$ from `0` to `t`. -/
noncomputable def detAngle (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  Complex.arg (p₀ 0 + p₀ 1 * Complex.I) +
    ∫ s in (0 : ℝ)..t,
      (α + (detTrajectory α p₀ s 0 * detTrajectory α p₀ s 1 *
        (detTrajectory α p₀ s 0 ^ 2 - detTrajectory α p₀ s 1 ^ 2)) /
        (3 * ‖detTrajectory α p₀ s‖ ^ 2))

@[simp]
theorem detAngle_zero (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) :
    detAngle α p₀ 0 = Complex.arg (p₀ 0 + p₀ 1 * Complex.I) := by
  simp [detAngle]

private noncomputable def detAngVel (α : ℝ) (p₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  α + (detTrajectory α p₀ s 0 * detTrajectory α p₀ s 1 *
    (detTrajectory α p₀ s 0 ^ 2 - detTrajectory α p₀ s 1 ^ 2)) /
    (3 * ‖detTrajectory α p₀ s‖ ^ 2)

private lemma continuousOn_detAngVel {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0) :
    ContinuousOn (detAngVel α p₀) (Set.Ici 0) := by
  have hγ := continuousOn_detTrajectory α p₀
  have hc0 : ContinuousOn (fun s ↦ detTrajectory α p₀ s 0) (Set.Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hγ
  have hc1 : ContinuousOn (fun s ↦ detTrajectory α p₀ s 1) (Set.Ici 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hγ
  have hnum : ContinuousOn (fun s ↦ detTrajectory α p₀ s 0 * detTrajectory α p₀ s 1 *
      (detTrajectory α p₀ s 0 ^ 2 - detTrajectory α p₀ s 1 ^ 2)) (Set.Ici 0) :=
    (hc0.mul hc1).mul ((hc0.pow 2).sub (hc1.pow 2))
  have hden : ContinuousOn (fun s ↦ 3 * ‖detTrajectory α p₀ s‖ ^ 2) (Set.Ici 0) :=
    continuousOn_const.mul (hγ.norm.pow 2)
  refine continuousOn_const.add (hnum.div hden fun s hs ↦ ?_)
  have hne : detTrajectory α p₀ s ≠ 0 := detTrajectory_ne_zero hp₀ hs
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

/-- Ordinary derivative of the polar angle lift `detAngle α p₀` at `t > 0` for `p₀ ≠ 0`. -/
theorem hasDerivAt_detAngle {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (detAngle α p₀)
      (α + (detTrajectory α p₀ t 0 * detTrajectory α p₀ t 1 *
        (detTrajectory α p₀ t 0 ^ 2 - detTrajectory α p₀ t 1 ^ 2)) /
        (3 * ‖detTrajectory α p₀ t‖ ^ 2)) t := by
  have hcont := continuousOn_detAngVel (α := α) hp₀
  have hsub : Set.uIcc 0 t ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le ht.le]
    exact Set.Icc_subset_Ici_self
  have hint : IntervalIntegrable (detAngVel α p₀) volume 0 t :=
    (hcont.mono hsub).intervalIntegrable
  have hopen : ContinuousOn (detAngVel α p₀) (Set.Ioi 0) :=
    hcont.mono Set.Ioi_subset_Ici_self
  have hmeas : StronglyMeasurableAtFilter (detAngVel α p₀) (𝓝 t) := by
    rw [← nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht)]
    exact hopen.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint hmeas
    ((hcont t ht.le).continuousAt (Ici_mem_nhds ht))
  exact hderiv.const_add (Complex.arg (p₀ 0 + p₀ 1 * Complex.I))

/-- Forward within-`[0, ∞)` derivative of the polar angle lift `detAngle α p₀` for `t ≥ 0`. -/
theorem hasDerivWithinAt_detAngle {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (detAngle α p₀)
      (α + (detTrajectory α p₀ t 0 * detTrajectory α p₀ t 1 *
        (detTrajectory α p₀ t 0 ^ 2 - detTrajectory α p₀ t 1 ^ 2)) /
        (3 * ‖detTrajectory α p₀ t‖ ^ 2)) (Set.Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hcont := continuousOn_detAngVel (α := α) hp₀
    have hint : IntervalIntegrable (detAngVel α p₀) volume 0 0 := IntervalIntegrable.refl
    have hmeas : StronglyMeasurableAtFilter (detAngVel α p₀) (𝓝[>] 0) :=
      (hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi 0
    have hderiv := intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici 0)
      hint hmeas ((hcont 0 le_rfl).mono Set.Ioi_subset_Ici_self)
    exact hderiv.const_add (Complex.arg (p₀ 0 + p₀ 1 * Complex.I))
  · exact (hasDerivAt_detAngle hp₀ ht_pos).hasDerivWithinAt

/-- Polar representation of the deterministic trajectory for `p₀ ≠ 0`:
$m(t) = r(t) \cos \theta(t)$ and $n(t) = r(t) \sin \theta(t)$ for all `t ≥ 0`. -/
theorem detTrajectory_eq_polar {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    detTrajectory α p₀ t =
      planarPt (‖detTrajectory α p₀ t‖ * Real.cos (detAngle α p₀ t))
        (‖detTrajectory α p₀ t‖ * Real.sin (detAngle α p₀ t)) := by
  let γ := detTrajectory α p₀
  let θ := detAngle α p₀
  let w : ℝ → ℂ := fun s ↦ (γ s 0 : ℂ) + (γ s 1 : ℂ) * Complex.I
  let z : ℝ → ℂ := fun s ↦ w s * Complex.exp (-Complex.I * (θ s : ℂ))
  let ρ : ℝ → ℝ := fun s ↦ ‖γ s‖⁻¹
  let u : ℝ → ℂ := fun s ↦ (ρ s : ℂ) * z s
  have hw_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt w
        ((driftVec α (γ s) 0 : ℂ) + (driftVec α (γ s) 1 : ℂ) * Complex.I) (Set.Ici 0) s := by
    intro s hs
    have hγs := isForwardDetTrajectory_detTrajectory α p₀ s hs
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
    have h0 : HasDerivWithinAt (fun x ↦ (γ x 0 : ℂ)) (driftVec α (γ s) 0 : ℂ) (Set.Ici 0) s :=
      (p0.hasFDerivAt.comp_hasDerivWithinAt s hγs).ofReal_comp
    have h1 : HasDerivWithinAt (fun x ↦ (γ x 1 : ℂ)) (driftVec α (γ s) 1 : ℂ) (Set.Ici 0) s :=
      (p1.hasFDerivAt.comp_hasDerivWithinAt s hγs).ofReal_comp
    exact h0.add (h1.mul_const Complex.I)
  have hexp_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun x ↦ Complex.exp (-Complex.I * (θ x : ℂ)))
        (Complex.exp (-Complex.I * (θ s : ℂ)) * (-Complex.I * (detAngVel α p₀ s : ℂ)))
        (Set.Ici 0) s := by
    intro s hs
    have hθc : HasDerivWithinAt (fun x ↦ (θ x : ℂ)) (detAngVel α p₀ s : ℂ) (Set.Ici 0) s :=
      (hasDerivWithinAt_detAngle hp₀ hs).ofReal_comp
    have harg : HasDerivWithinAt (fun x ↦ -Complex.I * (θ x : ℂ))
        (-Complex.I * (detAngVel α p₀ s : ℂ)) (Set.Ici 0) s :=
      hθc.const_mul (-Complex.I)
    exact Complex.hasDerivAt_exp _ |>.comp_hasDerivWithinAt s harg
  have hz_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z
        (((inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2 : ℝ) : ℂ) * z s) (Set.Ici 0) s := by
    intro s hs
    have hprod := (hw_deriv s hs).fun_mul (hexp_deriv s hs)
    refine hprod.congr_deriv ?_
    have hγ_ne : γ s ≠ 0 := detTrajectory_ne_zero hp₀ hs
    have hr2_ne : ‖γ s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hγ_ne)
    have hω : detAngVel α p₀ s =
        (γ s 0 * driftVec α (γ s) 1 - γ s 1 * driftVec α (γ s) 0) / ‖γ s‖ ^ 2 := by
      change α + (γ s 0 * γ s 1 * (γ s 0 ^ 2 - γ s 1 ^ 2)) / (3 * ‖γ s‖ ^ 2) = _
      rw [angular_cross_driftVec α (γ s)]
      field_simp [hr2_ne]
    have hre : driftVec α (γ s) 0 + detAngVel α p₀ s * γ s 1 =
        (inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2) * γ s 0 := by
      rw [hω, inner_eq_sum, norm_sq_eq_sum_sq]
      rw [norm_sq_eq_sum_sq] at hr2_ne
      field_simp [hr2_ne]
      ring
    have him : driftVec α (γ s) 1 - detAngVel α p₀ s * γ s 0 =
        (inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2) * γ s 1 := by
      rw [hω, inner_eq_sum, norm_sq_eq_sum_sq]
      rw [norm_sq_eq_sum_sq] at hr2_ne
      field_simp [hr2_ne]
      ring
    have hcomb : ((driftVec α (γ s) 0 : ℂ) + (driftVec α (γ s) 1 : ℂ) * Complex.I) +
        w s * (-Complex.I * (detAngVel α p₀ s : ℂ)) =
        (((inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2 : ℝ) : ℂ) * w s) := by
      apply Complex.ext
      · calc (((driftVec α (γ s) 0 : ℂ) + (driftVec α (γ s) 1 : ℂ) * Complex.I) +
              w s * (-Complex.I * (detAngVel α p₀ s : ℂ))).re
          _ = driftVec α (γ s) 0 + detAngVel α p₀ s * γ s 1 := by
              simp [w, -Complex.ofReal_pow]
              ring
          _ = (inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2) * γ s 0 := hre
          _ = (((inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2 : ℝ) : ℂ) * w s).re := by
              simp [w, -Complex.ofReal_div]
      · calc (((driftVec α (γ s) 0 : ℂ) + (driftVec α (γ s) 1 : ℂ) * Complex.I) +
              w s * (-Complex.I * (detAngVel α p₀ s : ℂ))).im
          _ = driftVec α (γ s) 1 - detAngVel α p₀ s * γ s 0 := by
              simp [w, -Complex.ofReal_pow]
              ring
          _ = (inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2) * γ s 1 := him
          _ = (((inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2 : ℝ) : ℂ) * w s).im := by
              simp [w, -Complex.ofReal_div]
    calc ((driftVec α (γ s) 0 : ℂ) + (driftVec α (γ s) 1 : ℂ) * Complex.I) *
            Complex.exp (-Complex.I * (θ s : ℂ)) +
          w s * (Complex.exp (-Complex.I * (θ s : ℂ)) * (-Complex.I * (detAngVel α p₀ s : ℂ)))
      _ = (((driftVec α (γ s) 0 : ℂ) + (driftVec α (γ s) 1 : ℂ) * Complex.I) +
            w s * (-Complex.I * (detAngVel α p₀ s : ℂ))) *
            Complex.exp (-Complex.I * (θ s : ℂ)) := by ring
      _ = (((inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2 : ℝ) : ℂ) * w s) *
            Complex.exp (-Complex.I * (θ s : ℂ)) := by rw [hcomb]
      _ = ((inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2 : ℝ) : ℂ) * z s := by dsimp [z]; ring
  have hρ_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt ρ
        (-(inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖ ^ 2) * ρ s) (Set.Ici 0) s := by
    intro s hs
    have hγ_ne : γ s ≠ 0 := detTrajectory_ne_zero hp₀ hs
    have hr_pos : 0 < ‖γ s‖ := norm_pos_iff.mpr hγ_ne
    have hnorm : HasDerivWithinAt (fun x ↦ ‖γ x‖)
        (inner ℝ (γ s) (driftVec α (γ s)) / ‖γ s‖) (Set.Ici 0) s := by
      have hsq := hasDerivWithinAt_norm_sq_det (isForwardDetTrajectory_detTrajectory α p₀) hs
      have hpow := hsq.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (pow_ne_zero 2 hr_pos.ne'))
      have heq : ∀ x, (‖γ x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖γ x‖ := fun x ↦
        (Real.sqrt_eq_rpow (‖γ x‖ ^ 2)).symm.trans (Real.sqrt_sq (norm_nonneg (γ x)))
      refine (hpow.congr_of_eventuallyEq
        (.of_forall fun x ↦ (heq x).symm) (heq s).symm).congr_deriv ?_
      have hrpow_half : (‖γ s‖ ^ 2) ^ (1 / 2 - 1 : ℝ) = ‖γ s‖⁻¹ := by
        have h1 : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
        rw [h1, Real.rpow_neg (sq_nonneg _), heq s]
      rw [hrpow_half, inner_self_driftVec]
      change (2 * ‖γ s‖ ^ 2 - 2 / 3 * (γ s 0 ^ 4 + γ s 1 ^ 4)) * (1 / 2) * ‖γ s‖⁻¹ =
        (‖γ s‖ ^ 2 - (γ s 0 ^ 4 + γ s 1 ^ 4) / 3) / ‖γ s‖
      field_simp [hr_pos.ne']
    refine (hnorm.inv hr_pos.ne').congr_deriv ?_
    dsimp [ρ]
    field_simp [hr_pos.ne']
  have hu_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt u 0 (Set.Ici 0) s := by
    intro s hs
    have hprod := ((hρ_deriv s hs).ofReal_comp).fun_mul (hz_deriv s hs)
    refine hprod.congr_deriv ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hu_cont : ContinuousOn u (Set.Icc 0 t) := fun s hs ↦
    ((hu_deriv s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hsub_oo : Set.Ioo 0 t ⊆ Set.Ici 0 := fun _ hr ↦ hr.1.le
  have hu_re_deriv : ∀ s ∈ interior (Set.Icc 0 t),
      HasDerivWithinAt (fun x ↦ (u x).re) 0 (interior (Set.Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs ⊢
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
      (hu_deriv s hs.1.le)).mono hsub_oo).congr_deriv (by simp)
  have hu_im_deriv : ∀ s ∈ interior (Set.Icc 0 t),
      HasDerivWithinAt (fun x ↦ (u x).im) 0 (interior (Set.Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs ⊢
    exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s
      (hu_deriv s hs.1.le)).mono hsub_oo).congr_deriv (by simp)
  have hu_re_eq : (u t).re = (u 0).re := by
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (Complex.continuous_re.comp_continuousOn hu_cont) hu_re_deriv (fun _ _ ↦ le_rfl)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (Complex.continuous_re.comp_continuousOn hu_cont) hu_re_deriv (fun _ _ ↦ le_rfl)
    exact le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  have hu_im_eq : (u t).im = (u 0).im := by
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (Complex.continuous_im.comp_continuousOn hu_cont) hu_im_deriv (fun _ _ ↦ le_rfl)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (Complex.continuous_im.comp_continuousOn hu_cont) hu_im_deriv (fun _ _ ↦ le_rfl)
    exact le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  have hut_eq : u t = u 0 := Complex.ext hu_re_eq hu_im_eq
  have hu0_eq : u 0 = 1 := by
    have hγ0 : γ 0 = p₀ := detTrajectory_zero α p₀
    have hw0_norm : ‖w 0‖ = ‖p₀‖ := by
      have hsq : ‖w 0‖ ^ 2 = ‖p₀‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_eq_sum_sq]
        simp only [w, hγ0, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        ring
      nlinarith [norm_nonneg (w 0), norm_nonneg p₀]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (w 0)
    have harg0 : θ 0 = Complex.arg (w 0) := by
      dsimp [θ, w]
      rw [detAngle_zero, hγ0]
    have hexp_cancel : Complex.exp ((Complex.arg (w 0) : ℂ) * Complex.I) *
        Complex.exp (-Complex.I * (Complex.arg (w 0) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : (Complex.arg (w 0) : ℂ) * Complex.I +
          -Complex.I * (Complex.arg (w 0) : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    dsimp [u, z, ρ]
    rw [harg0]
    calc ((‖γ 0‖⁻¹ : ℝ) : ℂ) * (w 0 * Complex.exp (-Complex.I * (Complex.arg (w 0) : ℂ)))
      _ = ((‖w 0‖⁻¹ : ℝ) : ℂ) *
            (((‖w 0‖ : ℂ) * Complex.exp ((Complex.arg (w 0) : ℂ) * Complex.I)) *
              Complex.exp (-Complex.I * (Complex.arg (w 0) : ℂ))) := by
          rw [hγ0, ← hw0_norm]
          congr 2
          exact hpolar.symm
      _ = (((‖p₀‖⁻¹ : ℝ) : ℂ) * (‖p₀‖ : ℂ)) *
            (Complex.exp ((Complex.arg (w 0) : ℂ) * Complex.I) *
              Complex.exp (-Complex.I * (Complex.arg (w 0) : ℂ))) := by
          rw [hw0_norm]; ring
      _ = 1 * 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp₀),
            Complex.ofReal_one, hexp_cancel]
      _ = 1 := mul_one 1
  have hut_one : u t = 1 := hut_eq.trans hu0_eq
  have hwt : w t = (‖γ t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
    have hexp_inv : Complex.exp (-Complex.I * (θ t : ℂ)) *
        Complex.exp ((θ t : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have h0 : -Complex.I * (θ t : ℂ) + (θ t : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero]
    calc w t
      _ = ((‖γ t‖ : ℂ) * (((‖γ t‖⁻¹ : ℝ) : ℂ) * (w t * Complex.exp (-Complex.I * (θ t : ℂ))))) *
            Complex.exp ((θ t : ℂ) * Complex.I) := by
          have hcancel : (‖γ t‖ : ℂ) * ((‖γ t‖⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr (detTrajectory_ne_zero hp₀ ht)),
              Complex.ofReal_one]
          calc w t = 1 * w t * 1 := by ring
            _ = ((‖γ t‖ : ℂ) * ((‖γ t‖⁻¹ : ℝ) : ℂ)) * w t *
                  (Complex.exp (-Complex.I * (θ t : ℂ)) * Complex.exp ((θ t : ℂ) * Complex.I)) := by
                rw [hcancel, hexp_inv]
            _ = _ := by ring
      _ = ((‖γ t‖ : ℂ) * u t) * Complex.exp ((θ t : ℂ) * Complex.I) := rfl
      _ = (‖γ t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by rw [hut_one, mul_one]
  rw [Complex.exp_mul_I] at hwt
  have hm : γ t 0 = ‖γ t‖ * Real.cos (θ t) := by
    have h := congrArg Complex.re hwt
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.cos_ofReal_re,
      Complex.sin_ofReal_im, zero_mul, sub_zero] at h
    exact h
  have hn : γ t 1 = ‖γ t‖ * Real.sin (θ t) := by
    have h := congrArg Complex.im hwt
    simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, add_zero, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, zero_mul] at h
    simpa using h
  ext i
  fin_cases i <;> simp [γ, θ, hm, hn]

/-- Angular velocity formula:
$\partial_t \theta = \alpha + \frac{r^2}{12} \sin(4\theta)$ at all `t > 0` for `p₀ ≠ 0`. -/
theorem detAngle_deriv_eq_sin_four {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    deriv (detAngle α p₀) t =
      α + ‖detTrajectory α p₀ t‖ ^ 2 / 12 * Real.sin (4 * detAngle α p₀ t) := by
  rw [(hasDerivAt_detAngle hp₀ ht).deriv]
  have hpol := detTrajectory_eq_polar (α := α) hp₀ ht.le
  have hm : detTrajectory α p₀ t 0 = ‖detTrajectory α p₀ t‖ * Real.cos (detAngle α p₀ t) := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hpol
  have hn : detTrajectory α p₀ t 1 = ‖detTrajectory α p₀ t‖ * Real.sin (detAngle α p₀ t) := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hpol
  have hr_ne : ‖detTrajectory α p₀ t‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (detTrajectory_ne_zero hp₀ ht.le)
  have hsin4 : Real.sin (4 * detAngle α p₀ t) =
      4 * Real.sin (detAngle α p₀ t) * Real.cos (detAngle α p₀ t) *
        (Real.cos (detAngle α p₀ t) ^ 2 - Real.sin (detAngle α p₀ t) ^ 2) := by
    have h4 : 4 * detAngle α p₀ t = 2 * (2 * detAngle α p₀ t) := by ring
    rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul']
    ring
  rw [hm, hn, hsin4]
  field_simp [hr_ne]
  ring

/-- On the trapping annulus $\mathcal{A}$, the angular speed satisfies
$\alpha - 1/2 \le \partial_t \theta \le \alpha + 1/2$ for all `t > 0`. -/
theorem detAngle_deriv_bounds_of_mem_annulus {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ annulus) {t : ℝ} (ht : 0 < t) :
    α - 1 / 2 ≤ deriv (detAngle α p₀) t ∧ deriv (detAngle α p₀) t ≤ α + 1 / 2 := by
  have hp₀_ne : p₀ ≠ 0 := by
    rintro rfl
    rw [mem_annulus_iff, norm_zero] at hp₀
    norm_num at hp₀
  rw [detAngle_deriv_eq_sin_four hp₀_ne ht]
  have hmem := detTrajectory_mem_annulus_of_mem α hp₀ ht.le
  rw [mem_annulus_iff] at hmem
  have hr2_nn : 0 ≤ ‖detTrajectory α p₀ t‖ ^ 2 := sq_nonneg _
  have hq_nn : 0 ≤ ‖detTrajectory α p₀ t‖ ^ 2 / 12 := by linarith
  have hq_le : ‖detTrajectory α p₀ t‖ ^ 2 / 12 ≤ 1 / 2 := by linarith [hmem.2]
  have habs : |‖detTrajectory α p₀ t‖ ^ 2 / 12 * Real.sin (4 * detAngle α p₀ t)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hq_nn]
    have hsin_abs : |Real.sin (4 * detAngle α p₀ t)| ≤ 1 := Real.abs_sin_le_one _
    calc ‖detTrajectory α p₀ t‖ ^ 2 / 12 * |Real.sin (4 * detAngle α p₀ t)|
      _ ≤ (1 / 2) * 1 := mul_le_mul hq_le hsin_abs (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- Continuity of the polar angle lift `detAngle α p₀` on `[0, ∞)` when `p₀ ≠ 0`. -/
theorem continuousOn_detAngle {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ≠ 0) :
    ContinuousOn (detAngle α p₀) (Set.Ici 0) :=
  fun _ ht ↦ (hasDerivWithinAt_detAngle hp₀ ht).continuousWithinAt

/-- Integrated angular displacement bounds on the trapping annulus $\mathcal{A}$:
$(\alpha - 1/2)(t_2 - t_1) \le \theta(t_2) - \theta(t_1) \le (\alpha + 1/2)(t_2 - t_1)$
for $0 \le t_1 \le t_2$. -/
theorem detAngle_sub_bounds_of_mem_annulus {α : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ annulus) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    (α - 1 / 2) * (t₂ - t₁) ≤ detAngle α p₀ t₂ - detAngle α p₀ t₁ ∧
      detAngle α p₀ t₂ - detAngle α p₀ t₁ ≤ (α + 1 / 2) * (t₂ - t₁) := by
  have hp₀_ne : p₀ ≠ 0 := by
    rintro rfl
    rw [mem_annulus_iff, norm_zero] at hp₀
    norm_num at hp₀
  have hsub : Set.Icc t₁ t₂ ⊆ Set.Ici 0 := fun s hs ↦ ht₁.trans hs.1
  have hcont : ContinuousOn (detAngle α p₀) (Set.Icc t₁ t₂) :=
    (continuousOn_detAngle hp₀_ne).mono hsub
  have hderiv_val : ∀ s ∈ interior (Set.Icc t₁ t₂),
      HasDerivWithinAt (detAngle α p₀) (deriv (detAngle α p₀) s)
        (interior (Set.Icc t₁ t₂)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hd := hasDerivAt_detAngle (α := α) hp₀_ne (lt_of_le_of_lt ht₁ hs.1)
    exact hd.deriv ▸ hd.hasDerivWithinAt
  have hbounds : ∀ s ∈ interior (Set.Icc t₁ t₂),
      α - 1 / 2 ≤ deriv (detAngle α p₀) s ∧ deriv (detAngle α p₀) s ≤ α + 1 / 2 := by
    intro s hs
    rw [interior_Icc] at hs
    exact detAngle_deriv_bounds_of_mem_annulus hp₀ (lt_of_le_of_lt ht₁ hs.1)
  refine ⟨?_, ?_⟩
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂)
      (hcont.sub (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ (hderiv_val s hs).sub
        (((hasDerivAt_id s).const_mul (α - 1 / 2)).hasDerivWithinAt.congr_deriv (mul_one _)))
      (fun s hs ↦ by linarith [(hbounds s hs).1])
    have hle := hmono ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hle
    linarith
  · have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
      (hcont.sub (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ (hderiv_val s hs).sub
        (((hasDerivAt_id s).const_mul (α + 1 / 2)).hasDerivWithinAt.congr_deriv (mul_one _)))
      (fun s hs ↦ by linarith [(hbounds s hs).2])
    have hle := hanti ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hle
    linarith

/-! ### Uniform Lipschitz continuity in initial conditions -/

/-- Gronwall Lipschitz bound on `detTrajectory` with respect to initial conditions: for
`‖p₀‖ ≤ R`, `‖q₀‖ ≤ R`, and `t ≥ 0`,
$\|\gamma_{q_0}(t) - \gamma_{p_0}(t)\| \le
  \|q_0 - p_0\| \exp(\sqrt{2}(|\alpha| + 1 + \max(R, 3)^2) t)$. -/
theorem norm_detTrajectory_sub_le {α R : ℝ} {p₀ q₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : ‖p₀‖ ≤ R) (hq₀ : ‖q₀‖ ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    ‖detTrajectory α q₀ t - detTrajectory α p₀ t‖ ≤
      ‖q₀ - p₀‖ * Real.exp (Real.sqrt 2 * (|α| + 1 + (max R 3) ^ 2) * t) := by
  let M : ℝ := max R 3
  let L : ℝ := Real.sqrt 2 * (|α| + 1 + M ^ 2)
  have hL_nn : 0 ≤ L := by positivity
  let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ detTrajectory α q₀ s - detTrajectory α p₀ s
  let V : ℝ → ℝ := fun s ↦ ‖d s‖ ^ 2
  have hd_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt d (driftVec α (detTrajectory α q₀ s) -
        driftVec α (detTrajectory α p₀ s)) (Set.Ici s) s := fun s hs ↦
    ((isForwardDetTrajectory_detTrajectory α q₀ s hs).sub
      (isForwardDetTrajectory_detTrajectory α p₀ s hs)).mono (Set.Ici_subset_Ici.mpr hs)
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    ((continuousOn_detTrajectory α q₀).sub (continuousOn_detTrajectory α p₀)).norm.pow 2
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt V (2 * inner ℝ (d s) (driftVec α (detTrajectory α q₀ s) -
        driftVec α (detTrajectory α p₀ s))) (Set.Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq (hd_deriv s hs)
  have hVle : ∀ s ∈ Set.Ici (0 : ℝ),
      2 * inner ℝ (d s) (driftVec α (detTrajectory α q₀ s) -
        driftVec α (detTrajectory α p₀ s)) ≤ -(-(2 * L)) * V s := by
    intro s hs
    have hps : ‖detTrajectory α p₀ s‖ ≤ M :=
      (norm_detTrajectory_le_max α p₀ hs).trans (max_le_max_right 3 hp₀)
    have hqs : ‖detTrajectory α q₀ s‖ ≤ M :=
      (norm_detTrajectory_le_max α q₀ hs).trans (max_le_max_right 3 hq₀)
    have hlip : ‖driftVec α (detTrajectory α q₀ s) - driftVec α (detTrajectory α p₀ s)‖ ≤
        L * ‖d s‖ :=
      norm_driftVec_sub_le_of_ball hps hqs
    have hcs : inner ℝ (d s) (driftVec α (detTrajectory α q₀ s) -
        driftVec α (detTrajectory α p₀ s)) ≤
        ‖d s‖ * ‖driftVec α (detTrajectory α q₀ s) - driftVec α (detTrajectory α p₀ s)‖ :=
      real_inner_le_norm _ _
    have hmul : ‖d s‖ * ‖driftVec α (detTrajectory α q₀ s) -
        driftVec α (detTrajectory α p₀ s)‖ ≤ L * V s := by
      calc ‖d s‖ * ‖driftVec α (detTrajectory α q₀ s) - driftVec α (detTrajectory α p₀ s)‖
        _ ≤ ‖d s‖ * (L * ‖d s‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
        _ = L * V s := by dsimp [V]; ring
    linarith
  have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd hVle ht
  have hV0 : V 0 = ‖q₀ - p₀‖ ^ 2 := by
    dsimp [V, d]
    rw [detTrajectory_zero, detTrajectory_zero]
  rw [hV0, sub_zero, neg_neg] at hVt
  have hexp_sq : Real.exp (2 * L * t) = (Real.exp (L * t)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp_sq] at hVt
  have hrhs_nn : 0 ≤ ‖q₀ - p₀‖ * Real.exp (L * t) :=
    mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  dsimp [V, d] at hVt
  nlinarith [norm_nonneg (detTrajectory α q₀ t - detTrajectory α p₀ t)]

end

end Papers.arxiv_2604_11134
