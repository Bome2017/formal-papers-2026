module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Jin, Yixiao Qiao, "Topological entropy,
   mean dimension, and weakly equivalent flows", arXiv:2602.22643 (v1),
   https://arxiv.org/abs/2602.22643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Amenable.Widim
public import PaperLib.Dynamics.Flow.MinimalSet
public import PaperLib.Dynamics.Flow.TrajectoryEquiv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import TauCeti.Dynamics.Flow.ClosedOrbit

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Canonical Time-Reparameterization for Weakly Equivalent Fixed-Point-Free Flows

This module formalizes the dynamical foundations of orientation-preserving weak equivalence of
continuous $\mathbb{R}$-flows without fixed points from Lei Jin and Yixiao Qiao, *Topological
entropy, mean dimension, and weakly equivalent flows* (`arXiv:2602.22643v1`), including rescaled
($N$-iterate) flows, the canonical normalized time-reparameterization cocycle $\theta$, its
characterization on free and periodic orbits, joint continuity on $\mathbb{R} \times X$, uniform
bounds on ergodic averages $\theta(n, x) / n$, equicontinuity along small time increments, inverse
level-crossing times $t_x(n)$, and the inverse time-reparameterization $\tau$, under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22643».AreWeaklyEquivalent`,
  `Papers.«arxiv-2602.22643».HasNoFixedPoints`: weak equivalence of $\mathbb{R}$-flows across
  topological spaces and absence of stationary points, together with equivalence-relation and
  invariance properties.
* `Papers.«arxiv-2602.22643».rescaledFlow`: time-rescaled ($N$-iterate) continuous flow
  $(t, x) \mapsto \varphi_{N t}(x)$ and transfer of `Flow.IsFlowEquivalence` and
  `HasNoFixedPoints`.
* `Papers.«arxiv-2602.22643».timeReparam`: canonical normalized time-reparameterization
  $\theta \colon \mathbb{R} \to X \to \mathbb{R}$ associated to `Flow.IsFlowEquivalence π ϕ ψ`,
  with $\psi_{\theta(t, x)}(\pi(x)) = \pi(\varphi_t(x))$, $\theta(0, x) = 0$, strict monotonicity
  and surjectivity in $t$, uniqueness (`eq_timeReparam_of_properties`), free-orbit and
  periodic-orbit period formulas (`timeReparam_minimalPeriod`,
  `timeReparam_intCast_mul_minimalPeriod`), cocycle law `timeReparam_add`, telescopic sums
  `timeReparam_natCast_eq_sum`, and joint continuity `continuous_timeReparam`.
* `Papers.«arxiv-2602.22643».reparamMin`, `Papers.«arxiv-2602.22643».reparamMax`: unit-time
  extrema $m = \min_{x \in X} \theta(1, x)$ and $M = \max_{x \in X} \theta(1, x)$ on compact
  nonempty spaces, positivity $0 < m \le M$, uniform bounds $m \le \theta(n, x) / n \le M$
  (`reparamMin_le_timeReparam_div_le_reparamMax`), and stability under $N$-rescaling
  (`reparamMin_le_reparamMin_rescaledFlow`, `reparamMax_rescaledFlow_le`).
* `Papers.«arxiv-2602.22643».exists_pos_forall_flow_dist_lt`,
  `Papers.«arxiv-2602.22643».exists_pos_forall_abs_timeReparam_sub_lt`: uniform equicontinuity of
  a flow on a compact space with a compatible metric and uniform small-increment oscillation bounds
  for $\theta$.
* `Papers.«arxiv-2602.22643».levelCrossingTime`,
  `Papers.«arxiv-2602.22643».continuous_levelCrossingTime`: unique level-crossing times $t_x(n)$
  with $\theta(t_x(n), x) = m n$, bounds $0 \le t_x(n) \le n$, strict monotonicity in $n$, and
  continuity in $x$.
* `Papers.«arxiv-2602.22643».timeReparam_symm_timeReparam`,
  `Papers.«arxiv-2602.22643».timeReparam_timeReparam_symm`,
  `Papers.«arxiv-2602.22643».one_le_timeReparam_symm_reparamMax`,
  `Papers.«arxiv-2602.22643».reparamMin_symm_rescaledFlow_reparamMax_eq_one`: inverse
  time-reparameterization identities between $\theta$ and $\tau$ and the rescaled lower bound
  $1 \le \tau(M, y)$.
* `Papers.«arxiv-2602.22643».hasNoFixedPoints_and_areWeaklyEquivalent_unitAddCircle`: concrete
  non-vacuity witness on `AddCircle (1 : ℝ)`.

## Source correspondence

* Section 1.1 & Section 2: `AreWeaklyEquivalent`, `HasNoFixedPoints`, `timeReparam`,
  `psi_timeReparam`, `timeReparam_zero`, `strictMono_timeReparam`, `timeReparam_add`,
  `continuous_timeReparam`, `reparamMin`, `reparamMax`.
* Section 2, `\label{mM}`: `reparamMin_le_timeReparam_div_le_reparamMax`,
  `mul_reparamMin_le_timeReparam_natCast`, `timeReparam_natCast_le_mul_reparamMax`.
* Section 3.4 & Section 4.2: `rescaledFlow`, `isFlowEquivalence_rescaledFlow`,
  `reparamMin_le_reparamMin_rescaledFlow`, `reparamMax_rescaledFlow_le`.
* Section 4.2, `\label{ttx}`: `exists_pos_forall_flow_dist_lt`, `exists_pos_forall_flow_dist_le`.
* Section 4.3, `\label{thetattx}` & `\label{txn}`: `exists_pos_forall_abs_timeReparam_sub_lt`,
  `exists_pos_forall_abs_timeReparam_sub_le`, `levelCrossingTime`, `continuous_levelCrossingTime`.
* Section 5.2 & Section 5.3: `timeReparam_natCast_eq_sum`, `timeReparam_symm_timeReparam`,
  `timeReparam_timeReparam_symm`, `one_le_timeReparam_symm_reparamMax`,
  `reparamMin_symm_rescaledFlow_reparamMax_eq_one`.

-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators

namespace Papers.arxiv_2602_22643

/-! ### Weak equivalence and fixed-point-free flows -/

section WeakEquivalenceAndFixedPoints

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Two continuous $\mathbb{R}$-flows $\varphi$ on $X$ and $\psi$ on $Y$ are weakly equivalent if
there exists a homeomorphism $\pi \colon X \simeq_{\mathrm{t}} Y$ mapping orbits of $\varphi$ onto
orbits of $\psi$ while preserving the time orientation on each orbit. -/
def AreWeaklyEquivalent (ϕ : Flow ℝ X) (ψ : Flow ℝ Y) : Prop :=
  ∃ π : X ≃ₜ Y, Flow.IsFlowEquivalence π ϕ ψ

/-- Definitional equality for `AreWeaklyEquivalent`. -/
lemma areWeaklyEquivalent_def (ϕ : Flow ℝ X) (ψ : Flow ℝ Y) :
    AreWeaklyEquivalent ϕ ψ = ∃ π : X ≃ₜ Y, Flow.IsFlowEquivalence π ϕ ψ := rfl

/-- Characterization of `AreWeaklyEquivalent`. -/
@[simp, grind =]
lemma areWeaklyEquivalent_iff {ϕ : Flow ℝ X} {ψ : Flow ℝ Y} :
    AreWeaklyEquivalent ϕ ψ ↔ ∃ π : X ≃ₜ Y, Flow.IsFlowEquivalence π ϕ ψ := Iff.rfl

/-- Weak equivalence of flows on the same state space coincides with `Flow.TrajectoryEquivalent`. -/
theorem areWeaklyEquivalent_self_iff_trajectoryEquivalent {ϕ ψ : Flow ℝ X} :
    AreWeaklyEquivalent ϕ ψ ↔ Flow.TrajectoryEquivalent ϕ ψ := Iff.rfl

/-- Weak equivalence of continuous $\mathbb{R}$-flows is reflexive. -/
theorem AreWeaklyEquivalent.refl (ϕ : Flow ℝ X) : AreWeaklyEquivalent ϕ ϕ :=
  ⟨Homeomorph.refl X, Flow.IsFlowEquivalence.refl ϕ⟩

/-- Weak equivalence of continuous $\mathbb{R}$-flows is symmetric. -/
theorem AreWeaklyEquivalent.symm {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (h : AreWeaklyEquivalent ϕ ψ) : AreWeaklyEquivalent ψ ϕ :=
  let ⟨π, hπ⟩ := h; ⟨π.symm, hπ.symm⟩

/-- Weak equivalence of continuous $\mathbb{R}$-flows is transitive. -/
theorem AreWeaklyEquivalent.trans {ϕ : Flow ℝ X} {ψ : Flow ℝ Y} {χ : Flow ℝ Z}
    (h₁ : AreWeaklyEquivalent ϕ ψ) (h₂ : AreWeaklyEquivalent ψ χ) :
    AreWeaklyEquivalent ϕ χ :=
  let ⟨π₁, hπ₁⟩ := h₁; let ⟨π₂, hπ₂⟩ := h₂; ⟨π₁.trans π₂, hπ₁.trans hπ₂⟩

/-- A continuous $\mathbb{R}$-flow $\varphi$ on $X$ has no fixed points if no point of $X$ is a
stationary point of $\varphi$. -/
def HasNoFixedPoints (ϕ : Flow ℝ X) : Prop :=
  ∀ x : X, ¬ ϕ.IsStationaryPt x

/-- Definitional equality for `HasNoFixedPoints`. -/
lemma hasNoFixedPoints_def (ϕ : Flow ℝ X) :
    HasNoFixedPoints ϕ = ∀ x : X, ¬ ϕ.IsStationaryPt x := rfl

/-- Characterization of `HasNoFixedPoints`. -/
@[simp, grind =]
lemma hasNoFixedPoints_iff {ϕ : Flow ℝ X} :
    HasNoFixedPoints ϕ ↔ ∀ x : X, ¬ ϕ.IsStationaryPt x := Iff.rfl

/-- A flow $\varphi$ has no fixed points iff its stationary set $\mathrm{Fix}(\varphi)$ is empty. -/
theorem hasNoFixedPoints_iff_stationarySet_eq_empty {ϕ : Flow ℝ X} :
    HasNoFixedPoints ϕ ↔ ϕ.stationarySet = ∅ := by
  simp [HasNoFixedPoints, Set.eq_empty_iff_forall_notMem]

/-- If $\varphi$ has no fixed points, every point $x \in X$ moves at some time $t \in \mathbb{R}$.
-/
theorem HasNoFixedPoints.exists_apply_ne {ϕ : Flow ℝ X} (hfix : HasNoFixedPoints ϕ) (x : X) :
    ∃ t : ℝ, ϕ t x ≠ x := by
  have hx := hfix x; rwa [Flow.isStationaryPt_iff, not_forall] at hx

/-- Absence of fixed points is preserved under `Flow.IsFlowEquivalence`. -/
theorem hasNoFixedPoints_iff_of_isFlowEquivalence {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) :
    HasNoFixedPoints ϕ ↔ HasNoFixedPoints ψ := by
  refine ⟨fun h y hy ↦ h (π.symm y) ?_, fun h x hx ↦ h (π x) ((hπ.isStationaryPt_iff x).mp hx)⟩
  rwa [hπ.isStationaryPt_iff (π.symm y), π.apply_symm_apply]

/-- Forward transfer of `HasNoFixedPoints` along `Flow.IsFlowEquivalence`. -/
theorem HasNoFixedPoints.of_isFlowEquivalence {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) : HasNoFixedPoints ψ :=
  (hasNoFixedPoints_iff_of_isFlowEquivalence hπ).mp hfix

/-- Absence of fixed points is invariant under `AreWeaklyEquivalent`. -/
theorem AreWeaklyEquivalent.hasNoFixedPoints_iff {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (h : AreWeaklyEquivalent ϕ ψ) : HasNoFixedPoints ϕ ↔ HasNoFixedPoints ψ :=
  let ⟨_, hπ⟩ := h; hasNoFixedPoints_iff_of_isFlowEquivalence hπ

end WeakEquivalenceAndFixedPoints

/-! ### Rescaled ($N$-iterate) flows -/

section RescaledFlow

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The time-rescaled ($N$-iterate) continuous $\mathbb{R}$-flow $\varphi^N_t(x) = \varphi_{Nt}(x)$.
-/
def rescaledFlow (ϕ : Flow ℝ X) (N : ℝ) : Flow ℝ X where
  toFun t x := ϕ (N * t) x
  cont' := by exact ϕ.continuous (continuous_const.mul continuous_fst) continuous_snd
  map_add' t₁ t₂ x := by rw [mul_add, ϕ.map_add]
  map_zero' x := by rw [mul_zero, ϕ.map_zero_apply]

/-- Definitional equality for `rescaledFlow`. -/
lemma rescaledFlow_def (ϕ : Flow ℝ X) (N : ℝ) :
    rescaledFlow ϕ N =
      { toFun := fun t x ↦ ϕ (N * t) x
        cont' := by exact ϕ.continuous (continuous_const.mul continuous_fst) continuous_snd
        map_add' := fun t₁ t₂ x ↦ by rw [mul_add, ϕ.map_add]
        map_zero' := fun x ↦ by rw [mul_zero, ϕ.map_zero_apply] } := rfl

/-- Pointwise evaluation of `rescaledFlow`. -/
@[simp, grind =]
lemma rescaledFlow_apply (ϕ : Flow ℝ X) (N t : ℝ) (x : X) :
    rescaledFlow ϕ N t x = ϕ (N * t) x := rfl

/-- Rescaling a flow by $1$ recovers the original flow. -/
@[simp, grind =]
theorem rescaledFlow_one (ϕ : Flow ℝ X) : rescaledFlow ϕ 1 = ϕ := by ext t x; simp

/-- Rescaling a flow by $0$ yields the trivial identity flow `Flow.id ℝ X`. -/
@[simp, grind =]
theorem rescaledFlow_zero (ϕ : Flow ℝ X) : rescaledFlow ϕ 0 = Flow.id ℝ X := by ext t x; simp

/-- Iterated time rescaling multiplies the scaling factors. -/
@[simp, grind =]
theorem rescaledFlow_mul (ϕ : Flow ℝ X) (M N : ℝ) :
    rescaledFlow (rescaledFlow ϕ M) N = rescaledFlow ϕ (M * N) := by ext t x; simp [mul_assoc]

/-- For $N \ne 0$, $x$ is stationary for `rescaledFlow ϕ N` iff $x$ is stationary for $\varphi$. -/
theorem isStationaryPt_rescaledFlow_iff {ϕ : Flow ℝ X} {N : ℝ} (hN : N ≠ 0) (x : X) :
    (rescaledFlow ϕ N).IsStationaryPt x ↔ ϕ.IsStationaryPt x := by
  simp only [Flow.isStationaryPt_iff, rescaledFlow_apply]
  exact ⟨fun h t ↦ by rw [← mul_inv_cancel_left₀ hN t]; exact h (N⁻¹ * t), fun h t ↦ h (N * t)⟩

/-- For $N \ne 0$, `rescaledFlow ϕ N` has no fixed points iff $\varphi$ has no fixed points. -/
theorem hasNoFixedPoints_rescaledFlow_iff {ϕ : Flow ℝ X} {N : ℝ} (hN : N ≠ 0) :
    HasNoFixedPoints (rescaledFlow ϕ N) ↔ HasNoFixedPoints ϕ := by
  simp only [HasNoFixedPoints, isStationaryPt_rescaledFlow_iff hN]

/-- For $N \ne 0$, rescaling preserves `HasNoFixedPoints`. -/
theorem HasNoFixedPoints.rescaledFlow {ϕ : Flow ℝ X} (hfix : HasNoFixedPoints ϕ) {N : ℝ}
    (hN : N ≠ 0) : HasNoFixedPoints (rescaledFlow ϕ N) :=
  (hasNoFixedPoints_rescaledFlow_iff hN).mpr hfix

/-- Rescaling the source flow by $N > 0$ preserves `Flow.IsFlowEquivalence`. -/
theorem isFlowEquivalence_rescaledFlow_left {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) {N : ℝ} (hN : 0 < N) :
    Flow.IsFlowEquivalence π (rescaledFlow ϕ N) ψ := by
  rcases hπ with ⟨ρ, hmono, hsurj, hflow⟩
  exact ⟨fun t x ↦ ρ (N * t) x,
    fun x ↦ (hmono x).comp fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hN,
    fun x ↦ (hsurj x).comp fun s ↦ ⟨N⁻¹ * s, mul_inv_cancel_left₀ hN.ne' s⟩,
    fun t x ↦ hflow (N * t) x⟩

/-- Rescaling the target flow by $N > 0$ preserves `Flow.IsFlowEquivalence`. -/
theorem isFlowEquivalence_rescaledFlow_right {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) {N : ℝ} (hN : 0 < N) :
    Flow.IsFlowEquivalence π ϕ (rescaledFlow ψ N) := by
  rcases hπ with ⟨ρ, hmono, hsurj, hflow⟩
  refine ⟨fun t x ↦ ρ t x / N, fun x _ _ hab ↦ div_lt_div_of_pos_right (hmono x hab) hN,
    fun x u ↦ let ⟨t, ht⟩ := hsurj x (u * N)
      ⟨t, by dsimp only at ht ⊢; rw [ht, mul_div_cancel_right₀ u hN.ne']⟩,
    fun t x ↦ by simp only [rescaledFlow_apply, mul_div_cancel₀ _ hN.ne', hflow t x]⟩

/-- Rescaling both $\varphi$ and $\psi$ by $N > 0$ preserves `Flow.IsFlowEquivalence`. -/
theorem isFlowEquivalence_rescaledFlow {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) {N : ℝ} (hN : 0 < N) :
    Flow.IsFlowEquivalence π (rescaledFlow ϕ N) (rescaledFlow ψ N) :=
  isFlowEquivalence_rescaledFlow_right (isFlowEquivalence_rescaledFlow_left hπ hN) hN

end RescaledFlow

/-! ### Canonical normalized time-reparameterization $\theta$ -/

section TimeReparam

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The canonical normalized time-reparameterization $\theta \colon \mathbb{R} \to X \to \mathbb{R}$
induced by a flow equivalence `hπ : Flow.IsFlowEquivalence π ϕ ψ`. -/
noncomputable def timeReparam {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (t : ℝ) (x : X) : ℝ :=
  hπ.choose t x - hπ.choose 0 x

/-- Definitional equality for `timeReparam`. -/
lemma timeReparam_def {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (t : ℝ) (x : X) :
    timeReparam hπ t x = hπ.choose t x - hπ.choose 0 x := rfl

/-- At $t = 0$, the canonical time-reparameterization vanishes: $\theta(0, x) = 0$. -/
@[simp, grind =]
theorem timeReparam_zero {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) : timeReparam hπ 0 x = 0 := sub_self _

/-- For every $x \in X$, $t \mapsto \theta(t, x)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_timeReparam {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    StrictMono fun t : ℝ ↦ timeReparam hπ t x :=
  fun _ _ hab ↦ sub_lt_sub_right (hπ.choose_spec.1 x hab) _

/-- For every $x \in X$, $t \mapsto \theta(t, x)$ is surjective onto $\mathbb{R}$. -/
theorem surjective_timeReparam {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    Surjective fun t : ℝ ↦ timeReparam hπ t x := fun s ↦
  let ⟨t, ht⟩ := hπ.choose_spec.2.1 x (s + hπ.choose 0 x); ⟨t, by simp [timeReparam, ht]⟩

/-- For every $x \in X$, $t \mapsto \theta(t, x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_timeReparam_left {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    Continuous fun t : ℝ ↦ timeReparam hπ t x :=
  (strictMono_timeReparam hπ x).monotone.continuous_of_surjective (surjective_timeReparam hπ x)

/-- Orbit intertwining identity $\psi_{\theta(t, x)}(\pi(x)) = \pi(\varphi_t(x))$. -/
@[simp, grind =]
theorem psi_timeReparam {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (t : ℝ) (x : X) :
    ψ (timeReparam hπ t x) (π x) = π (ϕ t x) := by
  have hflow := hπ.choose_spec.2.2
  have h0 : ψ (hπ.choose 0 x) (π x) = π x := by simpa [ϕ.map_zero_apply] using (hflow 0 x).symm
  have hneg0 : ψ (-hπ.choose 0 x) (π x) = π x :=
    ψ.mem_periods.mp ((ψ.periods (π x)).neg_mem (ψ.mem_periods.mpr h0))
  rw [timeReparam, sub_eq_add_neg, ψ.map_add, hneg0, ← hflow t x]

/-- Positivity characterization $\theta(t, x) > 0 \iff t > 0$. -/
@[simp, grind =]
theorem timeReparam_pos_iff {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (t : ℝ) (x : X) :
    0 < timeReparam hπ t x ↔ 0 < t := by
  simpa only [timeReparam_zero] using (strictMono_timeReparam hπ x).lt_iff_lt (a := 0) (b := t)

/-- Nonnegativity characterization $\theta(t, x) \ge 0 \iff t \ge 0$. -/
@[simp, grind =]
theorem timeReparam_nonneg_iff {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (t : ℝ) (x : X) :
    0 ≤ timeReparam hπ t x ↔ 0 ≤ t := by
  simpa only [timeReparam_zero] using (strictMono_timeReparam hπ x).le_iff_le (a := 0) (b := t)

/-- Negativity characterization $\theta(t, x) < 0 \iff t < 0$. -/
@[simp, grind =]
theorem timeReparam_neg_iff {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (t : ℝ) (x : X) :
    timeReparam hπ t x < 0 ↔ t < 0 := by
  simpa only [timeReparam_zero] using (strictMono_timeReparam hπ x).lt_iff_lt (a := t) (b := 0)

/-- Vanishing characterization $\theta(t, x) = 0 \iff t = 0$. -/
@[simp, grind =]
theorem timeReparam_eq_zero_iff {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (t : ℝ) (x : X) :
    timeReparam hπ t x = 0 ↔ t = 0 := by
  simpa only [timeReparam_zero] using
    (strictMono_timeReparam hπ x).injective.eq_iff (a := t) (b := 0)

/-! ### Free and periodic orbit characterization and uniqueness of $\theta$ -/

private lemma t1Space_of_homeomorph [T1Space Y] (π : X ≃ₜ Y) : T1Space X :=
  ⟨fun x ↦ by
    have hpre : π ⁻¹' {π x} = {x} := by ext z; simp [π.injective.eq_iff]
    rw [← hpre]; exact isClosed_singleton.preimage π.continuous⟩

private lemma t2Space_of_homeomorph [T2Space Y] (π : X ≃ₜ Y) : T2Space X :=
  T2Space.of_injective_continuous π.injective π.continuous

/-- On a $T_1$ space, the orbit map $s \mapsto \psi_s(y)$ at a free (non-stationary, non-periodic)
point $y \in Y$ is injective. -/
theorem injective_orbit_of_not_isPeriodicPoint [T1Space Y] {ψ : Flow ℝ Y} {y : Y}
    (hstat : ¬ ψ.IsStationaryPt y) (hper : ¬ ψ.IsPeriodicPoint y) :
    Injective fun s : ℝ ↦ ψ s y := by
  have hne : ∃ s : ℝ, ψ s y ≠ y := by rwa [Flow.isStationaryPt_iff, not_forall] at hstat
  have hmin : ψ.minimalPeriod y = 0 := by
    by_contra h0
    exact hper ((ψ.isPeriodicPoint_iff_minimalPeriod_pos).mpr
      ((ψ.minimalPeriod_nonneg y).lt_of_ne' h0))
  have hbot : ψ.periods y = ⊥ := by
    rw [ψ.periods_eq_zmultiples_minimalPeriod hne, hmin, AddSubgroup.zmultiples_zero_eq_bot]
  intro s₁ s₂ hs
  dsimp only at hs
  have hsub : ψ (s₁ - s₂) y = y := by
    apply (ψ.toHomeomorph s₂).injective
    change ψ s₂ (ψ (s₁ - s₂) y) = ψ s₂ y
    rw [← ψ.map_add, add_sub_cancel, hs]
  exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp (hbot ▸ ψ.mem_periods.mpr hsub))

/-- At a free (non-periodic) point $x \in X$ of a fixed-point-free flow $\varphi$, $\theta(t, x)$
is the unique real number $s \in \mathbb{R}$ satisfying $\psi_s(\pi(x)) = \pi(\varphi_t(x))$. -/
theorem eq_timeReparam_iff_of_not_isPeriodicPoint [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {x : X}
    (hfree : ¬ ϕ.IsPeriodicPoint x) (t s : ℝ) :
    s = timeReparam hπ t x ↔ ψ s (π x) = π (ϕ t x) := by
  have hfreeY : ¬ ψ.IsPeriodicPoint (π x) := fun hy ↦ hfree ((hπ.isPeriodicPoint_iff x).mpr hy)
  have hinj := injective_orbit_of_not_isPeriodicPoint (hfix.of_isFlowEquivalence hπ (π x)) hfreeY
  exact ⟨fun hs ↦ hs ▸ psi_timeReparam hπ t x,
    fun hs ↦ hinj (hs.trans (psi_timeReparam hπ t x).symm)⟩

private lemma apply_minimalPeriod_eq_of_properties [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ) {x : X} (hper : ϕ.IsPeriodicPoint x)
    {f : ℝ → ℝ} (hf_orbit : ∀ t : ℝ, ψ (f t) (π x) = π (ϕ t x))
    (hf_zero : f 0 = 0) (hf_mono : StrictMono f) (hf_cont : Continuous f) :
    f (ϕ.minimalPeriod x) = ψ.minimalPeriod (π x) := by
  let _ : T1Space X := t1Space_of_homeomorph π
  have hrX : 0 < ϕ.minimalPeriod x := (ϕ.isPeriodicPoint_iff_minimalPeriod_pos).mp hper
  have hrY : 0 < ψ.minimalPeriod (π x) :=
    (ψ.isPeriodicPoint_iff_minimalPeriod_pos).mp ((hπ.isPeriodicPoint_iff x).mp hper)
  have hle : ψ.minimalPeriod (π x) ≤ f (ϕ.minimalPeriod x) :=
    ψ.minimalPeriod_le (by rw [hf_orbit, ϕ.apply_minimalPeriod]) (hf_zero ▸ hf_mono hrX)
  refine le_antisymm ?_ hle
  by_contra hlt; push Not at hlt
  obtain ⟨u, ⟨hu0, hurX⟩, hfu⟩ :=
    isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr hrX.le) (right_mem_Icc.mpr hrX.le)
      hf_cont.continuousOn ⟨hf_zero.symm ▸ hrY.le, hlt.le⟩
  have hu_pos : 0 < u := hu0.lt_of_ne' fun h0 ↦ hrY.ne' (by rw [← hfu, h0, hf_zero])
  have hu_lt : u < ϕ.minimalPeriod x := hurX.lt_of_ne fun heq ↦ hlt.ne (by rw [← hfu, heq])
  exact hu_lt.not_ge (ϕ.minimalPeriod_le
    (π.injective (by rw [← hf_orbit u, hfu, ψ.apply_minimalPeriod])) hu_pos)

private lemma apply_intCast_mul_minimalPeriod_eq_of_properties [T1Space Y] {π : X ≃ₜ Y}
    {ϕ : Flow ℝ X} {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ)
    (hfix : HasNoFixedPoints ϕ) {x : X} (hper : ϕ.IsPeriodicPoint x) {f : ℝ → ℝ}
    (hf_orbit : ∀ t : ℝ, ψ (f t) (π x) = π (ϕ t x))
    (hf_zero : f 0 = 0) (hf_mono : StrictMono f) (hf_cont : Continuous f) (n : ℤ) :
    f ((n : ℝ) * ϕ.minimalPeriod x) = (n : ℝ) * ψ.minimalPeriod (π x) := by
  let _ : T1Space X := t1Space_of_homeomorph π
  have hstep : ∀ m : ℤ, f (((m : ℝ) + 1) * ϕ.minimalPeriod x) =
      f ((m : ℝ) * ϕ.minimalPeriod x) + ψ.minimalPeriod (π x) := by
    intro m
    let g : ℝ → ℝ := fun t ↦ f (t + (m : ℝ) * ϕ.minimalPeriod x) - f ((m : ℝ) * ϕ.minimalPeriod x)
    have hm_per : ϕ ((m : ℝ) * ϕ.minimalPeriod x) x = x := by
      rw [← zsmul_eq_mul]
      exact (ϕ.apply_eq_self_iff_exists_zsmul (hfix.exists_apply_ne x)).mpr ⟨m, rfl⟩
    have hfm_neg : ψ (-f ((m : ℝ) * ϕ.minimalPeriod x)) (π x) = π x :=
      ψ.mem_periods.mp ((ψ.periods (π x)).neg_mem
        (ψ.mem_periods.mpr (by rw [hf_orbit, hm_per])))
    have hg_orbit : ∀ t : ℝ, ψ (g t) (π x) = π (ϕ t x) := fun t ↦ by
      dsimp only [g]; rw [sub_eq_add_neg, ψ.map_add, hfm_neg, hf_orbit, ϕ.map_add, hm_per]
    have hgrX := apply_minimalPeriod_eq_of_properties hπ hper hg_orbit (by simp [g])
      (fun _ _ hab ↦ sub_lt_sub_right (hf_mono (by linarith)) _)
      ((hf_cont.comp (continuous_id.add continuous_const)).sub continuous_const)
    dsimp only [g] at hgrX
    have heq1 : ϕ.minimalPeriod x + (m : ℝ) * ϕ.minimalPeriod x =
        ((m : ℝ) + 1) * ϕ.minimalPeriod x := by ring
    rw [heq1] at hgrX; linarith
  induction n using Int.induction_on with
  | zero => simp [hf_zero]
  | succ k ih =>
    have hk := hstep k; push_cast at ih hk ⊢; rw [hk, ih]; ring
  | pred k ih =>
    have hk := hstep (-(k : ℤ) - 1); push_cast at ih hk ⊢
    have heq : (-(k : ℝ) - 1 + 1) * ϕ.minimalPeriod x = -(k : ℝ) * ϕ.minimalPeriod x := by ring
    rw [heq, ih] at hk; linarith

private lemma orbit_injOn_Ico_minimalPeriod [T1Space Y] {ψ : Flow ℝ Y} {y : Y}
    (hfixY : HasNoFixedPoints ψ) (hperY : ψ.IsPeriodicPoint y) (n : ℤ) :
    InjOn (fun s : ℝ ↦ ψ s y)
      (Ico ((n : ℝ) * ψ.minimalPeriod y) (((n : ℝ) + 1) * ψ.minimalPeriod y)) := by
  have hrY : 0 < ψ.minimalPeriod y := (ψ.isPeriodicPoint_iff_minimalPeriod_pos).mp hperY
  intro s₁ hs₁ s₂ hs₂ hs
  dsimp only at hs
  have hsub : ψ (s₁ - s₂) y = y := by
    apply (ψ.toHomeomorph s₂).injective
    change ψ s₂ (ψ (s₁ - s₂) y) = ψ s₂ y
    rw [← ψ.map_add, add_sub_cancel, hs]
  obtain ⟨k, hk⟩ := (ψ.apply_eq_self_iff_exists_zsmul (hfixY.exists_apply_ne y)).mp hsub
  rw [zsmul_eq_mul] at hk
  have hlt1 : (k : ℝ) * ψ.minimalPeriod y < 1 * ψ.minimalPeriod y := by linarith [hs₁.2, hs₂.1]
  have hgt1 : (-1 : ℝ) * ψ.minimalPeriod y < (k : ℝ) * ψ.minimalPeriod y := by
    linarith [hs₁.1, hs₂.2]
  have hk_lt : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hlt1 hrY.le
  have hk_gt : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right hgt1 hrY.le
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, zero_mul] at hk; linarith

/-- Uniqueness of the canonical time-reparameterization: on a fixed-point-free flow $\varphi$ with
$T_1$ target space $Y$, any continuous strictly increasing function $f \colon \mathbb{R} \to
\mathbb{R}$ satisfying $f(0) = 0$ and $\psi_{f(t)}(\pi(x)) = \pi(\varphi_t(x))$ coincides with
`timeReparam hπ · x`. -/
theorem eq_timeReparam_of_properties [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {x : X} {f : ℝ → ℝ}
    (hf_orbit : ∀ t : ℝ, ψ (f t) (π x) = π (ϕ t x))
    (hf_zero : f 0 = 0) (hf_mono : StrictMono f) (hf_cont : Continuous f) (t : ℝ) :
    f t = timeReparam hπ t x := by
  let _ : T1Space X := t1Space_of_homeomorph π
  by_cases hper : ϕ.IsPeriodicPoint x
  · have hfixY : HasNoFixedPoints ψ := hfix.of_isFlowEquivalence hπ
    have hperY : ψ.IsPeriodicPoint (π x) := (hπ.isPeriodicPoint_iff x).mp hper
    have hrX : 0 < ϕ.minimalPeriod x := (ϕ.isPeriodicPoint_iff_minimalPeriod_pos).mp hper
    let n : ℤ := ⌊t / ϕ.minimalPeriod x⌋
    have hn_le : (n : ℝ) * ϕ.minimalPeriod x ≤ t :=
      (le_div_iff₀ hrX).mp (Int.floor_le (t / ϕ.minimalPeriod x))
    have ht_lt : t < ((n : ℝ) + 1) * ϕ.minimalPeriod x :=
      (div_lt_iff₀ hrX).mp (Int.lt_floor_add_one (t / ϕ.minimalPeriod x))
    have hIco : ∀ {g : ℝ → ℝ}, (∀ u, ψ (g u) (π x) = π (ϕ u x)) → g 0 = 0 →
        StrictMono g → Continuous g →
        g t ∈ Ico ((n : ℝ) * ψ.minimalPeriod (π x)) (((n : ℝ) + 1) * ψ.minimalPeriod (π x)) := by
      intro g hgo hg0 hgm hgc
      have h1 := apply_intCast_mul_minimalPeriod_eq_of_properties hπ hfix hper hgo hg0 hgm hgc n
      have h2 := apply_intCast_mul_minimalPeriod_eq_of_properties hπ hfix hper hgo hg0 hgm hgc
        (n + 1)
      push_cast at h2
      exact ⟨h1 ▸ hgm.monotone hn_le, h2 ▸ hgm ht_lt⟩
    exact orbit_injOn_Ico_minimalPeriod hfixY hperY n
      (hIco hf_orbit hf_zero hf_mono hf_cont)
      (hIco (fun u ↦ psi_timeReparam hπ u x) (timeReparam_zero hπ x)
        (strictMono_timeReparam hπ x) (continuous_timeReparam_left hπ x))
      ((hf_orbit t).trans (psi_timeReparam hπ t x).symm)
  · exact (eq_timeReparam_iff_of_not_isPeriodicPoint hπ hfix hper t (f t)).mpr (hf_orbit t)

/-- On a fixed-point-free flow, $\theta$ maps the minimal period of $x \in X$ to the minimal period
of $\pi(x) \in Y$. -/
theorem timeReparam_minimalPeriod [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) :
    timeReparam hπ (ϕ.minimalPeriod x) x = ψ.minimalPeriod (π x) := by
  let _ : T1Space X := t1Space_of_homeomorph π
  by_cases hper : ϕ.IsPeriodicPoint x
  · exact apply_minimalPeriod_eq_of_properties hπ hper
      (fun u ↦ psi_timeReparam hπ u x) (timeReparam_zero hπ x)
      (strictMono_timeReparam hπ x) (continuous_timeReparam_left hπ x)
  · have hperY : ¬ ψ.IsPeriodicPoint (π x) := fun hy ↦ hper ((hπ.isPeriodicPoint_iff x).mpr hy)
    have hrX : ϕ.minimalPeriod x = 0 := by
      by_contra h0; exact hper ((ϕ.isPeriodicPoint_iff_minimalPeriod_pos).mpr
        ((ϕ.minimalPeriod_nonneg x).lt_of_ne' h0))
    have hrY : ψ.minimalPeriod (π x) = 0 := by
      by_contra h0; exact hperY ((ψ.isPeriodicPoint_iff_minimalPeriod_pos).mpr
        ((ψ.minimalPeriod_nonneg (π x)).lt_of_ne' h0))
    rw [hrX, hrY, timeReparam_zero]

/-- On a fixed-point-free flow, $\theta(n \cdot r(x), x) = n \cdot r(\pi(x))$ for every
$n \in \mathbb{Z}$, where $r(x)$ and $r(\pi(x))$ are the minimal periods under $\varphi, \psi$. -/
theorem timeReparam_intCast_mul_minimalPeriod [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (n : ℤ) (x : X) :
    timeReparam hπ ((n : ℝ) * ϕ.minimalPeriod x) x = (n : ℝ) * ψ.minimalPeriod (π x) := by
  let _ : T1Space X := t1Space_of_homeomorph π
  by_cases hper : ϕ.IsPeriodicPoint x
  · exact apply_intCast_mul_minimalPeriod_eq_of_properties hπ hfix hper
      (fun u ↦ psi_timeReparam hπ u x) (timeReparam_zero hπ x)
      (strictMono_timeReparam hπ x) (continuous_timeReparam_left hπ x) n
  · have hperY : ¬ ψ.IsPeriodicPoint (π x) := fun hy ↦ hper ((hπ.isPeriodicPoint_iff x).mpr hy)
    have hrX : ϕ.minimalPeriod x = 0 := by
      by_contra h0; exact hper ((ϕ.isPeriodicPoint_iff_minimalPeriod_pos).mpr
        ((ϕ.minimalPeriod_nonneg x).lt_of_ne' h0))
    have hrY : ψ.minimalPeriod (π x) = 0 := by
      by_contra h0; exact hperY ((ψ.isPeriodicPoint_iff_minimalPeriod_pos).mpr
        ((ψ.minimalPeriod_nonneg (π x)).lt_of_ne' h0))
    simp [hrX, hrY]

/-! ### Additive cocycle property, rescaling compatibility, and telescopic sums -/

/-- Additive cocycle identity $\theta(t' + t, x) = \theta(t', \varphi_t(x)) + \theta(t, x)$. -/
theorem timeReparam_add [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t' t : ℝ) (x : X) :
    timeReparam hπ (t' + t) x = timeReparam hπ t' (ϕ t x) + timeReparam hπ t x := by
  let f : ℝ → ℝ := fun u ↦ timeReparam hπ (u + t) x - timeReparam hπ t x
  have hf_orbit : ∀ u : ℝ, ψ (f u) (π (ϕ t x)) = π (ϕ u (ϕ t x)) := fun u ↦ by
    dsimp only [f]
    rw [← psi_timeReparam hπ t x, ← ψ.map_add, sub_add_cancel, psi_timeReparam hπ (u + t) x,
      ϕ.map_add]
  have heq := eq_timeReparam_of_properties hπ hfix hf_orbit (by simp [f])
    (fun _ _ hab ↦ sub_lt_sub_right (strictMono_timeReparam hπ x (by linarith)) _)
    (((continuous_timeReparam_left hπ x).comp (continuous_id.add continuous_const)).sub
      continuous_const) t'
  dsimp only [f] at heq; linarith

/-- Negation cocycle identity $\theta(-t, \varphi_t(x)) = -\theta(t, x)$. -/
theorem timeReparam_neg_apply_flow [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t : ℝ) (x : X) :
    timeReparam hπ (-t) (ϕ t x) = -timeReparam hπ t x := by
  have h := timeReparam_add hπ hfix (-t) t x; rw [neg_add_cancel, timeReparam_zero] at h; linarith

/-- Negation identity $\theta(-t, x) = -\theta(t, \varphi_{-t}(x))$. -/
theorem timeReparam_neg [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t : ℝ) (x : X) :
    timeReparam hπ (-t) x = -timeReparam hπ t (ϕ (-t) x) := by
  have h := timeReparam_add hπ hfix t (-t) x; rw [add_neg_cancel, timeReparam_zero] at h; linarith

/-- Difference-shift identity $\theta(t, x) - \theta(t', x) = \theta(t - s, \varphi_s(x)) -
\theta(t' - s, \varphi_s(x))$. -/
theorem timeReparam_sub_timeReparam_eq_shift [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (t t' s : ℝ) (x : X) :
    timeReparam hπ t x - timeReparam hπ t' x =
      timeReparam hπ (t - s) (ϕ s x) - timeReparam hπ (t' - s) (ϕ s x) := by
  have ht := timeReparam_add hπ hfix (t - s) s x
  have ht' := timeReparam_add hπ hfix (t' - s) s x
  rw [sub_add_cancel] at ht ht'; linarith

/-- Single-difference identity $\theta(t, x) - \theta(t', x) = \theta(t - t', \varphi_{t'}(x))$. -/
theorem timeReparam_sub_timeReparam [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t t' : ℝ) (x : X) :
    timeReparam hπ t x - timeReparam hπ t' x = timeReparam hπ (t - t') (ϕ t' x) := by
  simpa using timeReparam_sub_timeReparam_eq_shift hπ hfix t t' t' x

/-- Telescopic sum $\theta(n, x) = \sum_{l = 0}^{n - 1} \theta(1, \varphi_l(x))$ for $n \in
\mathbb{N}$. -/
theorem timeReparam_natCast_eq_sum [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (n : ℕ) (x : X) :
    timeReparam hπ (n : ℝ) x = ∑ l ∈ Finset.range n, timeReparam hπ 1 (ϕ (l : ℝ) x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : ℝ) = 1 + (k : ℝ) := by push_cast; ring
    rw [hcast, timeReparam_add hπ hfix 1 (k : ℝ) x, ih, Finset.sum_range_succ, add_comm]

/-- Compatibility of `timeReparam` with `Flow.reverse`:
$\theta_{\mathrm{rev}}(t, x) = -\theta(-t, x)$. -/
theorem timeReparam_reverse [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t : ℝ) (x : X) :
    timeReparam hπ.reverse t x = -timeReparam hπ (-t) x := by
  have hfix_rev : HasNoFixedPoints ϕ.reverse := fun z hz ↦
    hfix z ((ϕ.isStationaryPt_reverse_iff z).mp hz)
  exact (eq_timeReparam_of_properties hπ.reverse hfix_rev (f := fun u ↦ -timeReparam hπ (-u) x)
    (fun u ↦ by simp [Flow.reverse_apply]) (by simp)
    (fun _ _ hab ↦ neg_lt_neg (strictMono_timeReparam hπ x (neg_lt_neg hab)))
    (((continuous_timeReparam_left hπ x).comp continuous_neg).neg) t).symm

/-- Compatibility of `timeReparam` with rescaling the source flow by $N > 0$. -/
theorem timeReparam_rescaledFlow_left [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {N : ℝ} (hN : 0 < N)
    (hπ_N : Flow.IsFlowEquivalence π (rescaledFlow ϕ N) ψ) (t : ℝ) (x : X) :
    timeReparam hπ_N t x = timeReparam hπ (N * t) x :=
  (eq_timeReparam_of_properties hπ_N (hfix.rescaledFlow hN.ne')
    (f := fun u ↦ timeReparam hπ (N * u) x) (fun _ ↦ by simp) (by simp)
    (fun _ _ hab ↦ strictMono_timeReparam hπ x (mul_lt_mul_of_pos_left hab hN))
    ((continuous_timeReparam_left hπ x).comp (continuous_const.mul continuous_id)) t).symm

/-- Compatibility of `timeReparam` with rescaling the target flow by $N > 0$. -/
theorem timeReparam_rescaledFlow_right [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {N : ℝ} (hN : 0 < N)
    (hπ_N : Flow.IsFlowEquivalence π ϕ (rescaledFlow ψ N)) (t : ℝ) (x : X) :
    timeReparam hπ_N t x = timeReparam hπ t x / N :=
  (eq_timeReparam_of_properties hπ_N hfix (f := fun u ↦ timeReparam hπ u x / N)
    (fun _ ↦ by simp [mul_div_cancel₀ _ hN.ne']) (by simp)
    (fun _ _ hab ↦ div_lt_div_of_pos_right (strictMono_timeReparam hπ x hab) hN)
    ((continuous_timeReparam_left hπ x).div_const N) t).symm

/-- Compatibility of `timeReparam` with simultaneous rescaling by $N > 0$:
$\theta_{\varphi^N, \psi^N}(t, x) = \theta_{\varphi, \psi}(N t, x) / N$. -/
theorem timeReparam_rescaledFlow [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {N : ℝ} (hN : 0 < N)
    (hπ_N : Flow.IsFlowEquivalence π (rescaledFlow ϕ N) (rescaledFlow ψ N)) (t : ℝ) (x : X) :
    timeReparam hπ_N t x = timeReparam hπ (N * t) x / N :=
  (eq_timeReparam_of_properties hπ_N (hfix.rescaledFlow hN.ne')
    (f := fun u ↦ timeReparam hπ (N * u) x / N)
    (fun _ ↦ by simp [mul_div_cancel₀ _ hN.ne']) (by simp)
    (fun _ _ hab ↦
      div_lt_div_of_pos_right (strictMono_timeReparam hπ x (mul_lt_mul_of_pos_left hab hN)) hN)
    (((continuous_timeReparam_left hπ x).comp (continuous_const.mul continuous_id)).div_const N)
    t).symm

/-! ### Inverse time-reparameterization identities -/

/-- Forward-inverse cancellation $\tau(\theta(t, x), \pi(x)) = t$ between $\theta$ and $\tau$. -/
@[grind =]
theorem timeReparam_symm_timeReparam [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t : ℝ) (x : X) :
    timeReparam hπ.symm (timeReparam hπ t x) (π x) = t := by
  let _ : T1Space X := t1Space_of_homeomorph π
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun u : ℝ ↦ timeReparam hπ u x)
    (strictMono_timeReparam hπ x) (surjective_timeReparam hπ x)
  have he_symm : ∀ s : ℝ, e.symm s = timeReparam hπ.symm s (π x) := by
    refine eq_timeReparam_of_properties hπ.symm (hfix.of_isFlowEquivalence hπ) (x := π x)
      (f := fun s ↦ e.symm s) (fun s ↦ ?_) ?_ e.symm.strictMono e.symm.continuous
    · apply π.injective
      rw [π.symm_apply_apply, π.apply_symm_apply, ← psi_timeReparam hπ (e.symm s) x]
      have hs : timeReparam hπ (e.symm s) x = s := e.apply_symm_apply s; rw [hs]
    · exact e.symm_apply_eq.mpr (timeReparam_zero hπ x).symm
  simpa [e] using (he_symm (e t)).symm

/-- Inverse-forward cancellation $\theta(\tau(s, \pi(x)), x) = s$ between $\theta$ and $\tau$. -/
@[grind =]
theorem timeReparam_timeReparam_symm [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (s : ℝ) (x : X) :
    timeReparam hπ (timeReparam hπ.symm s (π x)) x = s :=
  (strictMono_timeReparam hπ.symm (π x)).injective
    (timeReparam_symm_timeReparam hπ hfix (timeReparam hπ.symm s (π x)) x)

/-- Forward-inverse cancellation at $y \in Y$: $\tau(\theta(t, \pi^{-1}(y)), y) = t$. -/
@[grind =]
theorem timeReparam_symm_timeReparam_symm [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t : ℝ) (y : Y) :
    timeReparam hπ.symm (timeReparam hπ t (π.symm y)) y = t := by
  simpa only [π.apply_symm_apply] using timeReparam_symm_timeReparam hπ hfix t (π.symm y)

/-- Inverse-forward cancellation at $y \in Y$: $\theta(\tau(s, y), \pi^{-1}(y)) = s$. -/
@[grind =]
theorem timeReparam_timeReparam_symm_symm [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (s : ℝ) (y : Y) :
    timeReparam hπ (timeReparam hπ.symm s y) (π.symm y) = s := by
  simpa only [π.apply_symm_apply] using timeReparam_timeReparam_symm hπ hfix s (π.symm y)

/-! ### Joint continuity of $\theta \colon \mathbb{R} \times X \to \mathbb{R}$ -/

private lemma exists_pos_no_return_le [T1Space Y] {ψ : Flow ℝ Y} (hfixY : HasNoFixedPoints ψ)
    (y₀ : Y) : ∃ η₀ > 0, ∀ s : ℝ, s ≠ 0 → |s| ≤ η₀ → ψ s y₀ ≠ y₀ := by
  by_cases hper : ψ.IsPeriodicPoint y₀
  · have hrY : 0 < ψ.minimalPeriod y₀ := (ψ.isPeriodicPoint_iff_minimalPeriod_pos).mp hper
    refine ⟨ψ.minimalPeriod y₀ / 2, half_pos hrY, fun s hs0 hsle hpsy ↦ hs0 ?_⟩
    obtain ⟨k, hk⟩ := (ψ.apply_eq_self_iff_exists_zsmul (hfixY.exists_apply_ne y₀)).mp hpsy
    rw [zsmul_eq_mul] at hk
    have h1 : |s| = |(k : ℝ)| * ψ.minimalPeriod y₀ := by rw [← hk, abs_mul, abs_of_pos hrY]
    have hk_abs : |(k : ℝ)| < 1 :=
      lt_of_mul_lt_mul_right (show |(k : ℝ)| * ψ.minimalPeriod y₀ < 1 * ψ.minimalPeriod y₀ by
        linarith) hrY.le
    have hk_lt : k < 1 := by exact_mod_cast (abs_lt.mp hk_abs).2
    have hk_gt : -1 < k := by exact_mod_cast (abs_lt.mp hk_abs).1
    have hk0 : k = 0 := by omega
    rw [← hk, hk0, Int.cast_zero, zero_mul]
  · exact ⟨1, zero_lt_one, fun s hs0 _ hpsy ↦ hs0
      (injective_orbit_of_not_isPeriodicPoint (hfixY y₀) hper
        (hpsy.trans (ψ.map_zero_apply y₀).symm))⟩

private lemma eventually_timeReparam_lt_add [T2Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : X} {η₀ : ℝ}
    (hη₀_ret : ∀ s : ℝ, s ≠ 0 → |s| ≤ η₀ → ψ s (π x₀) ≠ π x₀)
    (ht₀_small : timeReparam hπ t₀ x₀ ≤ η₀ / 2) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ η₀ / 2) :
    ∀ᶠ p : ℝ × X in 𝓝 (t₀, x₀), timeReparam hπ p.1 p.2 < timeReparam hπ t₀ x₀ + ε := by
  by_contra hnot; rw [Filter.not_eventually] at hnot
  set s₀ := timeReparam hπ t₀ x₀
  have hs₀_nonneg : 0 ≤ s₀ := (timeReparam_nonneg_iff hπ t₀ x₀).mpr ht₀
  have hs₀ε_pos : 0 < s₀ + ε := add_pos_of_nonneg_of_pos hs₀_nonneg hε_pos
  let S : Set (ℝ × X) := {p : ℝ × X | p.1 ≤ t₀ + 1 ∧ s₀ + ε ≤ timeReparam hπ p.1 p.2}
  have hlt_nhds : {p : ℝ × X | p.1 ≤ t₀ + 1} ∈ 𝓝 (t₀, x₀) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Iic_mem_nhds (by linarith))
  have hfreqS : ∃ᶠ p : ℝ × X in 𝓝 (t₀, x₀), p ∈ S :=
    (hnot.and_eventually hlt_nhds).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, le_of_not_gt h1⟩
  have hexU : ∀ p : ℝ × X, p ∈ S →
      ∃ u ∈ Icc 0 (t₀ + 1), u ≤ p.1 ∧ timeReparam hπ u p.2 = s₀ + ε := by
    intro p ⟨hp1, hp2⟩
    have hp_pos : 0 < p.1 := (timeReparam_pos_iff hπ p.1 p.2).mp (hs₀ε_pos.trans_le hp2)
    obtain ⟨u, ⟨hu0, hup⟩, hθu⟩ :=
      isPreconnected_Icc.intermediate_value (left_mem_Icc.mpr hp_pos.le)
        (right_mem_Icc.mpr hp_pos.le) (continuous_timeReparam_left hπ p.2).continuousOn
        ⟨by simpa only [timeReparam_zero] using hs₀ε_pos.le, hp2⟩
    exact ⟨u, ⟨hu0, hup.trans hp1⟩, hup, hθu⟩
  classical
  let chooseU : ℝ × X → ℝ := fun p ↦ if hp : p ∈ S then (hexU p hp).choose else 0
  let l : Filter (ℝ × X) := 𝓝 (t₀, x₀) ⊓ 𝓟 S
  have hl_ne : l.NeBot := (clusterPt_principal_iff_frequently.mpr hfreqS).neBot
  have hev_mem : ∀ᶠ p : ℝ × X in l, chooseU p ∈ Icc 0 (t₀ + 1) :=
    Filter.mem_inf_of_right fun p hp ↦ by
      change (if hp' : p ∈ S then (hexU p hp').choose else 0) ∈ Icc 0 (t₀ + 1)
      split_ifs; exact (hexU p hp).choose_spec.1
  obtain ⟨uStar, huStar_mem, huStar_cl⟩ :=
    isCompact_Icc.exists_mapClusterPt (tendsto_principal.mpr hev_mem)
  have hpair_cl : MapClusterPt (uStar, (t₀, x₀)) l (fun p ↦ (chooseU p, p)) := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
    rcases hU with ⟨V, hV, W, hW, hVW⟩
    exact ((mapClusterPt_iff_frequently.mp huStar_cl V hV).and_eventually
      (mem_inf_of_left hW)).mono fun _ hp ↦ hVW hp
  have huStar_le : uStar ≤ t₀ :=
    (isClosed_le continuous_fst (continuous_fst.comp continuous_snd)).mem_of_mapClusterPt hpair_cl
      (Filter.mem_inf_of_right fun p hp ↦ by
        change (if hp' : p ∈ S then (hexU p hp').choose else 0) ≤ p.1
        split_ifs; exact (hexU p hp).choose_spec.2.1)
  have heqY : π (ϕ uStar x₀) = ψ (s₀ + ε) (π x₀) := by
    have hcl_eq : IsClosed {q : ℝ × (ℝ × X) | π (ϕ q.1 q.2.2) = ψ (s₀ + ε) (π q.2.2)} :=
      isClosed_eq
        (π.continuous.comp (ϕ.continuous continuous_fst (continuous_snd.comp continuous_snd)))
        ((ψ.continuous_toFun (s₀ + ε)).comp (π.continuous.comp
          (continuous_snd.comp continuous_snd)))
    refine hcl_eq.mem_of_mapClusterPt hpair_cl (Filter.mem_inf_of_right fun p hp ↦ ?_)
    have hθu : timeReparam hπ (chooseU p) p.2 = s₀ + ε := by
      change timeReparam hπ (if hp' : p ∈ S then (hexU p hp').choose else 0) p.2 = s₀ + ε
      split_ifs; exact (hexU p hp).choose_spec.2.2
    change π (ϕ (chooseU p) p.2) = ψ (s₀ + ε) (π p.2)
    rw [← hθu, psi_timeReparam]
  have hθu_nonneg : 0 ≤ timeReparam hπ uStar x₀ :=
    (timeReparam_nonneg_iff hπ uStar x₀).mpr huStar_mem.1
  have hθu_le_s₀ : timeReparam hπ uStar x₀ ≤ s₀ :=
    (strictMono_timeReparam hπ x₀).monotone huStar_le
  have hdiff_pos : 0 < s₀ + ε - timeReparam hπ uStar x₀ := by linarith
  have hdiff_le : |s₀ + ε - timeReparam hπ uStar x₀| ≤ η₀ := by
    rw [abs_of_pos hdiff_pos]; linarith
  have hret : ψ (s₀ + ε - timeReparam hπ uStar x₀) (π x₀) = π x₀ := by
    apply (ψ.toHomeomorph (timeReparam hπ uStar x₀)).injective
    change ψ (timeReparam hπ uStar x₀) (ψ (s₀ + ε - timeReparam hπ uStar x₀) (π x₀)) =
      ψ (timeReparam hπ uStar x₀) (π x₀)
    rw [← ψ.map_add, add_sub_cancel, ← heqY, psi_timeReparam]
  exact hη₀_ret _ hdiff_pos.ne' hdiff_le hret

private lemma continuousAt_timeReparam_zero [T2Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (x₀ : X) :
    ContinuousAt (fun p : ℝ × X ↦ timeReparam hπ p.1 p.2) (0, x₀) := by
  obtain ⟨η₀, hη₀_pos, hη₀_ret⟩ := exists_pos_no_return_le (hfix.of_isFlowEquivalence hπ) (π x₀)
  have hη₀_rev : ∀ s : ℝ, s ≠ 0 → |s| ≤ η₀ → ψ.reverse s (π x₀) ≠ π x₀ := fun s hs0 hsle ↦ by
    rw [Flow.reverse_apply]
    exact hη₀_ret (-s) (neg_ne_zero.mpr hs0) (by simpa only [abs_neg] using hsle)
  rw [ContinuousAt, timeReparam_zero, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · let ε := min (-b) (η₀ / 2)
    have hε_pos : 0 < ε := lt_min (neg_pos.mpr hb) (half_pos hη₀_pos)
    have hrev := eventually_timeReparam_lt_add hπ.reverse le_rfl hη₀_rev
      (by simp only [timeReparam_zero]; linarith) hε_pos (min_le_right _ _)
    have hneg_cont : Continuous fun p : ℝ × X ↦ (-p.1, p.2) :=
      (continuous_neg.comp continuous_fst).prodMk continuous_snd
    have hp0 : (-(0 : ℝ), x₀) = ((0 : ℝ), x₀) := by simp
    filter_upwards [hneg_cont.continuousAt.preimage_mem_nhds (hp0 ▸ hrev)] with p hp
    change timeReparam hπ.reverse (-p.1) p.2 < timeReparam hπ.reverse 0 x₀ + ε at hp
    rw [timeReparam_reverse hπ hfix, neg_neg, timeReparam_zero, zero_add] at hp
    linarith [show ε ≤ -b from min_le_left _ _]
  · let ε := min b (η₀ / 2)
    have hε_pos : 0 < ε := lt_min hb (half_pos hη₀_pos)
    have hev := eventually_timeReparam_lt_add hπ le_rfl hη₀_ret
      (by simp only [timeReparam_zero]; linarith) hε_pos (min_le_right _ _)
    filter_upwards [hev] with p hp
    rw [timeReparam_zero, zero_add] at hp
    linarith [show ε ≤ b from min_le_left _ _]

private lemma continuousAt_timeReparam_snd_of_small [T2Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {x₀ : X}
    {ηX ηY : ℝ} (hηX_pos : 0 < ηX) (hηY_pos : 0 < ηY)
    (hηX_ret : ∀ t : ℝ, t ≠ 0 → |t| ≤ ηX → ϕ t x₀ ≠ x₀)
    (hηY_ret : ∀ s : ℝ, s ≠ 0 → |s| ≤ ηY → ψ s (π x₀) ≠ π x₀)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ ηX / 2)
    (hs₀_le : timeReparam hπ t₀ x₀ ≤ ηY / 2) :
    ContinuousAt (fun x : X ↦ timeReparam hπ t₀ x) x₀ := by
  let _ : T2Space X := t2Space_of_homeomorph π
  set s₀ := timeReparam hπ t₀ x₀
  have hs₀_pos : 0 < s₀ := (timeReparam_pos_iff hπ t₀ x₀).mpr ht₀_pos
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · let ε := min ((s₀ - b) / 2) (s₀ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos (sub_pos.mpr hb)) (half_pos hs₀_pos)
    let s₁ := s₀ - ε
    have hs₁_pos : 0 < s₁ := by linarith [show ε ≤ s₀ / 2 from min_le_right _ _]
    let t₁ := timeReparam hπ.symm s₁ (π x₀)
    have ht₁_lt : t₁ < t₀ := by
      conv_rhs => rw [← timeReparam_symm_timeReparam hπ hfix t₀ x₀]
      exact strictMono_timeReparam hπ.symm (π x₀) (sub_lt_self s₀ hε_pos)
    have hηX_symm : ∀ t : ℝ, t ≠ 0 → |t| ≤ ηX → ϕ t (π.symm (π x₀)) ≠ π.symm (π x₀) := by
      simpa only [π.symm_apply_apply] using hηX_ret
    let δ := min ((t₀ - t₁) / 2) (ηX / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr ht₁_lt)) (half_pos hηX_pos)
    have hsymm_ev := eventually_timeReparam_lt_add hπ.symm hs₁_pos.le hηX_symm
      (ht₁_lt.le.trans ht₀_le) hδ_pos (min_le_right _ _)
    have hmap : Continuous fun x : X ↦ (s₁, π x) := continuous_const.prodMk π.continuous
    filter_upwards [hmap.continuousAt.preimage_mem_nhds hsymm_ev] with x hx
    change timeReparam hπ.symm s₁ (π x) < t₁ + δ at hx
    have hlt_t₀ : timeReparam hπ.symm s₁ (π x) < t₀ := by
      linarith [show δ ≤ (t₀ - t₁) / 2 from min_le_left _ _]
    have hmono := strictMono_timeReparam hπ x hlt_t₀
    dsimp only at hmono
    rw [timeReparam_timeReparam_symm hπ hfix s₁ x] at hmono
    linarith [show ε ≤ (s₀ - b) / 2 from min_le_left _ _]
  · let ε := min (b - s₀) (ηY / 2)
    have hε_pos : 0 < ε := lt_min (sub_pos.mpr hb) (half_pos hηY_pos)
    have hev := eventually_timeReparam_lt_add hπ ht₀_pos.le hηY_ret hs₀_le hε_pos
      (min_le_right _ _)
    have hmap : Continuous fun x : X ↦ (t₀, x) := continuous_const.prodMk continuous_id
    filter_upwards [hmap.continuousAt.preimage_mem_nhds hev] with x hx
    change timeReparam hπ t₀ x < s₀ + ε at hx
    linarith [show ε ≤ b - s₀ from min_le_left _ _]

private lemma exists_pos_increment_le_on_Icc {f : ℝ → ℝ} (hf : Continuous f) {T δ : ℝ}
    (hδ : 0 < δ) :
    ∃ r > 0, ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → |a - b| ≤ r → |f a - f b| ≤ δ := by
  have hF : Continuous fun q : ℝ × ℝ ↦ |f q.1 - f q.2| :=
    continuous_abs.comp ((hf.comp continuous_fst).sub (hf.comp continuous_snd))
  let C : Set (ℝ × ℝ) := (Icc 0 T ×ˢ Icc 0 T) ∩ {q : ℝ × ℝ | δ ≤ |f q.1 - f q.2|}
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const hF)
  rcases C.eq_empty_or_nonempty with hC_emp | hC_ne
  · refine ⟨1, zero_lt_one, fun a b ha hb _ ↦ le_of_lt (lt_of_not_ge fun hge ↦ ?_)⟩
    have hmem : (a, b) ∈ C := ⟨⟨ha, hb⟩, hge⟩; rw [hC_emp] at hmem; exact hmem.elim
  · obtain ⟨q₀, hq₀C, hmin⟩ := hC.exists_isMinOn hC_ne
      (continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousOn
    have hge_q₀ : δ ≤ |f q₀.1 - f q₀.2| := hq₀C.2
    have hpos : 0 < |q₀.1 - q₀.2| := abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ by
      rw [heq, sub_self, abs_zero] at hge_q₀; linarith)
    refine ⟨|q₀.1 - q₀.2| / 2, half_pos hpos,
      fun a b ha hb hab ↦ le_of_lt (lt_of_not_ge fun hge ↦ ?_)⟩
    have hle : |q₀.1 - q₀.2| ≤ |a - b| := isMinOn_iff.mp hmin (a, b) ⟨⟨ha, hb⟩, hge⟩
    linarith

private lemma continuousAt_timeReparam_snd_pos [T2Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : X) :
    ContinuousAt (fun x : X ↦ timeReparam hπ t₀ x) x₀ := by
  let _ : T2Space X := t2Space_of_homeomorph π
  obtain ⟨ηX, hηX_pos, hηX_ret⟩ := exists_pos_no_return_le hfix x₀
  obtain ⟨ηY, hηY_pos, hηY_ret⟩ := exists_pos_no_return_le (hfix.of_isFlowEquivalence hπ) (π x₀)
  obtain ⟨r, hr_pos, hr_osc⟩ :=
    exists_pos_increment_le_on_Icc (continuous_timeReparam_left hπ x₀) (T := t₀) (half_pos hηY_pos)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (t₀ / min r (ηX / 2))
  have hmin_pos : 0 < min r (ηX / 2) := lt_min hr_pos (half_pos hηX_pos)
  have hN_pos : 0 < (N : ℝ) := (div_pos ht₀ hmin_pos).trans hN_gt
  let h : ℝ := t₀ / (N : ℝ)
  have hh_pos : 0 < h := div_pos ht₀ hN_pos
  have hh_le_min : h ≤ min r (ηX / 2) :=
    (div_le_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ hmin_pos).mp hN_gt])
  have hstep_cont : ∀ k : ℕ, k < N →
      ContinuousAt (fun x : X ↦ timeReparam hπ h (ϕ ((k : ℝ) * h) x)) x₀ := by
    intro k hk
    let sk := (k : ℝ) * h
    have hsk_nonneg : 0 ≤ sk := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
    have hsk_add_le : sk + h ≤ t₀ := by
      have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      calc (k : ℝ) * h + h = ((k : ℝ) + 1) * (t₀ / (N : ℝ)) := by ring
        _ ≤ (N : ℝ) * (t₀ / (N : ℝ)) := mul_le_mul_of_nonneg_right hk1 hh_pos.le
        _ = t₀ := mul_div_cancel₀ t₀ hN_pos.ne'
    have hηX_k : ∀ t : ℝ, t ≠ 0 → |t| ≤ ηX → ϕ t (ϕ sk x₀) ≠ ϕ sk x₀ := fun t ht0 htle heq ↦
      hηX_ret t ht0 htle ((ϕ.toHomeomorph sk).injective (by rwa [ϕ.apply_comm] at heq))
    have hηY_k : ∀ s : ℝ, s ≠ 0 → |s| ≤ ηY → ψ s (π (ϕ sk x₀)) ≠ π (ϕ sk x₀) :=
      fun s hs0 hsle heq ↦ hηY_ret s hs0 hsle ((ψ.toHomeomorph (timeReparam hπ sk x₀)).injective
        (by rwa [← psi_timeReparam hπ sk x₀, ψ.apply_comm] at heq))
    have hθh_le : timeReparam hπ h (ϕ sk x₀) ≤ ηY / 2 := by
      have hdiff := timeReparam_add hπ hfix h sk x₀
      rw [add_comm h sk] at hdiff
      have hosc := hr_osc (sk + h) sk ⟨by linarith, hsk_add_le⟩ ⟨hsk_nonneg, by linarith⟩
        (by rw [add_sub_cancel_left, abs_of_pos hh_pos]; exact hh_le_min.trans (min_le_left _ _))
      rw [abs_of_nonneg (by linarith [(timeReparam_pos_iff hπ h (ϕ sk x₀)).mpr hh_pos])] at hosc
      linarith
    exact (continuousAt_timeReparam_snd_of_small hπ hfix hηX_pos hηY_pos hηX_k hηY_k
      hh_pos (hh_le_min.trans (min_le_right _ _)) hθh_le).comp (ϕ.continuous_toFun sk).continuousAt
  have hsum_eq : ∀ x : X,
      timeReparam hπ t₀ x = ∑ k ∈ Finset.range N, timeReparam hπ h (ϕ ((k : ℝ) * h) x) := by
    intro x
    rw [(mul_div_cancel₀ t₀ hN_pos.ne').symm]
    have hrec : ∀ m : ℕ, timeReparam hπ ((m : ℝ) * h) x =
        ∑ k ∈ Finset.range m, timeReparam hπ h (ϕ ((k : ℝ) * h) x) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hm_cast : ((m + 1 : ℕ) : ℝ) * h = h + (m : ℝ) * h := by push_cast; ring
        rw [hm_cast, timeReparam_add hπ hfix h ((m : ℝ) * h) x, ih, Finset.sum_range_succ, add_comm]
    exact hrec N
  have hsum_cont : ∀ m : ℕ, m ≤ N → ContinuousAt
      (fun x : X ↦ ∑ k ∈ Finset.range m, timeReparam hπ h (ϕ ((k : ℝ) * h) x)) x₀ := by
    intro m hm; induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuousAt_const
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ih (Nat.le_of_succ_le hm)).add (hstep_cont m (Nat.lt_of_succ_le hm))
  simp_rw [hsum_eq]; exact hsum_cont N le_rfl

private lemma continuousAt_timeReparam_snd [T2Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t₀ : ℝ) (x₀ : X) :
    ContinuousAt (fun x : X ↦ timeReparam hπ t₀ x) x₀ := by
  rcases lt_trichotomy 0 t₀ with ht₀ | rfl | ht₀
  · exact continuousAt_timeReparam_snd_pos hπ hfix ht₀ x₀
  · simp only [timeReparam_zero]; exact continuousAt_const
  · have heq : (fun x : X ↦ timeReparam hπ t₀ x) =
        fun x : X ↦ -timeReparam hπ (-t₀) (ϕ t₀ x) := by
      ext x; simpa only [neg_neg] using timeReparam_neg hπ hfix (-t₀) x
    rw [heq]
    exact ((continuousAt_timeReparam_snd_pos hπ hfix (neg_pos.mpr ht₀) (ϕ t₀ x₀)).comp
      (ϕ.continuous_toFun t₀).continuousAt).neg

/-- Joint continuity of the canonical time-reparameterization
$\theta \colon \mathbb{R} \times X \to \mathbb{R}$ for fixed-point-free flows on Hausdorff
spaces. -/
theorem continuous_timeReparam [T2Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    Continuous fun p : ℝ × X ↦ timeReparam hπ p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have heq : (fun p : ℝ × X ↦ timeReparam hπ p.1 p.2) =
      fun p : ℝ × X ↦ timeReparam hπ (p.1 - t₀) (ϕ t₀ p.2) + timeReparam hπ t₀ p.2 := by
    ext ⟨t, x⟩; simpa only [sub_add_cancel] using timeReparam_add hπ hfix (t - t₀) t₀ x
  rw [heq]
  let F : ℝ × X → ℝ := fun q ↦ timeReparam hπ q.1 q.2
  let G : ℝ × X → ℝ × X := fun p ↦ (p.1 - t₀, ϕ t₀ p.2)
  have hG : Continuous G :=
    (continuous_fst.sub continuous_const).prodMk ((ϕ.continuous_toFun t₀).comp continuous_snd)
  have h0 : ContinuousAt F (G (t₀, x₀)) := by
    dsimp only [G]; rw [sub_self]; exact continuousAt_timeReparam_zero hπ hfix (ϕ t₀ x₀)
  have hfirst : ContinuousAt (fun p : ℝ × X ↦ timeReparam hπ (p.1 - t₀) (ϕ t₀ p.2)) (t₀, x₀) :=
    ContinuousAt.comp (g := F) (f := G) h0 hG.continuousAt
  have hsecond : ContinuousAt (fun p : ℝ × X ↦ timeReparam hπ t₀ p.2) (t₀, x₀) :=
    ContinuousAt.comp (g := fun x : X ↦ timeReparam hπ t₀ x) (f := Prod.snd)
      (continuousAt_timeReparam_snd hπ hfix t₀ x₀) continuous_snd.continuousAt
  exact hfirst.add hsecond

/-- For every fixed $t \in \mathbb{R}$, $x \mapsto \theta(t, x)$ is continuous on $X$. -/
theorem continuous_timeReparam_right [T2Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t : ℝ) :
    Continuous fun x : X ↦ timeReparam hπ t x :=
  (continuous_timeReparam hπ hfix).comp (Continuous.prodMk_right t)

end TimeReparam

/-! ### Extrema $m$, $M$, ergodic bounds, and rescaled-flow bounds -/

section ReparamExtrema

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Minimum time-reparameterization rate $m = \inf_{x \in X} \theta(1, x)$ at unit time. -/
noncomputable def reparamMin {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) : ℝ :=
  sInf (Set.range fun x : X ↦ timeReparam hπ 1 x)

/-- Definitional equality for `reparamMin`. -/
lemma reparamMin_def {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) :
    reparamMin hπ = sInf (Set.range fun x : X ↦ timeReparam hπ 1 x) := rfl

/-- Maximum time-reparameterization rate $M = \sup_{x \in X} \theta(1, x)$ at unit time. -/
noncomputable def reparamMax {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) : ℝ :=
  sSup (Set.range fun x : X ↦ timeReparam hπ 1 x)

/-- Definitional equality for `reparamMax`. -/
lemma reparamMax_def {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) :
    reparamMax hπ = sSup (Set.range fun x : X ↦ timeReparam hπ 1 x) := rfl

/-- On a compact nonempty space $X$, `reparamMin hπ` is attained at some point $x_{\min} \in X$. -/
theorem exists_timeReparam_one_eq_reparamMin [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ∃ x : X, timeReparam hπ 1 x = reparamMin hπ := by
  obtain ⟨x₀, _, hx₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_timeReparam_right hπ hfix 1).continuousOn
  have hle : ∀ x : X, timeReparam hπ 1 x₀ ≤ timeReparam hπ 1 x :=
    fun x ↦ isMinOn_iff.mp hx₀_min x (mem_univ x)
  refine ⟨x₀, le_antisymm (le_csInf (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hle x))
    (csInf_le ⟨timeReparam hπ 1 x₀, by rintro _ ⟨x, rfl⟩; exact hle x⟩ (mem_range_self x₀))⟩

/-- On a compact nonempty space $X$, `reparamMax hπ` is attained at some point $x_{\max} \in X$. -/
theorem exists_timeReparam_one_eq_reparamMax [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    ∃ x : X, timeReparam hπ 1 x = reparamMax hπ := by
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_timeReparam_right hπ hfix 1).continuousOn
  have hge : ∀ x : X, timeReparam hπ 1 x ≤ timeReparam hπ 1 x₀ :=
    fun x ↦ isMaxOn_iff.mp hx₀_max x (mem_univ x)
  refine ⟨x₀, le_antisymm
    (le_csSup ⟨timeReparam hπ 1 x₀, by rintro _ ⟨x, rfl⟩; exact hge x⟩ (mem_range_self x₀))
    (csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hge x))⟩

/-- Pointwise lower bound $m \le \theta(1, x)$ on a compact nonempty space. -/
theorem reparamMin_le_timeReparam_one [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (x : X) :
    reparamMin hπ ≤ timeReparam hπ 1 x :=
  let _ : Nonempty X := ⟨x⟩
  csInf_le (isCompact_range (continuous_timeReparam_right hπ hfix 1)).bddBelow (mem_range_self x)

/-- Pointwise upper bound $\theta(1, x) \le M$ on a compact nonempty space. -/
theorem timeReparam_one_le_reparamMax [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (x : X) :
    timeReparam hπ 1 x ≤ reparamMax hπ :=
  let _ : Nonempty X := ⟨x⟩
  le_csSup (isCompact_range (continuous_timeReparam_right hπ hfix 1)).bddAbove (mem_range_self x)

/-- Strict positivity $0 < m$ on a compact nonempty space. -/
theorem reparamMin_pos [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) : 0 < reparamMin hπ := by
  obtain ⟨x₀, hx₀⟩ := exists_timeReparam_one_eq_reparamMin hπ hfix
  rw [← hx₀, timeReparam_pos_iff]; exact zero_lt_one

/-- Comparison $m \le M$ between the minimum and maximum unit-time reparameterizations. -/
theorem reparamMin_le_reparamMax [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) :
    reparamMin hπ ≤ reparamMax hπ :=
  let ⟨x₀⟩ := ‹Nonempty X›
  (reparamMin_le_timeReparam_one hπ hfix x₀).trans (timeReparam_one_le_reparamMax hπ hfix x₀)

/-- Strict positivity $0 < M$ on a compact nonempty space. -/
theorem reparamMax_pos [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) : 0 < reparamMax hπ :=
  (reparamMin_pos hπ hfix).trans_le (reparamMin_le_reparamMax hπ hfix)

/-- Unit-step difference lower bound $m \le \theta(t, x) - \theta(t - 1, x)$. -/
theorem reparamMin_le_timeReparam_sub_pred [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t : ℝ) (x : X) :
    reparamMin hπ ≤ timeReparam hπ t x - timeReparam hπ (t - 1) x := by
  rw [timeReparam_sub_timeReparam hπ hfix t (t - 1) x, sub_sub_cancel]
  exact reparamMin_le_timeReparam_one hπ hfix (ϕ (t - 1) x)

/-- Unit-step difference upper bound $\theta(t, x) - \theta(t - 1, x) \le M$. -/
theorem timeReparam_sub_pred_le_reparamMax [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (t : ℝ) (x : X) :
    timeReparam hπ t x - timeReparam hπ (t - 1) x ≤ reparamMax hπ := by
  rw [timeReparam_sub_timeReparam hπ hfix t (t - 1) x, sub_sub_cancel]
  exact timeReparam_one_le_reparamMax hπ hfix (ϕ (t - 1) x)

/-- Multiplied lower bound $n \cdot m \le \theta(n, x)$ for all $n \in \mathbb{N}$ and $x \in X$. -/
theorem mul_reparamMin_le_timeReparam_natCast [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (n : ℕ) (x : X) :
    (n : ℝ) * reparamMin hπ ≤ timeReparam hπ (n : ℝ) x := by
  rw [timeReparam_natCast_eq_sum hπ hfix n x]
  simpa [nsmul_eq_mul] using
    Finset.sum_le_sum fun l (_ : l ∈ Finset.range n) ↦
      reparamMin_le_timeReparam_one hπ hfix (ϕ (l : ℝ) x)

/-- Commuted lower bound $m \cdot n \le \theta(n, x)$ for all $n \in \mathbb{N}$ and $x \in X$. -/
theorem reparamMin_mul_le_timeReparam_natCast [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (n : ℕ) (x : X) :
    reparamMin hπ * (n : ℝ) ≤ timeReparam hπ (n : ℝ) x := by
  rw [mul_comm]; exact mul_reparamMin_le_timeReparam_natCast hπ hfix n x

/-- Multiplied upper bound $\theta(n, x) \le n \cdot M$ for all $n \in \mathbb{N}$ and $x \in X$. -/
theorem timeReparam_natCast_le_mul_reparamMax [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (n : ℕ) (x : X) :
    timeReparam hπ (n : ℝ) x ≤ (n : ℝ) * reparamMax hπ := by
  rw [timeReparam_natCast_eq_sum hπ hfix n x]
  simpa [nsmul_eq_mul] using
    Finset.sum_le_sum fun l (_ : l ∈ Finset.range n) ↦
      timeReparam_one_le_reparamMax hπ hfix (ϕ (l : ℝ) x)

/-- Commuted upper bound $\theta(n, x) \le M \cdot n$ for all $n \in \mathbb{N}$ and $x \in X$. -/
theorem timeReparam_natCast_le_reparamMax_mul [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (n : ℕ) (x : X) :
    timeReparam hπ (n : ℝ) x ≤ reparamMax hπ * (n : ℝ) := by
  rw [mul_comm]; exact timeReparam_natCast_le_mul_reparamMax hπ hfix n x

/-- Uniform two-sided average bound $m \le \theta(n, x) / n \le M$ for $n > 0$ and $x \in X$. -/
theorem reparamMin_le_timeReparam_div_le_reparamMax [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {n : ℕ} (hn : 0 < n)
    (x : X) :
    reparamMin hπ ≤ timeReparam hπ (n : ℝ) x / (n : ℝ) ∧
      timeReparam hπ (n : ℝ) x / (n : ℝ) ≤ reparamMax hπ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨(le_div_iff₀ hn_pos).mpr (reparamMin_mul_le_timeReparam_natCast hπ hfix n x),
    (div_le_iff₀ hn_pos).mpr (timeReparam_natCast_le_reparamMax_mul hπ hfix n x)⟩

/-- Under simultaneous $N$-rescaling ($N > 0$), $m(\varphi, \psi) \le m(\varphi^N, \psi^N)$. -/
theorem reparamMin_le_reparamMin_rescaledFlow [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {N : ℕ} (hN : 0 < N)
    (hπ_N : Flow.IsFlowEquivalence π (rescaledFlow ϕ (N : ℝ)) (rescaledFlow ψ (N : ℝ))) :
    reparamMin hπ ≤ reparamMin hπ_N := by
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; dsimp only
  rw [timeReparam_rescaledFlow hπ hfix (Nat.cast_pos.mpr hN) hπ_N 1 x, mul_one]
  exact (reparamMin_le_timeReparam_div_le_reparamMax hπ hfix hN x).1

/-- Under simultaneous $N$-rescaling ($N > 0$), $M(\varphi^N, \psi^N) \le M(\varphi, \psi)$. -/
theorem reparamMax_rescaledFlow_le [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {N : ℕ} (hN : 0 < N)
    (hπ_N : Flow.IsFlowEquivalence π (rescaledFlow ϕ (N : ℝ)) (rescaledFlow ψ (N : ℝ))) :
    reparamMax hπ_N ≤ reparamMax hπ := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; dsimp only
  rw [timeReparam_rescaledFlow hπ hfix (Nat.cast_pos.mpr hN) hπ_N 1 x, mul_one]
  exact (reparamMin_le_timeReparam_div_le_reparamMax hπ hfix hN x).2

/-- Pointwise lower bound $1 \le \tau(M, y)$ on the inverse time-reparameterization at $M$. -/
theorem one_le_timeReparam_symm_reparamMax [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (y : Y) :
    1 ≤ timeReparam hπ.symm (reparamMax hπ) y := by
  rw [← timeReparam_symm_timeReparam_symm hπ hfix 1 y]
  exact (strictMono_timeReparam hπ.symm y).monotone (timeReparam_one_le_reparamMax hπ hfix _)

/-- For any flow equivalence `hψϕ` from `rescaledFlow ψ (reparamMax hπ)` to $\varphi$ along
$\pi^{-1}$, the minimum unit-time reparameterization equals $1$. -/
theorem reparamMin_symm_rescaledFlow_reparamMax_eq_one [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (hψϕ : Flow.IsFlowEquivalence π.symm (rescaledFlow ψ (reparamMax hπ)) ϕ) :
    reparamMin hψϕ = 1 := by
  let _ : T2Space X := t2Space_of_homeomorph π
  have _ : Nonempty Y := Nonempty.map π ‹Nonempty X›
  have hθ_eq : ∀ y : Y, timeReparam hψϕ 1 y = timeReparam hπ.symm (reparamMax hπ) y := fun y ↦ by
    simpa only [mul_one] using timeReparam_rescaledFlow_left hπ.symm
      (hfix.of_isFlowEquivalence hπ) (reparamMax_pos hπ hfix) hψϕ 1 y
  have hge_one : ∀ y : Y, 1 ≤ timeReparam hψϕ 1 y := fun y ↦
    (hθ_eq y).symm ▸ one_le_timeReparam_symm_reparamMax hπ hfix y
  obtain ⟨x_max, hx_max⟩ := exists_timeReparam_one_eq_reparamMax hπ hfix
  refine le_antisymm ?_ (le_csInf (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hge_one y))
  calc reparamMin hψϕ ≤ timeReparam hψϕ 1 (π x_max) :=
      csInf_le ⟨1, by rintro _ ⟨y, rfl⟩; exact hge_one y⟩ (mem_range_self (π x_max))
    _ = 1 := by rw [hθ_eq (π x_max), ← hx_max, timeReparam_symm_timeReparam hπ hfix 1 x_max]

/-- Lower bound $1 \le m(\psi^M, \varphi)$ along $\pi^{-1}$. -/
theorem one_le_reparamMin_symm_rescaledFlow_reparamMax [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (hψϕ : Flow.IsFlowEquivalence π.symm (rescaledFlow ψ (reparamMax hπ)) ϕ) :
    1 ≤ reparamMin hψϕ :=
  (reparamMin_symm_rescaledFlow_reparamMax_eq_one hπ hfix hψϕ).ge

end ReparamExtrema

/-! ### Uniform equicontinuity and level-crossing times $t_x(n)$ -/

section EquicontinuityAndLevelCrossing

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma exists_pos_forall_lt_of_compact [CompactSpace X] {g : ℝ × X → ℝ} (hg : Continuous g)
    (hg0 : ∀ x : X, g (0, x) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s : ℝ, |s| < η → ∀ x : X, g (s, x) < δ := by
  let C : Set (ℝ × X) := (Icc (-1 : ℝ) 1 ×ˢ univ) ∩ {q : ℝ × X | δ ≤ g q}
  have hC : IsCompact C :=
    (isCompact_Icc.prod isCompact_univ).inter_right (isClosed_le continuous_const hg)
  rcases C.eq_empty_or_nonempty with hC_emp | hC_ne
  · refine ⟨1, zero_lt_one, fun s hs x ↦ lt_of_not_ge fun hge ↦ ?_⟩
    have hmem : (s, x) ∈ C := ⟨⟨abs_le.mp hs.le, mem_univ x⟩, hge⟩
    rw [hC_emp] at hmem; exact hmem.elim
  · obtain ⟨q₀, hq₀C, hmin⟩ :=
      hC.exists_isMinOn hC_ne (continuous_abs.comp continuous_fst).continuousOn
    have hge_q₀ : δ ≤ g q₀ := hq₀C.2
    have hq₀_pos : 0 < |q₀.1| := abs_pos.mpr fun h0 ↦ by
      have : g q₀ = 0 := by rw [← Prod.eta q₀, h0, hg0]
      linarith
    refine ⟨min 1 |q₀.1|, lt_min zero_lt_one hq₀_pos, fun s hs x ↦ lt_of_not_ge fun hge ↦ ?_⟩
    have hIcc : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hs.trans_le (min_le_left _ _)).le
    have hle : |q₀.1| ≤ |s| := isMinOn_iff.mp hmin (s, x) ⟨⟨hIcc, mem_univ x⟩, hge⟩
    exact (hs.trans_le (min_le_right _ _)).not_ge hle

/-- Uniform equicontinuity in time of any continuous $\mathbb{R}$-flow on a compact space $X$ with
a compatible metric $d$: for every $\varepsilon > 0$, there exists $\delta > 0$ such that
$|t - t'| < \delta \implies d(\varphi_t(x), \varphi_{t'}(x)) < \varepsilon$ for all $x \in X$. -/
theorem exists_pos_forall_flow_dist_lt [CompactSpace X] {d : X → X → ℝ}
    (hd : TopologicalSpace.IsCompatibleMetric d) (ϕ : Flow ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t t' : ℝ, |t - t'| < δ → ∀ x : X, d (ϕ t x) (ϕ t' x) < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_lt_of_compact
    (g := fun q : ℝ × X ↦ d (ϕ q.1 q.2) q.2)
    (hd.continuous.comp ((ϕ.continuous continuous_fst continuous_snd).prodMk continuous_snd))
    (fun x ↦ by simp [ϕ.map_zero_apply, hd.dist_self]) hε
  refine ⟨δ, hδ_pos, fun t t' htt' x ↦ ?_⟩
  have hlt := hδ (t - t') htt' (ϕ t' x)
  dsimp only at hlt
  rwa [← ϕ.map_add, sub_add_cancel] at hlt

/-- Closed-inequality form of uniform time-equicontinuity on a compact space. -/
theorem exists_pos_forall_flow_dist_le [CompactSpace X] {d : X → X → ℝ}
    (hd : TopologicalSpace.IsCompatibleMetric d) (ϕ : Flow ℝ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ < ε ∧ ∀ t t' : ℝ, |t - t'| ≤ δ → ∀ x : X, d (ϕ t x) (ϕ t' x) ≤ ε := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_pos_forall_flow_dist_lt hd ϕ hε
  refine ⟨min (δ₀ / 2) (ε / 2), lt_min (half_pos hδ₀_pos) (half_pos hε),
    (min_le_right _ _).trans_lt (half_lt_self hε), fun t t' htt' x ↦ ?_⟩
  exact (hδ₀ t t' ((htt'.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀_pos)) x).le

/-- Uniform small-increment oscillation bound for $\theta$: for every $\delta > 0$, there exists
$0 < \eta < \delta$ such that $|t - t'| < \eta \implies |\theta(t, x) - \theta(t', x)| < \delta$. -/
theorem exists_pos_forall_abs_timeReparam_sub_lt [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, η < δ ∧
      ∀ t t' : ℝ, |t - t'| < η → ∀ x : X, |timeReparam hπ t x - timeReparam hπ t' x| < δ := by
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_pos_forall_lt_of_compact
    (continuous_abs.comp (continuous_timeReparam hπ hfix)) (fun _ ↦ by simp) hδ
  refine ⟨min η₀ (δ / 2), lt_min hη₀_pos (half_pos hδ),
    (min_le_right _ _).trans_lt (half_lt_self hδ), fun t t' htt' x ↦ ?_⟩
  rw [timeReparam_sub_timeReparam hπ hfix t t' x]
  exact hη₀ (t - t') (htt'.trans_le (min_le_left _ _)) (ϕ t' x)

/-- Closed-inequality form of the small-increment oscillation bound for $\theta$. -/
theorem exists_pos_forall_abs_timeReparam_sub_le [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, η < δ ∧
      ∀ t t' : ℝ, |t - t'| ≤ η → ∀ x : X, |timeReparam hπ t x - timeReparam hπ t' x| ≤ δ := by
  obtain ⟨η₀, hη₀_pos, hη₀_lt, hη₀⟩ := exists_pos_forall_abs_timeReparam_sub_lt hπ hfix hδ
  exact ⟨η₀ / 2, half_pos hη₀_pos, (half_lt_self hη₀_pos).trans hη₀_lt,
    fun t t' htt' x ↦ (hη₀ t t' (htt'.trans_lt (half_lt_self hη₀_pos)) x).le⟩

/-- The unique level-crossing time $t_x(n) \in \mathbb{R}$ satisfying $\theta(t_x(n), x) = m n$. -/
noncomputable def levelCrossingTime {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (n : ℕ) (x : X) : ℝ :=
  (StrictMono.orderIsoOfSurjective (fun t : ℝ ↦ timeReparam hπ t x)
    (strictMono_timeReparam hπ x) (surjective_timeReparam hπ x)).symm (reparamMin hπ * (n : ℝ))

/-- Definitional equality for `levelCrossingTime`. -/
lemma levelCrossingTime_def {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (n : ℕ) (x : X) :
    levelCrossingTime hπ n x =
      (StrictMono.orderIsoOfSurjective (fun t : ℝ ↦ timeReparam hπ t x)
        (strictMono_timeReparam hπ x) (surjective_timeReparam hπ x)).symm
        (reparamMin hπ * (n : ℝ)) := rfl

/-- Defining identity $\theta(t_x(n), x) = m \cdot n$ for `levelCrossingTime`. -/
@[simp, grind =]
theorem timeReparam_levelCrossingTime {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (n : ℕ) (x : X) :
    timeReparam hπ (levelCrossingTime hπ n x) x = reparamMin hπ * (n : ℝ) :=
  (StrictMono.orderIsoOfSurjective (fun t : ℝ ↦ timeReparam hπ t x)
    (strictMono_timeReparam hπ x) (surjective_timeReparam hπ x)).apply_symm_apply _

/-- Uniqueness characterization $t = t_x(n) \iff \theta(t, x) = m \cdot n$. -/
theorem eq_levelCrossingTime_iff {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (n : ℕ) (x : X) (t : ℝ) :
    t = levelCrossingTime hπ n x ↔ timeReparam hπ t x = reparamMin hπ * (n : ℝ) :=
  ⟨fun ht ↦ ht ▸ timeReparam_levelCrossingTime hπ n x, fun ht ↦
    (strictMono_timeReparam hπ x).injective (ht.trans (timeReparam_levelCrossingTime hπ n x).symm)⟩

/-- At $n = 0$, the level-crossing time vanishes: $t_x(0) = 0$. -/
@[simp, grind =]
theorem levelCrossingTime_zero {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (x : X) : levelCrossingTime hπ 0 x = 0 := by
  symm; rw [eq_levelCrossingTime_iff, Nat.cast_zero, mul_zero, timeReparam_zero]

/-- Orbit evaluation at $m \cdot n$ equals $\pi(\varphi_{t_x(n)}(x))$. -/
theorem psi_reparamMin_mul_eq_pi_flow_levelCrossingTime {π : X ≃ₜ Y} {ϕ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ) (n : ℕ) (x : X) :
    ψ (reparamMin hπ * (n : ℝ)) (π x) = π (ϕ (levelCrossingTime hπ n x) x) := by
  rw [← timeReparam_levelCrossingTime hπ n x, psi_timeReparam]

/-- Representation $t_x(n) = \tau(m \cdot n, \pi(x))$ via the inverse time-reparameterization. -/
theorem levelCrossingTime_eq_timeReparam_symm [T1Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X}
    {ψ : Flow ℝ Y} (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ)
    (n : ℕ) (x : X) :
    levelCrossingTime hπ n x = timeReparam hπ.symm (reparamMin hπ * (n : ℝ)) (π x) := by
  symm; rw [eq_levelCrossingTime_iff, timeReparam_timeReparam_symm hπ hfix]

/-- Nonnegativity $0 \le t_x(n)$ on a compact nonempty space. -/
theorem levelCrossingTime_nonneg [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (n : ℕ) (x : X) :
    0 ≤ levelCrossingTime hπ n x := by
  rw [← timeReparam_nonneg_iff hπ (levelCrossingTime hπ n x) x, timeReparam_levelCrossingTime]
  exact mul_nonneg (reparamMin_pos hπ hfix).le (Nat.cast_nonneg n)

/-- Upper bound $t_x(n) \le n$ on a compact nonempty space. -/
theorem levelCrossingTime_le_natCast [CompactSpace X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (n : ℕ) (x : X) :
    levelCrossingTime hπ n x ≤ (n : ℝ) := by
  rw [← (strictMono_timeReparam hπ x).le_iff_le, timeReparam_levelCrossingTime]
  exact reparamMin_mul_le_timeReparam_natCast hπ hfix n x

/-- Strict monotonicity $0 = t_x(0) < t_x(1) < \cdots < t_x(n)$ in $n \in \mathbb{N}$. -/
theorem strictMono_levelCrossingTime [CompactSpace X] [Nonempty X] [T2Space Y]
    {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (x : X) :
    StrictMono fun n : ℕ ↦ levelCrossingTime hπ n x := fun _ _ hn ↦ by
  rw [← (strictMono_timeReparam hπ x).lt_iff_lt, timeReparam_levelCrossingTime,
    timeReparam_levelCrossingTime]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hn) (reparamMin_pos hπ hfix)

/-- Continuity of $x \mapsto t_x(n)$ on $X$ for every $n \in \mathbb{N}$. -/
theorem continuous_levelCrossingTime [T2Space Y] {π : X ≃ₜ Y} {ϕ : Flow ℝ X} {ψ : Flow ℝ Y}
    (hπ : Flow.IsFlowEquivalence π ϕ ψ) (hfix : HasNoFixedPoints ϕ) (n : ℕ) :
    Continuous (levelCrossingTime hπ n) := by
  let _ : T2Space X := t2Space_of_homeomorph π
  have heq : levelCrossingTime hπ n =
      fun x : X ↦ timeReparam hπ.symm (reparamMin hπ * (n : ℝ)) (π x) := by
    ext x; exact levelCrossingTime_eq_timeReparam_symm hπ hfix n x
  rw [heq]
  exact (continuous_timeReparam_right hπ.symm (hfix.of_isFlowEquivalence hπ)
    (reparamMin hπ * (n : ℝ))).comp π.continuous

end EquicontinuityAndLevelCrossing

/-! ### Non-vacuity witness on `AddCircle (1 : ℝ)` -/

section NonVacuity

/-- The unit-speed rotation flow on `AddCircle (1 : ℝ)` has no fixed points. -/
theorem hasNoFixedPoints_unitAddCircleRotFlow :
    HasNoFixedPoints Flow.unitAddCircleRotFlow := by
  intro x hx
  have hhalf := hx (1 / 2 : ℝ)
  simp only [Flow.unitAddCircleRotFlow_apply] at hhalf
  have hzero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa only [add_sub_cancel_right, sub_self, AddCircle.coe_zero] using congrArg (· - x) hhalf
  have h12 : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨by norm_num, by norm_num⟩
  have h00 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
  have heq : (1 / 2 : ℝ) = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico h12 h00).mp hzero
  norm_num at heq

/-- The unit-speed rotation flow on `AddCircle (1 : ℝ)` is weakly equivalent to its speed-$2$
rescaling `rescaledFlow Flow.unitAddCircleRotFlow 2`. -/
theorem areWeaklyEquivalent_unitAddCircleRotFlow_rescaledFlow_two :
    AreWeaklyEquivalent Flow.unitAddCircleRotFlow
      (rescaledFlow Flow.unitAddCircleRotFlow 2) :=
  ⟨Homeomorph.refl (AddCircle (1 : ℝ)),
    isFlowEquivalence_rescaledFlow_right
      (Flow.IsFlowEquivalence.refl Flow.unitAddCircleRotFlow) zero_lt_two⟩

/-- Concrete non-vacuity witness confirming that `CompactSpace`, `MetrizableSpace`, `Nonempty`,
`HasNoFixedPoints`, and `AreWeaklyEquivalent` are jointly inhabited by two distinct flows on
`AddCircle (1 : ℝ)`. -/
theorem hasNoFixedPoints_and_areWeaklyEquivalent_unitAddCircle :
    CompactSpace (AddCircle (1 : ℝ)) ∧
      TopologicalSpace.MetrizableSpace (AddCircle (1 : ℝ)) ∧
      Nonempty (AddCircle (1 : ℝ)) ∧
      HasNoFixedPoints Flow.unitAddCircleRotFlow ∧
      HasNoFixedPoints (rescaledFlow Flow.unitAddCircleRotFlow 2) ∧
      AreWeaklyEquivalent Flow.unitAddCircleRotFlow
        (rescaledFlow Flow.unitAddCircleRotFlow 2) :=
  ⟨inferInstance, inferInstance, ⟨0⟩, hasNoFixedPoints_unitAddCircleRotFlow,
    hasNoFixedPoints_unitAddCircleRotFlow.rescaledFlow two_ne_zero,
    areWeaklyEquivalent_unitAddCircleRotFlow_rescaledFlow_two⟩

end NonVacuity

end Papers.arxiv_2602_22643
