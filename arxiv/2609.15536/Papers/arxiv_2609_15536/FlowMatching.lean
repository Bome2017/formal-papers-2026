module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Chen, Shuo Lu, Wei Guo, Xinghui
   Zhong, "Physics-Guided Conditional Flow Matching with Energy Regularization for Robust PDE
   Inverse Problems", arXiv:2609.15536, https://arxiv.org/abs/2609.15536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Physics-Guided Conditional Flow Matching (PG-CFM)

This module formalizes the PDE inverse problem formulation, conditional flow-matching (CFM)
transport bridge, fixed-step Heun numerical flow integration, and the Stage-1 Physics-Guided
Conditional Flow Matching (PG-CFM) objective from `arXiv:2609.15536`.

## Main declarations

* `pdeResidualOp` and `IsPDESolutionOn`: strong-form PDE residual operator and boundary-value
  solution predicate.
* `vectorDivergence`, `continuityResidual`, and `SatisfiesContinuityEq`: spatial divergence on
  Euclidean state spaces and the probability-path continuity equation.
* `linearBridge`, `hasDerivAt_linearBridge`, and `empiricalCfmLoss`: observation-conditioned
  linear interpolation bridge, its exact conditional velocity `y - ε`, and empirical CFM loss.
* `heunFlowMap` and `heunFlowMap_const_velocity`: uniform `K`-step explicit Heun numerical flow
  integrator from `t₀` to `1` built on `heunStep`, together with exact integration on constant
  velocity fields.
* `localBridgeField`, `empiricalLocalPdeLoss`, `globalFlowField`, `empiricalGlobalPdeLoss`,
  `empiricalStateBcLoss`, `empiricalCoeffBcLoss`, and `pgCfmLoss`: Stage-1 PG-CFM residual,
  boundary, and composite training objectives.

## Source correspondence

* Section 2.1 (`sec:background-pde`, `eq:general-pde`, `eq:general-bc`): `IsPDESolutionOn`.
* Section 2.2 (`sec:problem-cfm`, `eq:cfm-continuity`–`eq:cfm-loss`): `continuityResidual`,
  `SatisfiesContinuityEq`, `marginalFlowLoss`, `conditionalFlowLoss`.
* Section 2.3 (`sec:cfm-obs`, `eq:linear-bridge`–`eq:fm-pde-inverse`): `linearBridge`,
  `hasDerivAt_linearBridge`, `empiricalCfmLoss`.
* Section 3.1–3.3 (`sec:pgcfm-framework`, `eq:pde-residual-operator`–`eq:pg-cfm-loss`,
  `rem:pgcfm-integration`, `alg:pg-cfm`): `pdeResidualOp`, `heunFlowMap`, `localBridgeField`,
  `empiricalLocalPdeLoss`, `globalFlowField`, `empiricalGlobalPdeLoss`, `empiricalStateBcLoss`,
  `empiricalCoeffBcLoss`, `pgCfmLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15536

open scoped BigOperators

section PdeFormulation

variable {Ξ U A R B : Type*}

/-- Strong-form PDE residual operator `ℛ[û, a](ξ) := ℱ(û, a; ξ)` evaluating a differential
operator `ℱ` on a candidate state field `û : Ξ → U` and coefficient field `a : Ξ → A` at `ξ`. -/
def pdeResidualOp (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (uHat : Ξ → U) (a : Ξ → A) (ξ : Ξ) : R :=
  ℱ uHat a ξ

@[simp]
lemma pdeResidualOp_apply (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (uHat : Ξ → U) (a : Ξ → A) (ξ : Ξ) :
    pdeResidualOp ℱ uHat a ξ = ℱ uHat a ξ := by
  unfold pdeResidualOp
  rfl

/-- Strong-form PDE and boundary/initial solution predicate on interior domain `Ω` and
boundary/initial set `bdyΩ`: `ℱ(u⋆, a⋆; ξ) = 0` on `Ω` and `ℬ(u⋆, a⋆; ξ) = 0` on `bdyΩ`. -/
def IsPDESolutionOn [Zero R] [Zero B]
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬ : (Ξ → U) → (Ξ → A) → Ξ → B)
    (Ω bdyΩ : Set Ξ) (uStar : Ξ → U) (aStar : Ξ → A) : Prop :=
  (∀ ξ ∈ Ω, pdeResidualOp ℱ uStar aStar ξ = 0) ∧ (∀ ξ ∈ bdyΩ, ℬ uStar aStar ξ = 0)

lemma isPDESolutionOn_iff [Zero R] [Zero B]
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬ : (Ξ → U) → (Ξ → A) → Ξ → B)
    (Ω bdyΩ : Set Ξ) (uStar : Ξ → U) (aStar : Ξ → A) :
    IsPDESolutionOn ℱ ℬ Ω bdyΩ uStar aStar ↔
      (∀ ξ ∈ Ω, ℱ uStar aStar ξ = 0) ∧ (∀ ξ ∈ bdyΩ, ℬ uStar aStar ξ = 0) := by
  unfold IsPDESolutionOn
  simp

end PdeFormulation

section ContinuityEquation

variable {d : ℕ}

/-- Spatial divergence `∇_u · F(u)` of a vector field `F : EuclideanSpace ℝ (Fin d) →
EuclideanSpace ℝ (Fin d)`, defined as the trace of its Fréchet derivative in the standard
orthonormal basis. -/
noncomputable def vectorDivergence (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ F u (EuclideanSpace.single i 1) i

lemma vectorDivergence_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    vectorDivergence F u = ∑ i : Fin d, fderiv ℝ F u (EuclideanSpace.single i 1) i := by
  unfold vectorDivergence
  rfl

/-- Continuity equation residual `∂_t p_t(u) + ∇_u · (p_t(u) w_t(u))` for a time-dependent
density `p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` and velocity field `w`. -/
noncomputable def continuityResidual (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ p s u) t + vectorDivergence (fun x ↦ p t x • w t x) u

lemma continuityResidual_def (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    continuityResidual p w t u =
      deriv (fun s ↦ p s u) t + vectorDivergence (fun x ↦ p t x • w t x) u := by
  unfold continuityResidual
  rfl

/-- A probability density path `p` and velocity field `w` satisfy the continuity equation on
`I × S` when `∂_t p_t(u) + ∇_u · (p_t(u) w_t(u)) = 0` for all `(t, u) ∈ I × S`. -/
def SatisfiesContinuityEq (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (I : Set ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t ∈ I, ∀ u ∈ S, continuityResidual p w t u = 0

/-- Empirical marginal flow-matching loss over `M` samples `(t_m, u_m)` with target marginal
velocities `w_m`. -/
noncomputable def marginalFlowLoss {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (v : ℝ → E → E) (t : Fin M → ℝ) (u w : Fin M → E) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ‖v (t m) (u m) - w m‖ ^ 2

/-- Empirical conditional flow-matching loss over `M` tuples `(t_m, u_m)` with conditional
velocities `wCond_m`. -/
noncomputable def conditionalFlowLoss {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (v : ℝ → E → E) (t : Fin M → ℝ) (u wCond : Fin M → E) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ‖v (t m) (u m) - wCond m‖ ^ 2

lemma marginalFlowLoss_nonneg {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (v : ℝ → E → E) (t : Fin M → ℝ) (u w : Fin M → E) :
    0 ≤ marginalFlowLoss v t u w := by
  unfold marginalFlowLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma conditionalFlowLoss_nonneg {E : Type*} [NormedAddCommGroup E] {M : ℕ}
    (v : ℝ → E → E) (t : Fin M → ℝ) (u wCond : Fin M → E) :
    0 ≤ conditionalFlowLoss v t u wCond := by
  unfold conditionalFlowLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end ContinuityEquation

section LinearBridge

variable {E : Type*}

/-- Observation-conditioned linear interpolation bridge `s̄(t) = (1 - t) • ε + t • y` from base
sample `ε` at `t = 0` to terminal observation `y` at `t = 1`. -/
def linearBridge [AddCommGroup E] [Module ℝ E] (ε y : E) (t : ℝ) : E :=
  (1 - t) • ε + t • y

@[simp]
lemma linearBridge_apply [AddCommGroup E] [Module ℝ E] (ε y : E) (t : ℝ) :
    linearBridge ε y t = (1 - t) • ε + t • y := by
  unfold linearBridge
  rfl

lemma linearBridge_zero [AddCommGroup E] [Module ℝ E] (ε y : E) : linearBridge ε y 0 = ε := by
  simp

lemma linearBridge_one [AddCommGroup E] [Module ℝ E] (ε y : E) : linearBridge ε y 1 = y := by
  simp

/-- The time derivative of the linear conditional bridge `t ↦ (1 - t) • ε + t • y` is identically
the conditional target velocity `y - ε`. -/
theorem hasDerivAt_linearBridge [NormedAddCommGroup E] [NormedSpace ℝ E] (ε y : E) (t : ℝ) :
    HasDerivAt (linearBridge ε y) (y - ε) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • ε) ((-1 : ℝ) • ε) t := by
    simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const ε
  have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t := by
    simpa using (hasDerivAt_id t).smul_const y
  convert h1.add h2 using 1
  · ext s
    simp
  · module

/-- Squared velocity-matching error for a single observation tuple `(ξ, y)` at flow time `t`
and base sample `ε`. -/
noncomputable def bridgeSampleLoss [NormedAddCommGroup E] [NormedSpace ℝ E] {Ξ A : Type*}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A) (ξ : Ξ) (y ε : E) (t : ℝ) : ℝ :=
  ‖v t (linearBridge ε y t) ξ (a ξ) - (y - ε)‖ ^ 2

lemma bridgeSampleLoss_def [NormedAddCommGroup E] [NormedSpace ℝ E] {Ξ A : Type*}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A) (ξ : Ξ) (y ε : E) (t : ℝ) :
    bridgeSampleLoss v a ξ y ε t = ‖v t (linearBridge ε y t) ξ (a ξ) - (y - ε)‖ ^ 2 := by
  unfold bridgeSampleLoss
  rfl

lemma bridgeSampleLoss_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E] {Ξ A : Type*}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A) (ξ : Ξ) (y ε : E) (t : ℝ) :
    0 ≤ bridgeSampleLoss v a ξ y ε t := by
  unfold bridgeSampleLoss
  exact sq_nonneg _

/-- Empirical observation-conditioned CFM objective `ℒ_CFM(θ, Φ)` averaged over `N` observation
pairs `(ξ_i, y_i)` with bridge times `t_i` and base noise samples `ε_i`. -/
noncomputable def empiricalCfmLoss [NormedAddCommGroup E] [NormedSpace ℝ E] {Ξ A : Type*} {N : ℕ}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, bridgeSampleLoss v a (ξ i) (y i) (ε i) (t i)

lemma empiricalCfmLoss_def [NormedAddCommGroup E] [NormedSpace ℝ E] {Ξ A : Type*} {N : ℕ}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) :
    empiricalCfmLoss v a ξ y ε t =
      (1 / (N : ℝ)) * ∑ i : Fin N, bridgeSampleLoss v a (ξ i) (y i) (ε i) (t i) := by
  unfold empiricalCfmLoss
  rfl

lemma empiricalCfmLoss_nonneg [NormedAddCommGroup E] [NormedSpace ℝ E] {Ξ A : Type*} {N : ℕ}
    (v : ℝ → E → Ξ → A → E) (a : Ξ → A)
    (ξ : Fin N → Ξ) (y ε : Fin N → E) (t : Fin N → ℝ) :
    0 ≤ empiricalCfmLoss v a ξ y ε t := by
  unfold empiricalCfmLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ bridgeSampleLoss_nonneg _ _ _ _ _ _)

end LinearBridge

section HeunFlowMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One explicit Heun predictor-corrector update for the non-autonomous flow ODE
`ds/dt = f(t, s)` starting at `(t, s)` with step size `h`. -/
noncomputable def nonautHeunStep (f : ℝ → E → E) (t h : ℝ) (s : E) : E :=
  s + (h / 2) • (f t s + f (t + h) (s + h • f t s))

lemma nonautHeunStep_def (f : ℝ → E → E) (t h : ℝ) (s : E) :
    nonautHeunStep f t h s = s + (h / 2) • (f t s + f (t + h) (s + h • f t s)) := by
  unfold nonautHeunStep
  rfl

/-- When the velocity field is autonomous `f(t, s) = g(s)`, `nonautHeunStep` reduces exactly
to `heunStep g h s` from `PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun`. -/
theorem nonautHeunStep_autonomous (g : E → E) (t h : ℝ) (s : E) :
    nonautHeunStep (fun _ u ↦ g u) t h s = heunStep g h s := by
  simp [nonautHeunStep_def, heunStep_apply]

/-- Recursive uniform-step Heun rollout of `k` steps of size `h` starting at `(t₀, s₀)`. -/
noncomputable def heunFlowRollout (f : ℝ → E → E) (t₀ h : ℝ) (s₀ : E) : ℕ → E
  | 0 => s₀
  | k + 1 => nonautHeunStep f (t₀ + (k : ℝ) * h) h (heunFlowRollout f t₀ h s₀ k)

@[simp]
lemma heunFlowRollout_zero (f : ℝ → E → E) (t₀ h : ℝ) (s₀ : E) :
    heunFlowRollout f t₀ h s₀ 0 = s₀ := by
  unfold heunFlowRollout
  rfl

@[simp]
lemma heunFlowRollout_succ (f : ℝ → E → E) (t₀ h : ℝ) (s₀ : E) (k : ℕ) :
    heunFlowRollout f t₀ h s₀ (k + 1) =
      nonautHeunStep f (t₀ + (k : ℝ) * h) h (heunFlowRollout f t₀ h s₀ k) := by
  conv_lhs => unfold heunFlowRollout

/-- Fixed-step Heun numerical flow map `Γ_{t₀ → 1}^{(K)}(s₀, ξ, aVal; v)` applying `K`
uniform Heun updates of step size `(1 - t₀) / K` to the conditioned flow ODE
`ds/dt = v(t, s, ξ, aVal)` over `[t₀, 1]`. -/
noncomputable def heunFlowMap {Ξ A : Type*} (v : ℝ → E → Ξ → A → E) (K : ℕ)
    (t₀ : ℝ) (s₀ : E) (ξ : Ξ) (aVal : A) : E :=
  heunFlowRollout (fun t s ↦ v t s ξ aVal) t₀ ((1 - t₀) / (K : ℝ)) s₀ K

lemma heunFlowMap_def {Ξ A : Type*} (v : ℝ → E → Ξ → A → E) (K : ℕ)
    (t₀ : ℝ) (s₀ : E) (ξ : Ξ) (aVal : A) :
    heunFlowMap v K t₀ s₀ ξ aVal =
      heunFlowRollout (fun t s ↦ v t s ξ aVal) t₀ ((1 - t₀) / (K : ℝ)) s₀ K := by
  unfold heunFlowMap
  rfl

@[simp]
lemma heunFlowMap_zero_steps {Ξ A : Type*} (v : ℝ → E → Ξ → A → E)
    (t₀ : ℝ) (s₀ : E) (ξ : Ξ) (aVal : A) :
    heunFlowMap v 0 t₀ s₀ ξ aVal = s₀ := by
  simp [heunFlowMap_def]

private lemma heunFlowRollout_const (c : E) (t₀ h : ℝ) (s₀ : E) (k : ℕ) :
    heunFlowRollout (fun _ _ ↦ c) t₀ h s₀ k = s₀ + ((k : ℝ) * h) • c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [heunFlowRollout_succ, ih, nonautHeunStep_def]
    have hc : (h / 2) • (c + c) = h • c := by
      rw [← two_smul ℝ c, smul_smul]
      congr 1
      ring
    rw [hc, add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- On any constant velocity field `v(t, s, ξ, aVal) = c`, `K ≥ 1` steps of the Heun flow map
integrate the ODE exactly over `[t₀, 1]` to `s₀ + (1 - t₀) • c`. -/
theorem heunFlowMap_const_velocity {Ξ A : Type*} {K : ℕ} (hK : K ≠ 0)
    (c : E) (t₀ : ℝ) (s₀ : E) (ξ : Ξ) (aVal : A) :
    heunFlowMap (fun _ _ _ _ ↦ c) K t₀ s₀ ξ aVal = s₀ + (1 - t₀) • c := by
  rw [heunFlowMap_def, heunFlowRollout_const]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hmul : (K : ℝ) * ((1 - t₀) / (K : ℝ)) = 1 - t₀ := mul_div_cancel₀ (1 - t₀) hK'
  rw [hmul]

/-- When the velocity field equals the exact conditional bridge velocity `y - ε`, integrating
from any bridge state `linearBridge ε y t` at time `t` to `1` with `K ≥ 1` Heun steps recovers
the observation target `y` identically. -/
theorem heunFlowMap_bridge_exact {Ξ A : Type*} {K : ℕ} (hK : K ≠ 0)
    (ε y : E) (t : ℝ) (ξ : Ξ) (aVal : A) :
    heunFlowMap (fun _ _ _ _ ↦ y - ε) K t (linearBridge ε y t) ξ aVal = y := by
  rw [heunFlowMap_const_velocity hK, linearBridge_apply]
  module

end HeunFlowMap

section PgCfmObjective

variable {Ξ U A R Bu : Type*}
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Bridge-conditioned local terminal field prediction
`ũ_{θ,Φ}(ξ_i) = Γ_{t → 1}^{(K₁)}(s̄(t, ξ_i), ξ_i, a_Φ(ξ_i); θ)`. -/
noncomputable def localBridgeField (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ : ℕ)
    (t : ℝ) (y ε : U) (ξ : Ξ) : U :=
  heunFlowMap v K₁ t (linearBridge ε y t) ξ (a ξ)

lemma localBridgeField_def (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ : ℕ)
    (t : ℝ) (y ε : U) (ξ : Ξ) :
    localBridgeField v a K₁ t y ε ξ =
      heunFlowMap v K₁ t (linearBridge ε y t) ξ (a ξ) := by
  unfold localBridgeField
  rfl

/-- Local bridge-conditioned PDE residual `ℛ_loc(ξ_i, t; θ, Φ) = ℱ(ũ_{θ,Φ}, a_Φ; ξ_i)`. -/
noncomputable def localPdeResidual (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ : ℕ)
    (t : ℝ) (y ε : U) (ξ : Ξ) : R :=
  pdeResidualOp ℱ (fun η ↦ localBridgeField v a K₁ t y ε η) a ξ

lemma localPdeResidual_def (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ : ℕ)
    (t : ℝ) (y ε : U) (ξ : Ξ) :
    localPdeResidual ℱ v a K₁ t y ε ξ =
      ℱ (fun η ↦ localBridgeField v a K₁ t y ε η) a ξ := by
  unfold localPdeResidual
  simp

/-- Empirical local bridge-conditioned physics loss `ℒ_{PDE,loc}(θ, Φ)` averaged over `N`
observed tuples `(ξ_i, y_i)` with flow times `t_i` and noise samples `ε_i`. -/
noncomputable def empiricalLocalPdeLoss [NormedAddCommGroup R] {N : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ : ℕ)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ‖localPdeResidual ℱ v a K₁ (t i) (y i) (ε i) (ξ i)‖ ^ 2

lemma empiricalLocalPdeLoss_nonneg [NormedAddCommGroup R] {N : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ : ℕ)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ) :
    0 ≤ empiricalLocalPdeLoss ℱ v a K₁ ξ y ε t := by
  unfold empiricalLocalPdeLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Deterministic global flow prediction `u†_{θ,Φ}(ξ) = Γ_{0 → 1}^{(K₂)}(0, ξ, a_Φ(ξ); θ)`
initialized from the zero base state `u_base = 0`. -/
noncomputable def globalFlowField (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₂ : ℕ) (ξ : Ξ) : U :=
  heunFlowMap v K₂ 0 0 ξ (a ξ)

lemma globalFlowField_def (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₂ : ℕ) (ξ : Ξ) :
    globalFlowField v a K₂ ξ = heunFlowMap v K₂ 0 0 ξ (a ξ) := by
  unfold globalFlowField
  rfl

/-- Global collocation PDE residual `ℛ_glob(ξ; θ, Φ) = ℱ(u†_{θ,Φ}, a_Φ; ξ)`. -/
noncomputable def globalPdeResidual (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₂ : ℕ) (ξ : Ξ) : R :=
  pdeResidualOp ℱ (globalFlowField v a K₂) a ξ

lemma globalPdeResidual_def (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₂ : ℕ) (ξ : Ξ) :
    globalPdeResidual ℱ v a K₂ ξ = ℱ (globalFlowField v a K₂) a ξ := by
  unfold globalPdeResidual
  simp

/-- Empirical global collocation physics loss `ℒ_PDE(θ, Φ)` evaluated across `N_R` interior
collocation points `ξRes`. -/
noncomputable def empiricalGlobalPdeLoss [NormedAddCommGroup R] {N_R : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₂ : ℕ) (ξRes : Fin N_R → Ξ) : ℝ :=
  (1 / (N_R : ℝ)) * ∑ k : Fin N_R, ‖globalPdeResidual ℱ v a K₂ (ξRes k)‖ ^ 2

lemma empiricalGlobalPdeLoss_nonneg [NormedAddCommGroup R] {N_R : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₂ : ℕ) (ξRes : Fin N_R → Ξ) :
    0 ≤ empiricalGlobalPdeLoss ℱ v a K₂ ξRes := by
  unfold empiricalGlobalPdeLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical state boundary/initial penalty `ℒ_{BC}^u(θ, Φ)` over `N_Bu` constraint points. -/
noncomputable def empiricalStateBcLoss [NormedAddCommGroup Bu] {N_Bu : ℕ}
    (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₂ : ℕ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu) : ℝ :=
  (1 / (N_Bu : ℝ)) * ∑ k : Fin N_Bu, ‖ℬu (globalFlowField v a K₂) (ξBu k) - uBc k‖ ^ 2

lemma empiricalStateBcLoss_nonneg [NormedAddCommGroup Bu] {N_Bu : ℕ}
    (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₂ : ℕ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu) :
    0 ≤ empiricalStateBcLoss ℬu v a K₂ ξBu uBc := by
  unfold empiricalStateBcLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical coefficient boundary penalty `ℒ_{BC}^a(Φ)` over `N_Ba` boundary points. -/
noncomputable def empiricalCoeffBcLoss [NormedAddCommGroup A] {N_Ba : ℕ}
    (a : Ξ → A) (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) : ℝ :=
  (1 / (N_Ba : ℝ)) * ∑ k : Fin N_Ba, ‖a (ξBa k) - aBc k‖ ^ 2

lemma empiricalCoeffBcLoss_nonneg [NormedAddCommGroup A] {N_Ba : ℕ}
    (a : Ξ → A) (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) :
    0 ≤ empiricalCoeffBcLoss a ξBa aBc := by
  unfold empiricalCoeffBcLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Composite Stage-1 Physics-Guided Conditional Flow Matching (PG-CFM) objective
`ℒ_{PG-CFM}(θ, Φ) = ℒ_CFM + lamLoc * ℒ_{PDE,loc} + lamPde * ℒ_PDE + lamBcu * ℒ_{BC}^u +
lamBca * ℒ_{BC}^a`. -/
noncomputable def pgCfmLoss [NormedAddCommGroup R] [NormedAddCommGroup Bu] [NormedAddCommGroup A]
    {N N_R N_Bu N_Ba : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ K₂ : ℕ)
    (lamLoc lamPde lamBcu lamBca : ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (ξRes : Fin N_R → Ξ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu)
    (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) : ℝ :=
  empiricalCfmLoss v a ξ y ε t
    + lamLoc * empiricalLocalPdeLoss ℱ v a K₁ ξ y ε t
    + lamPde * empiricalGlobalPdeLoss ℱ v a K₂ ξRes
    + lamBcu * empiricalStateBcLoss ℬu v a K₂ ξBu uBc
    + lamBca * empiricalCoeffBcLoss a ξBa aBc

lemma pgCfmLoss_def [NormedAddCommGroup R] [NormedAddCommGroup Bu] [NormedAddCommGroup A]
    {N N_R N_Bu N_Ba : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ K₂ : ℕ)
    (lamLoc lamPde lamBcu lamBca : ℝ)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (ξRes : Fin N_R → Ξ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu)
    (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) :
    pgCfmLoss ℱ ℬu v a K₁ K₂ lamLoc lamPde lamBcu lamBca ξ y ε t ξRes ξBu uBc ξBa aBc =
      empiricalCfmLoss v a ξ y ε t
        + lamLoc * empiricalLocalPdeLoss ℱ v a K₁ ξ y ε t
        + lamPde * empiricalGlobalPdeLoss ℱ v a K₂ ξRes
        + lamBcu * empiricalStateBcLoss ℬu v a K₂ ξBu uBc
        + lamBca * empiricalCoeffBcLoss a ξBa aBc := by
  unfold pgCfmLoss
  rfl

/-- For nonnegative penalty weights `lamLoc, lamPde, lamBcu, lamBca ≥ 0`, the Stage-1
PG-CFM objective is nonnegative. -/
theorem pgCfmLoss_nonneg [NormedAddCommGroup R] [NormedAddCommGroup Bu] [NormedAddCommGroup A]
    {N N_R N_Bu N_Ba : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ K₂ : ℕ)
    {lamLoc lamPde lamBcu lamBca : ℝ}
    (hLoc : 0 ≤ lamLoc) (hPde : 0 ≤ lamPde) (hBcu : 0 ≤ lamBcu) (hBca : 0 ≤ lamBca)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (ξRes : Fin N_R → Ξ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu)
    (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) :
    0 ≤ pgCfmLoss ℱ ℬu v a K₁ K₂ lamLoc lamPde lamBcu lamBca ξ y ε t ξRes ξBu uBc ξBa aBc := by
  rw [pgCfmLoss_def]
  have h0 := empiricalCfmLoss_nonneg v a ξ y ε t
  have h1 := mul_nonneg hLoc (empiricalLocalPdeLoss_nonneg ℱ v a K₁ ξ y ε t)
  have h2 := mul_nonneg hPde (empiricalGlobalPdeLoss_nonneg ℱ v a K₂ ξRes)
  have h3 := mul_nonneg hBcu (empiricalStateBcLoss_nonneg ℬu v a K₂ ξBu uBc)
  have h4 := mul_nonneg hBca (empiricalCoeffBcLoss_nonneg a ξBa aBc)
  linarith

/-- Setting all physics and boundary penalty weights to zero recovers the baseline
observation-conditioned CFM objective `ℒ_CFM` (the `CFM` ablation baseline). -/
theorem pgCfmLoss_zero_weights [NormedAddCommGroup R] [NormedAddCommGroup Bu] [NormedAddCommGroup A]
    {N N_R N_Bu N_Ba : ℕ}
    (ℱ : (Ξ → U) → (Ξ → A) → Ξ → R) (ℬu : (Ξ → U) → Ξ → Bu)
    (v : ℝ → U → Ξ → A → U) (a : Ξ → A) (K₁ K₂ : ℕ)
    (ξ : Fin N → Ξ) (y ε : Fin N → U) (t : Fin N → ℝ)
    (ξRes : Fin N_R → Ξ)
    (ξBu : Fin N_Bu → Ξ) (uBc : Fin N_Bu → Bu)
    (ξBa : Fin N_Ba → Ξ) (aBc : Fin N_Ba → A) :
    pgCfmLoss ℱ ℬu v a K₁ K₂ 0 0 0 0 ξ y ε t ξRes ξBu uBc ξBa aBc =
      empiricalCfmLoss v a ξ y ε t := by
  simp [pgCfmLoss_def]

end PgCfmObjective

end Papers.arxiv_2609_15536
