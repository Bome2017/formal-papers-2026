module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for the Koopman-Behavioral Distance Framework

This module defines the shared mathematical data types and core operators of Sutavani and Vaidya,
*"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"* (`arXiv:2609.06875v1`,
`arxiv_final.tex`):

* `GrassmannDistanceKind`: selector among chordal, geodesic, and Procrustes Grassmannian distances
  (Section III, Definition 2).
* `NonlinearStochasticSystem`, `trajectory`, `liftedState`, `stochasticKoopman`, `liftedKoopman`:
  discrete-time nonlinear stochastic systems $x_{t+1} = f(x_t, \xi_t)$, lifted state
  $z_t = \psi(x_t)$, and the stochastic Koopman operator $(\mathcal{K}\varphi)(x) =
  \mathbb{E}[\varphi(f(x, \xi))]$ (Section II, Eqs. `\label{eq:nl_system_noise}`–
  `\label{eq:stoch_koopman_def}`).
* `LiftedSegmentSpace`, `liftedSegmentSpaceEquiv`, `stackedVec`, `stackedSegment`,
  `RolloutDataset`, `MultiRolloutIndex`, `RolloutDataset.ofMultiRollout`, `liftedHankelMap`:
  stacked length-$L$ lifted trajectory segments and multi-rollout lifted Hankel operators
  $H_L(\mathcal{D}; \psi)$ (Section II, Eqs. `\label{eq:stacked_segment}`–
  `\label{eq:multirollout_matrix}`).
* `QuadrotorState`, `QuadrotorParams`, `QuadrotorInput`: state, physical parameters, and control /
  wind inputs for the planar quadrotor benchmark (Section IV-B, Eq.
  `\label{eq:quadrotor_dynamics}`).

All declarations live in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Grassmannian Distance Selector -/

/-- Enumeration of the three Grassmannian distance families `d_⋆ ∈ {d_ch, d_geo, d_proc}` in
Section III and Definition 2. -/
inductive GrassmannDistanceKind : Type
  | chordal
  | geodesic
  | procrustes
  deriving DecidableEq, Repr

/-! ### 2. Nonlinear Stochastic Systems and Lifted State -/

/-- A discrete-time nonlinear stochastic system $x_{t+1} = f(x_t, \xi_t)$ on $\mathbb{R}^n$ with
state-transition map `step` and exogenous disturbance law `noiseLaw` on a measurable disturbance
space `Ξ` (Eq. `\label{eq:nl_system_noise}`). -/
@[ext]
structure NonlinearStochasticSystem (n : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  /-- The one-step state transition function $f : \mathbb{R}^n \times \Xi \to \mathbb{R}^n$. -/
  step : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)
  /-- The common probability law $\nu$ of the exogenous disturbance $\xi_t$. -/
  noiseLaw : MeasureTheory.Measure Ξ

namespace NonlinearStochasticSystem

variable {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The state trajectory $\{x_t\}_{t \ge 0}$ generated recursively from initial condition `x₀`
and disturbance sequence `ξ` via $x_0 = x_0$ and $x_{t+1} = f(x_t, \xi_t)$. -/
def trajectory (sys : NonlinearStochasticSystem n Ξ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => sys.step (sys.trajectory x₀ ξ t) (ξ t)

@[simp, grind =]
theorem trajectory_zero (sys : NonlinearStochasticSystem n Ξ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) :
    sys.trajectory x₀ ξ 0 = x₀ :=
  (rfl)

/-- One-step recursion $x_{t+1} = f(x_t, \xi_t)$ for a trajectory of a nonlinear stochastic
system (Eq. `\label{eq:nl_system_noise}`). -/
@[simp, grind =]
theorem trajectory_succ (sys : NonlinearStochasticSystem n Ξ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → Ξ) (t : ℕ) :
    sys.trajectory x₀ ξ (t + 1) = sys.step (sys.trajectory x₀ ξ t) (ξ t) :=
  (rfl)

end NonlinearStochasticSystem

export NonlinearStochasticSystem (trajectory trajectory_zero trajectory_succ)

/-- The lifted state trajectory $z_t := \psi(x_t) \in \mathbb{R}^N$ obtained by evaluating an
observable dictionary $\psi : \mathbb{R}^n \to \mathbb{R}^N$ along a state trajectory
$x : \mathbb{N} \to \mathbb{R}^n$ (Eq. `\label{eq:lifted_state}`). -/
def liftedState {n N : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  ψ (x t)

/-- Unfolding lemma for `liftedState`. -/
theorem liftedState_def {n N : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    liftedState ψ x = fun t ↦ ψ (x t) :=
  (rfl)

@[simp, grind =]
theorem liftedState_apply {n N : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    liftedState ψ x t = ψ (x t) :=
  (rfl)

/-! ### 3. Stochastic Koopman Operator -/

section StochasticKoopman

variable {n N : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- The stochastic Koopman operator $(\mathcal{K}\varphi)(x) := \mathbb{E}[\varphi(f(x, \xi))]$
acting on a scalar observable $\varphi : \mathbb{R}^n \to \mathbb{R}$ by integrating against the
disturbance law $\nu$ (Eq. `\label{eq:stoch_koopman_def}`). -/
noncomputable def stochasticKoopman (sys : NonlinearStochasticSystem n Ξ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ξ, φ (sys.step x ξ) ∂sys.noiseLaw

/-- Unfolding lemma for `stochasticKoopman`. -/
theorem stochasticKoopman_def (sys : NonlinearStochasticSystem n Ξ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    stochasticKoopman sys φ = fun x ↦ ∫ ξ, φ (sys.step x ξ) ∂sys.noiseLaw :=
  (rfl)

@[grind =]
theorem stochasticKoopman_apply (sys : NonlinearStochasticSystem n Ξ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stochasticKoopman sys φ x = ∫ ξ, φ (sys.step x ξ) ∂sys.noiseLaw :=
  (rfl)

@[simp, grind =]
theorem stochasticKoopman_zero (sys : NonlinearStochasticSystem n Ξ)
    (x : EuclideanSpace ℝ (Fin n)) :
    stochasticKoopman sys 0 x = 0 := by
  simp [stochasticKoopman]

/-- Scalar homogeneity of the stochastic Koopman operator. -/
theorem stochasticKoopman_smul (sys : NonlinearStochasticSystem n Ξ)
    (c : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    stochasticKoopman sys (c • φ) x = c * stochasticKoopman sys φ x := by
  simp [stochasticKoopman, MeasureTheory.integral_const_mul]

/-- Additivity of the stochastic Koopman operator on integrable observables. -/
theorem stochasticKoopman_add (sys : NonlinearStochasticSystem n Ξ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (h₁ : MeasureTheory.Integrable (fun ξ ↦ φ₁ (sys.step x ξ)) sys.noiseLaw)
    (h₂ : MeasureTheory.Integrable (fun ξ ↦ φ₂ (sys.step x ξ)) sys.noiseLaw) :
    stochasticKoopman sys (φ₁ + φ₂) x =
      stochasticKoopman sys φ₁ x + stochasticKoopman sys φ₂ x := by
  simp only [stochasticKoopman, Pi.add_apply]
  exact MeasureTheory.integral_add h₁ h₂

/-- The stochastic Koopman operator preserves constant observables when the disturbance law is a
probability measure. -/
@[simp]
theorem stochasticKoopman_const (sys : NonlinearStochasticSystem n Ξ)
    [MeasureTheory.IsProbabilityMeasure sys.noiseLaw] (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    stochasticKoopman sys (fun _ ↦ c) x = c := by
  simp [stochasticKoopman]

/-- Order monotonicity (positivity) of the stochastic Koopman operator on integrable scalar
observables. -/
theorem stochasticKoopman_mono (sys : NonlinearStochasticSystem n Ξ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (x : EuclideanSpace ℝ (Fin n))
    (h₁ : MeasureTheory.Integrable (fun ξ ↦ φ₁ (sys.step x ξ)) sys.noiseLaw)
    (h₂ : MeasureTheory.Integrable (fun ξ ↦ φ₂ (sys.step x ξ)) sys.noiseLaw)
    (hle : ∀ y, φ₁ y ≤ φ₂ y) :
    stochasticKoopman sys φ₁ x ≤ stochasticKoopman sys φ₂ x := by
  exact MeasureTheory.integral_mono h₁ h₂ (fun ξ ↦ hle (sys.step x ξ))

/-- Componentwise stochastic Koopman action $(\mathcal{K}\psi)(x) = \mathbb{E}[\psi(f(x, \xi))]$
on a vector-valued dictionary of observables $\psi : \mathbb{R}^n \to \mathbb{R}^N$. -/
noncomputable def liftedKoopman (sys : NonlinearStochasticSystem n Ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ stochasticKoopman sys (fun y ↦ ψ y i) x)

/-- Unfolding lemma for `liftedKoopman`. -/
theorem liftedKoopman_def (sys : NonlinearStochasticSystem n Ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    liftedKoopman sys ψ x =
      WithLp.toLp 2 (fun i : Fin N ↦ stochasticKoopman sys (fun y ↦ ψ y i) x) :=
  (rfl)

@[simp, grind =]
theorem liftedKoopman_apply (sys : NonlinearStochasticSystem n Ξ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    liftedKoopman sys ψ x i = stochasticKoopman sys (fun y ↦ ψ y i) x :=
  (rfl)

end StochasticKoopman

/-! ### 4. Stacked Lifted Segments and Multi-Rollout Lifted Hankel Operator -/

/-- The ambient $NL$-dimensional Euclidean space `EuclideanSpace ℝ (Fin L × Fin N)` of stacked
length-$L$ lifted trajectory segments $\mathbf{z}_{t:t+L-1} \in \mathbb{R}^{NL}$, indexed by
time offset `k : Fin L` and observable component `i : Fin N`. -/
abbrev LiftedSegmentSpace (L N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin L × Fin N)

/-- Canonical linear isometry equivalence identifying `LiftedSegmentSpace L N` with the flattened
Euclidean space `EuclideanSpace ℝ (Fin (N * L))`. -/
noncomputable def liftedSegmentSpaceEquiv (L N : ℕ) :
    LiftedSegmentSpace L N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N * L)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((Equiv.prodComm (Fin L) (Fin N)).trans finProdFinEquiv)

/-- The dimension of `LiftedSegmentSpace L N` over $\mathbb{R}$ is $L N$. -/
theorem finrank_liftedSegmentSpace (L N : ℕ) :
    Module.finrank ℝ (LiftedSegmentSpace L N) = L * N := by
  simp [LiftedSegmentSpace]

/-- The stacked length-$L$ vector segment $\mathbf{z}_{t:t+L-1} \in \mathbb{R}^{NL}$ formed from
a sequence $z : \mathbb{N} \to \mathbb{R}^N$ starting at time $t$. -/
def stackedVec {N : ℕ} (L : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    LiftedSegmentSpace L N :=
  WithLp.toLp 2 (fun p : Fin L × Fin N ↦ z (t + p.1.1) p.2)

/-- Unfolding lemma for `stackedVec`. -/
theorem stackedVec_def {N : ℕ} (L : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    stackedVec L z t = WithLp.toLp 2 (fun p : Fin L × Fin N ↦ z (t + p.1.1) p.2) :=
  (rfl)

@[simp, grind =]
theorem stackedVec_apply {N : ℕ} (L : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ)
    (p : Fin L × Fin N) :
    stackedVec L z t p = z (t + p.1.1) p.2 :=
  (rfl)

/-- The stacked length-$L$ lifted segment
$\mathbf{z}_{t:t+L-1} = [\psi(x_t)^\top, \dots, \psi(x_{t+L-1})^\top]^\top \in \mathbb{R}^{NL}$
along a state trajectory $x : \mathbb{N} \to \mathbb{R}^n$ starting at time $t$
(Eq. `\label{eq:stacked_segment}`). -/
def stackedSegment {n N : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : LiftedSegmentSpace L N :=
  WithLp.toLp 2 (fun p : Fin L × Fin N ↦ ψ (x (t + p.1.1)) p.2)

/-- Unfolding lemma for `stackedSegment`. -/
theorem stackedSegment_def {n N : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    stackedSegment ψ L x t =
      WithLp.toLp 2 (fun p : Fin L × Fin N ↦ ψ (x (t + p.1.1)) p.2) :=
  (rfl)

@[simp, grind =]
theorem stackedSegment_apply {n N : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) (p : Fin L × Fin N) :
    stackedSegment ψ L x t p = ψ (x (t + p.1.1)) p.2 :=
  (rfl)

/-- Stacking a lifted state trajectory agrees with `stackedVec` applied to `liftedState ψ x`. -/
theorem stackedSegment_eq_stackedVec {n N : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (L : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    stackedSegment ψ L x t = stackedVec L (liftedState ψ x) t :=
  (rfl)

/-- A dataset of trajectory segments in $\mathbb{R}^n$ indexed by a finite index type $\iota$.
For each sample index $s \in \iota$, `D.segment s k` is the state at time offset $k$ within segment
$s$. -/
@[ext]
structure RolloutDataset (n : ℕ) (ι : Type*) [Fintype ι] where
  /-- The state sequence `k ↦ segment s k` associated with sample index `s : ι`. -/
  segment : ι → ℕ → EuclideanSpace ℝ (Fin n)

/-- The composite column index type $\Sigma_{j=1}^M \mathrm{Fin}(T_j - L + 2)$ for a multi-rollout
dataset $\mathcal{D} = \{\{x_t^{(j)}\}_{t=0}^{T_j}\}_{j=1}^M$ at horizon $L$
(Eq. `\label{eq:multirollout_matrix}`). -/
abbrev MultiRolloutIndex {M : ℕ} (T : Fin M → ℕ) (L : ℕ) : Type :=
  Σ j : Fin M, Fin (T j + 2 - L)

/-- The total number of length-$L$ segments across $M$ rollouts of lengths $T_1, \dots, T_M$ is
$\tau = \sum_{j=1}^M (T_j - L + 2)$. -/
theorem card_multiRolloutIndex {M : ℕ} (T : Fin M → ℕ) (L : ℕ) :
    Fintype.card (MultiRolloutIndex T L) = ∑ j : Fin M, (T j + 2 - L) := by
  simp [MultiRolloutIndex]

/-- A window start time `t : ℕ` lies in the index range `Fin (T j + 2 - L)` of rollout `j` if and
only if $t + L - 1 \le T_j$ whenever $L > 0$ (Section II). -/
theorem mem_multiRolloutIndex_iff_add_sub_le {M : ℕ} (T : Fin M → ℕ) {L : ℕ} (hL : 0 < L)
    (j : Fin M) (t : ℕ) :
    t < T j + 2 - L ↔ t + L - 1 ≤ T j := by
  omega

/-- Construct a `RolloutDataset` from $M$ state trajectories $\{x_t^{(j)}\}_{t=0}^{T_j}$ and
horizon $L$, indexing each window $(j, t)$ with $0 \le t \le T_j - L + 1$ by the shifted sequence
$k \mapsto x_{t+k}^{(j)}$. -/
def RolloutDataset.ofMultiRollout {n M : ℕ} (T : Fin M → ℕ) (L : ℕ)
    (x : Fin M → ℕ → EuclideanSpace ℝ (Fin n)) :
    RolloutDataset n (MultiRolloutIndex T L) where
  segment p k := x p.1 (p.2.1 + k)

@[simp, grind =]
theorem RolloutDataset.ofMultiRollout_segment {n M : ℕ} (T : Fin M → ℕ) (L : ℕ)
    (x : Fin M → ℕ → EuclideanSpace ℝ (Fin n)) (p : MultiRolloutIndex T L) (k : ℕ) :
    (RolloutDataset.ofMultiRollout T L x).segment p k = x p.1 (p.2.1 + k) :=
  (rfl)

/-- The stacked lifted segment of `RolloutDataset.ofMultiRollout` at index $(j, t)$ is the
length-$L$ segment $\mathbf{z}_{t:t+L-1}^{(j)}$ of rollout $j$ starting at time $t$. -/
@[simp, grind =]
theorem stackedSegment_ofMultiRollout {n N M : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (T : Fin M → ℕ) (L : ℕ) (x : Fin M → ℕ → EuclideanSpace ℝ (Fin n))
    (p : MultiRolloutIndex T L) :
    stackedSegment ψ L ((RolloutDataset.ofMultiRollout T L x).segment p) 0 =
      stackedSegment ψ L (x p.1) p.2.1 := by
  ext q
  simp

section LiftedHankel

variable {n N : ℕ} {ι : Type*} [Fintype ι]

/-- The multi-rollout lifted Hankel operator
$H_L(\mathcal{D}; \psi) : \mathbb{R}^\iota \to \mathbb{R}^{NL}$ whose column at index $s \in \iota$
is the stacked length-$L$ lifted segment of `D.segment s`
(Eq. `\label{eq:multirollout_matrix}`). -/
noncomputable def liftedHankelMap (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] LiftedSegmentSpace L N where
  toFun w := ∑ s : ι, w s • stackedSegment ψ L (D.segment s) 0
  map_add' w₁ w₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, ← Finset.smul_sum]

/-- Unfolding lemma for `liftedHankelMap`. -/
theorem liftedHankelMap_def (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (w : EuclideanSpace ℝ ι) :
    liftedHankelMap D ψ L w = ∑ s : ι, w s • stackedSegment ψ L (D.segment s) 0 :=
  (rfl)

@[grind =]
theorem liftedHankelMap_apply (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (w : EuclideanSpace ℝ ι) :
    liftedHankelMap D ψ L w = ∑ s : ι, w s • stackedSegment ψ L (D.segment s) 0 :=
  (rfl)

/-- Coordinatewise action of `liftedHankelMap`: the `(k, i)`-entry of $H_L(\mathcal{D}; \psi) w$
is $\sum_{s \in \iota} \psi(x_k^{(s)})_i \, w_s$ (Eq. `\label{eq:multirollout_matrix}`). -/
@[simp, grind =]
theorem liftedHankelMap_apply_coord (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (w : EuclideanSpace ℝ ι) (k : Fin L) (i : Fin N) :
    liftedHankelMap D ψ L w (k, i) = ∑ s : ι, ψ (D.segment s k.1) i * w s := by
  simp [liftedHankelMap_apply, mul_comm]

/-- Evaluating `liftedHankelMap` on a scaled standard basis vector selects the corresponding column
of the multi-rollout lifted Hankel matrix. -/
@[simp, grind =]
theorem liftedHankelMap_single [DecidableEq ι] (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) (s : ι) (c : ℝ) :
    liftedHankelMap D ψ L (EuclideanSpace.single s c) =
      c • stackedSegment ψ L (D.segment s) 0 := by
  simp [liftedHankelMap_apply, PiLp.single_apply]

/-- The image of the multi-rollout lifted Hankel operator is the linear span of its sampled
length-$L$ lifted trajectory segments. -/
theorem range_liftedHankelMap (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    LinearMap.range (liftedHankelMap D ψ L) =
      Submodule.span ℝ (Set.range fun s : ι ↦ stackedSegment ψ L (D.segment s) 0) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, rfl⟩
    rw [liftedHankelMap_apply]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    exact Submodule.smul_mem _ (w s) (Submodule.subset_span ⟨s, rfl⟩)
  · rintro _ ⟨s, rfl⟩
    refine ⟨EuclideanSpace.single s 1, ?_⟩
    simp

/-- The $s$-th coordinate of the adjoint Hankel operator $H_L(\mathcal{D}; \psi)^\top v$ is the
inner product of the $s$-th lifted segment with $v$. -/
@[simp, grind =]
theorem liftedHankelMap_adjoint_apply (D : RolloutDataset n ι)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (L : ℕ)
    (v : LiftedSegmentSpace L N) (s : ι) :
    (liftedHankelMap D ψ L).adjoint v s = ⟪stackedSegment ψ L (D.segment s) 0, v⟫_ℝ := by
  classical
  have h1 : (liftedHankelMap D ψ L).adjoint v s =
      ⟪EuclideanSpace.single s (1 : ℝ), (liftedHankelMap D ψ L).adjoint v⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [h1, LinearMap.adjoint_inner_right, liftedHankelMap_single, one_smul]

end LiftedHankel

/-! ### 5. Planar Quadrotor State, Parameters, and Inputs (Example 2) -/

/-- The 6-dimensional planar quadrotor state space $x = [p_y, p_z, \phi, \dot p_y, \dot p_z,
\dot\phi]^\top \in \mathbb{R}^6$ (Subsection IV-B). -/
abbrev QuadrotorState : Type :=
  EuclideanSpace ℝ (Fin 6)

/-- Lateral position $p_y = x_0$. -/
def QuadrotorState.py (x : QuadrotorState) : ℝ := x 0

/-- Altitude $p_z = x_1$. -/
def QuadrotorState.pz (x : QuadrotorState) : ℝ := x 1

/-- Roll angle $\phi = x_2$. -/
def QuadrotorState.phi (x : QuadrotorState) : ℝ := x 2

/-- Lateral velocity $\dot p_y = x_3$. -/
def QuadrotorState.vy (x : QuadrotorState) : ℝ := x 3

/-- Vertical velocity $\dot p_z = x_4$. -/
def QuadrotorState.vz (x : QuadrotorState) : ℝ := x 4

/-- Roll angular velocity $\dot\phi = x_5$. -/
def QuadrotorState.omega (x : QuadrotorState) : ℝ := x 5

/-- Physical parameters $(m, J, g)$ of the planar quadrotor
(Eq. `\label{eq:quadrotor_dynamics}`). -/
@[ext]
structure QuadrotorParams where
  /-- Vehicle mass $m$ (kg). -/
  mass : ℝ
  /-- Moment of inertia $J$ about the roll axis. -/
  inertia : ℝ
  /-- Gravitational acceleration $g$. -/
  gravity : ℝ

/-- Physical positivity predicate $m > 0$, $J > 0$, and $g > 0$ on `QuadrotorParams`
(Eq. `\label{eq:quadrotor_dynamics}`). -/
def QuadrotorParams.IsPhysical (p : QuadrotorParams) : Prop :=
  0 < p.mass ∧ 0 < p.inertia ∧ 0 < p.gravity

/-- Characterizing lemma for `QuadrotorParams.IsPhysical`. -/
@[simp, grind =]
theorem QuadrotorParams.isPhysical_iff (p : QuadrotorParams) :
    p.IsPhysical ↔ 0 < p.mass ∧ 0 < p.inertia ∧ 0 < p.gravity :=
  Iff.rfl

/-- Control inputs $(u_1, u_2)$ and wind disturbances $(\eta_y, \eta_z)$ of the planar quadrotor
(Eq. `\label{eq:quadrotor_dynamics}`). -/
@[ext]
structure QuadrotorInput where
  /-- Thrust control input $u_1$. -/
  u1 : ℝ
  /-- Roll torque control input $u_2$. -/
  u2 : ℝ
  /-- Horizontal stochastic wind disturbance $\eta_y$. -/
  etaY : ℝ
  /-- Vertical stochastic wind disturbance $\eta_z$. -/
  etaZ : ℝ

end Papers.arxiv_2609_06875
