module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2610_36097.Defs

/-!
# Algorithms 1 & 2, Tuning Constants, Learners, Adversaries, and Minimax Definitions

Shared definitions for the standalone shifted-loss FTRL algorithm (`alg:one-clock`), the
FTL/FTRL switching extension (`alg:lp-hybrid`), tuning and FTL constants, causal/randomized
learners, adaptive adversaries, coupled game trajectories, minimax regret, and uniform
small-loss coefficients (`leastCoeff`, `infSmallLossCoeff`) in `arXiv:2610.36097v1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Algorithm 1 (`alg:one-clock`) and Algorithm 2 (`alg:lp-hybrid`) -/

section AlgorithmDefs

/-- State `(Y_t, S_t)` of Algorithm 1 (`alg:one-clock`). -/
@[ext]
structure OneClockState (d : ℕ) where
  /-- Negative cumulative loss $Y_t$. -/
  y : EuclideanSpace ℝ (Fin d)
  /-- Cumulative shifted loss $S_t$. -/
  shiftedSum : ℝ

/-- Single step update of Algorithm 1 (`alg:one-clock`). -/
def oneClockStep {d : ℕ} (p : ℝ) (s : OneClockState d)
    (loss : EuclideanSpace ℝ (Fin d)) : OneClockState d :=
  let x := actionOf p s.shiftedSum s.y
  ⟨s.y - loss, s.shiftedSum + shiftedLoss p x loss⟩

/-- Pointwise unfolding of `oneClockStep`. -/
theorem oneClockStep_apply {d : ℕ} (p : ℝ) (s : OneClockState d)
    (loss : EuclideanSpace ℝ (Fin d)) :
    oneClockStep p s loss =
      ⟨s.y - loss, s.shiftedSum + shiftedLoss p (actionOf p s.shiftedSum s.y) loss⟩ := by rfl

/-- State sequence of Algorithm 1 (`alg:one-clock`) on loss stream `θ`. -/
def algOneClockState {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → OneClockState d
  | 0 => ⟨0, 0⟩
  | t + 1 => oneClockStep p (algOneClockState p θ t) (θ t)

/-- Base case of `algOneClockState`. -/
@[simp]
theorem algOneClockState_zero {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    algOneClockState p θ 0 = ⟨0, 0⟩ := by rfl

/-- Recursive step of `algOneClockState`. -/
@[simp]
theorem algOneClockState_succ {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    algOneClockState p θ (t + 1) = oneClockStep p (algOneClockState p θ t) (θ t) := by rfl

/-- Played action sequence $x_t = x(S_{t-1}, Y_{t-1})$ of Algorithm 1 (`alg:one-clock`). -/
def algOneClockAction {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  let s := algOneClockState p θ t
  actionOf p s.shiftedSum s.y

/-- Pointwise unfolding of `algOneClockAction`. -/
theorem algOneClockAction_apply {d : ℕ} (p : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    algOneClockAction p θ t =
      actionOf p (algOneClockState p θ t).shiftedSum (algOneClockState p θ t).y := by rfl

/-- Active mode of Algorithm 2 (`alg:lp-hybrid`). -/
inductive HybridMode : Type
  /-- Full-history follow-the-leader mode. -/
  | ftl
  /-- Follow-the-regularised-leader mode tuned by FTRL shifted losses `U`. -/
  | ftrl
  deriving DecidableEq

/-- Switching offset constant $c = 2^{1/r} \in (1, 2)$. -/
def hybridC (p : ℝ) : ℝ := (2 : ℝ) ^ (1 / dualExp p)

/-- Pointwise unfolding of `hybridC`. -/
theorem hybridC_apply (p : ℝ) : hybridC p = (2 : ℝ) ^ (1 / dualExp p) := by rfl

/-- Internal state `(Y_t, A_t, Q_t, M_t, U_t, mode)` of Algorithm 2 (`alg:lp-hybrid`). -/
@[ext]
structure HybridState (d : ℕ) where
  /-- Negative cumulative loss $Y_t$. -/
  y : EuclideanSpace ℝ (Fin d)
  /-- Accumulated FTL-round regret $A_t$. -/
  A : ℝ
  /-- Accumulated FTRL-round regret $Q_t$. -/
  Q : ℝ
  /-- Running maximum $M_t = \max\{0, Q_1, \dots, Q_t\}$. -/
  M : ℝ
  /-- Cumulative shifted loss on FTRL rounds $U_t$. -/
  U : ℝ
  /-- Current active mode (`ftl` or `ftrl`). -/
  mode : HybridMode

/-- Single step update of Algorithm 2 (`alg:lp-hybrid`). -/
def hybridStep {d : ℕ} (p : ℝ) (s : HybridState d)
    (loss : EuclideanSpace ℝ (Fin d)) : HybridState d :=
  if s.mode = .ftl then
    let x := ftlSelect p s.y
    let y' := s.y - loss
    let A' := s.A + supportFun p y' - supportFun p s.y + ⟪x, loss⟫_ℝ
    let mode' := if 4 * (hybridC p + s.M) < A' then HybridMode.ftrl else HybridMode.ftl
    ⟨y', A', s.Q, s.M, s.U, mode'⟩
  else
    let x := actionOf p s.U s.y
    let y' := s.y - loss
    let Q' := s.Q + supportFun p y' - supportFun p s.y + ⟪x, loss⟫_ℝ
    let M' := max s.M Q'
    let U' := s.U + shiftedLoss p x loss
    let mode' := if s.A < 2 * (hybridC p + M') then HybridMode.ftl else HybridMode.ftrl
    ⟨y', s.A, Q', M', U', mode'⟩

/-- Pointwise unfolding of `hybridStep` in `.ftl` mode. -/
@[simp]
theorem hybridStep_ftl {d : ℕ} (p : ℝ) {s : HybridState d} (hm : s.mode = .ftl)
    (loss : EuclideanSpace ℝ (Fin d)) :
    hybridStep p s loss =
      let x := ftlSelect p s.y
      let y' := s.y - loss
      let A' := s.A + supportFun p y' - supportFun p s.y + ⟪x, loss⟫_ℝ
      ⟨y', A', s.Q, s.M, s.U, if 4 * (hybridC p + s.M) < A' then .ftrl else .ftl⟩ := by
  simp [hybridStep, hm]

/-- Pointwise unfolding of `hybridStep` in `.ftrl` mode. -/
@[simp]
theorem hybridStep_ftrl {d : ℕ} (p : ℝ) {s : HybridState d} (hm : s.mode = .ftrl)
    (loss : EuclideanSpace ℝ (Fin d)) :
    hybridStep p s loss =
      let x := actionOf p s.U s.y
      let y' := s.y - loss
      let Q' := s.Q + supportFun p y' - supportFun p s.y + ⟪x, loss⟫_ℝ
      let M' := max s.M Q'
      ⟨y', s.A, Q', M', s.U + shiftedLoss p x loss,
        if s.A < 2 * (hybridC p + M') then .ftl else .ftrl⟩ := by
  simp [hybridStep, hm]

/-- State sequence of Algorithm 2 (`alg:lp-hybrid`) on loss stream `θ`. -/
def algLpHybridState {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → HybridState d
  | 0 => ⟨0, 0, 0, 0, 0, .ftl⟩
  | t + 1 => hybridStep p (algLpHybridState p θ t) (θ t)

/-- Base case of `algLpHybridState`. -/
@[simp]
theorem algLpHybridState_zero {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    algLpHybridState p θ 0 = ⟨0, 0, 0, 0, 0, .ftl⟩ := by rfl

/-- Recursive step of `algLpHybridState`. -/
@[simp]
theorem algLpHybridState_succ {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    algLpHybridState p θ (t + 1) = hybridStep p (algLpHybridState p θ t) (θ t) := by rfl

/-- Played action at step `t` from a `HybridState`. -/
def hybridStateAction {d : ℕ} (p : ℝ) (s : HybridState d) : EuclideanSpace ℝ (Fin d) :=
  if s.mode = .ftl then ftlSelect p s.y else actionOf p s.U s.y

/-- Pointwise unfolding of `hybridStateAction`. -/
theorem hybridStateAction_apply {d : ℕ} (p : ℝ) (s : HybridState d) :
    hybridStateAction p s =
      if s.mode = .ftl then ftlSelect p s.y else actionOf p s.U s.y := by rfl

/-- Played action sequence of Algorithm 2 (`alg:lp-hybrid`) on loss stream `θ`. -/
def algLpHybridAction {d : ℕ} (p : ℝ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  hybridStateAction p (algLpHybridState p θ t)

/-- Pointwise unfolding of `algLpHybridAction`. -/
theorem algLpHybridAction_apply {d : ℕ} (p : ℝ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    algLpHybridAction p θ t = hybridStateAction p (algLpHybridState p θ t) := by rfl

/-- Tuning stability coefficient $\Upsilon_0$ from Proposition `prop:tuning`. -/
def tuningUpsilon0 (p : ℝ) : ℝ :=
  max (5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1))))
    (Real.sqrt 6 * (barKappa p / mp p))

/-- Pointwise unfolding of `tuningUpsilon0`. -/
theorem tuningUpsilon0_def (p : ℝ) :
    tuningUpsilon0 p =
      max (5 * (3 : ℝ) ^ (1 / 2 - 1 / p) * epsP p ^ (-(1 / (p - 1))))
        (Real.sqrt 6 * (barKappa p / mp p)) := by rfl

/-- Crossover potential charge $J_* = \varepsilon_p (d_* + 2)^{1/r} \mathbf{1}\{p > 2\}$. -/
def tuningJump (d : ℕ) (p : ℝ) : ℝ :=
  if 2 < p then epsP p * (dStar d p + 2) ^ (1 / dualExp p) else 0

/-- Pointwise unfolding of `tuningJump`. -/
theorem tuningJump_apply (d : ℕ) (p : ℝ) :
    tuningJump d p = if 2 < p then epsP p * (dStar d p + 2) ^ (1 / dualExp p) else 0 := by rfl

/-- Combined stability coefficient $\Upsilon = \Upsilon_0 + 3 \varepsilon_p \mathbf{1}\{p > 2\}$.
-/
def tuningUpsilon (p : ℝ) : ℝ :=
  tuningUpsilon0 p + if 2 < p then 3 * epsP p else 0

/-- Pointwise unfolding of `tuningUpsilon`. -/
theorem tuningUpsilon_apply (p : ℝ) :
    tuningUpsilon p = tuningUpsilon0 p + if 2 < p then 3 * epsP p else 0 := by rfl

/-- Regularisation-cost bound $\mathcal C(u) = c + \frac{1}{\sqrt 2} +
(1 + \frac{1}{\sqrt 2}) W_p(u, d_*)$. -/
def tuningCap (d : ℕ) (p u : ℝ) : ℝ :=
  hybridC p + 1 / Real.sqrt 2 +
    (1 + 1 / Real.sqrt 2) *
      min (u ^ (1 / dualExp p)) (dStar d p ^ (1 / 2 - 1 / p) * Real.sqrt u)

/-- Unfolding of `tuningCap`. -/
theorem tuningCap_apply (d : ℕ) (p u : ℝ) :
    tuningCap d p u =
      hybridC p + 1 / Real.sqrt 2 +
        (1 + 1 / Real.sqrt 2) *
          min (u ^ (1 / dualExp p)) (dStar d p ^ (1 / 2 - 1 / p) * Real.sqrt u) := by rfl

/-- Additive constant $A_{\mathrm{sw}} = 2 - c + 15(c + 1/\sqrt 2)$ in `lem:calibrated-cost`. -/
def hybridAsw (p : ℝ) : ℝ :=
  2 - hybridC p + 15 * (hybridC p + 1 / Real.sqrt 2)

/-- Pointwise unfolding of `hybridAsw`. -/
theorem hybridAsw_apply (p : ℝ) :
    hybridAsw p = 2 - hybridC p + 15 * (hybridC p + 1 / Real.sqrt 2) := by rfl

/-- Profile coefficient $B_{\mathrm{sw}} = 5[2\Upsilon + 3(1 + 1/\sqrt 2)]$ in
`lem:calibrated-cost`. -/
def hybridBsw (p : ℝ) : ℝ :=
  5 * (2 * tuningUpsilon p + 3 * (1 + 1 / Real.sqrt 2))

/-- Pointwise unfolding of `hybridBsw`. -/
theorem hybridBsw_apply (p : ℝ) :
    hybridBsw p = 5 * (2 * tuningUpsilon p + 3 * (1 + 1 / Real.sqrt 2)) := by rfl

/-- Radius cutoff $\bar R = (p - 1) / \log(2p - 2 + e)$ in `prop:ftl-log-p`. -/
def ftlCutoffR (p : ℝ) : ℝ :=
  (p - 1) / Real.log (2 * p - 2 + Real.exp 1)

/-- Pointwise unfolding of `ftlCutoffR`. -/
theorem ftlCutoffR_apply (p : ℝ) :
    ftlCutoffR p = (p - 1) / Real.log (2 * p - 2 + Real.exp 1) := by rfl

/-- Radius-cutoff slack multiplier $b_p(\bar R) = 1 / [(1 + \bar R)^{1/(2p - 2)} - 1]$. -/
def ftlCutoffB (p Rbar : ℝ) : ℝ :=
  1 / ((1 + Rbar) ^ (1 / (2 * p - 2)) - 1)

/-- Pointwise unfolding of `ftlCutoffB`. -/
theorem ftlCutoffB_apply (p Rbar : ℝ) :
    ftlCutoffB p Rbar = 1 / ((1 + Rbar) ^ (1 / (2 * p - 2)) - 1) := by rfl

/-- Asymptotically sharp FTL slack constant $C_p^{\mathrm{FTL}}$. -/
def ftlConst (p : ℝ) : ℝ :=
  max (2 * ftlCutoffR p + 2) (ftlCutoffB p (ftlCutoffR p))

/-- Pointwise unfolding of `ftlConst`. -/
theorem ftlConst_def (p : ℝ) :
    ftlConst p = max (2 * ftlCutoffR p + 2) (ftlCutoffB p (ftlCutoffR p)) := by rfl

end AlgorithmDefs

/-! ### 2. Causal / Randomized Learners, Adversaries, and Minimax Definitions -/

section ProtocolClasses

/-- Deterministic causality predicate for an action sequence `x` on domain `K`. -/
def IsCausalAction (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t θ, x t θ ∈ K) ∧
    (∀ t θ₁ θ₂, (∀ s < t, θ₁ s = θ₂ s) → x t θ₁ = x t θ₂)

/-- Unfolding of `IsCausalAction`. -/
theorem isCausalAction_def (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (x : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    IsCausalAction d K x ↔
      (∀ t θ, x t θ ∈ K) ∧
        (∀ t θ₁ θ₂, (∀ s < t, θ₁ s = θ₂ s) → x t θ₁ = x t θ₂) := by rfl

/-- A causal randomized learner playing inside `K ⊆ ℝ^d` using internal probability space `Ω`.
-/
structure RandomizedCausalLearner (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Probability sample space for internal randomisation. -/
  Ω : Type
  /-- Measurable structure on `Ω`. -/
  instMeas : MeasurableSpace Ω
  /-- Probability measure over internal randomisation. -/
  prob : Measure Ω
  /-- Proof that `prob` is a probability measure. -/
  instProb : IsProbabilityMeasure prob
  /-- Causal action rule at round `t`, seeing only the first `t` losses. -/
  step : (t : ℕ) → Ω → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  /-- Feasibility: played actions always lie in `K`. -/
  step_mem : ∀ t ω hist, step t ω hist ∈ K
  /-- Joint Borel measurability of round-`t` action with respect to `(ω, hist)`. -/
  step_measurable :
    ∀ t, Measurable (fun q : Ω × (Fin t → EuclideanSpace ℝ (Fin d)) ↦ step t q.1 q.2)

attribute [scoped instance] RandomizedCausalLearner.instMeas RandomizedCausalLearner.instProb

/-- Action sequence of a `RandomizedCausalLearner` against a deterministic loss stream `θ`. -/
def RandomizedCausalLearner.eval {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (ω : L.Ω) (t : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  L.step t ω (fun i : Fin t ↦ θ i.1)

/-- Pointwise unfolding of `RandomizedCausalLearner.eval`. -/
theorem RandomizedCausalLearner.eval_apply {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (ω : L.Ω) (t : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    L.eval ω t θ = L.step t ω (fun i : Fin t ↦ θ i.1) := by rfl

/-- Every sample path of a `RandomizedCausalLearner` is causal and feasible in `K`. -/
theorem RandomizedCausalLearner.isCausalAction_eval {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (L : RandomizedCausalLearner d K) (ω : L.Ω) :
    IsCausalAction d K (L.eval ω) := by
  refine ⟨fun t θ ↦ L.step_mem t ω _, fun t θ₁ θ₂ h ↦ ?_⟩
  simp only [eval_apply]
  congr 1
  ext i j
  have hi := h i.1 i.2
  simp [hi]

/-- Lift a measurable deterministic causal rule to a `RandomizedCausalLearner` on `Unit`. -/
@[expose]
def mkDeterministicLearner {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (step : (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (step_mem : ∀ t hist, step t hist ∈ K)
    (step_meas : ∀ t, Measurable (step t)) : RandomizedCausalLearner d K where
  Ω := Unit
  instMeas := inferInstance
  prob := Measure.dirac ()
  instProb := inferInstance
  step := fun t _ hist ↦ step t hist
  step_mem := fun t _ hist ↦ step_mem t hist
  step_measurable := fun t ↦ (step_meas t).comp measurable_snd

/-- Sample space of `mkDeterministicLearner`. -/
@[simp]
theorem mkDeterministicLearner_Ω {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (step : (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (step_mem : ∀ t hist, step t hist ∈ K) (step_meas : ∀ t, Measurable (step t)) :
    (mkDeterministicLearner step step_mem step_meas).Ω = Unit := by rfl

/-- Step rule of `mkDeterministicLearner`. -/
@[simp]
theorem mkDeterministicLearner_step {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (step : (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (step_mem : ∀ t hist, step t hist ∈ K) (step_meas : ∀ t, Measurable (step t))
    (t : ℕ) (ω : (mkDeterministicLearner step step_mem step_meas).Ω)
    (hist : Fin t → EuclideanSpace ℝ (Fin d)) :
    (mkDeterministicLearner step step_mem step_meas).step t ω hist = step t hist := by rfl

/-- Evaluation of `mkDeterministicLearner` against a loss stream `θ`. -/
@[simp]
theorem mkDeterministicLearner_eval {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (step : (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (step_mem : ∀ t hist, step t hist ∈ K) (step_meas : ∀ t, Measurable (step t))
    (ω : (mkDeterministicLearner step step_mem step_meas).Ω)
    (t : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (mkDeterministicLearner step step_mem step_meas).eval ω t θ =
      step t (fun i : Fin t ↦ θ i.1) := by rfl

/-- A possibly adaptive, randomized adversary choosing losses in `ℝ^d` from past actions and
losses. -/
structure Adversary (d : ℕ) where
  /-- Probability sample space for the adversary's randomisation. -/
  Ω : Type
  /-- Measurable structure on `Ω`. -/
  instMeas : MeasurableSpace Ω
  /-- Probability measure over the adversary's randomisation. -/
  prob : Measure Ω
  /-- Proof that `prob` is a probability measure. -/
  instProb : IsProbabilityMeasure prob
  /-- Adaptive loss rule at round `t`, seeing past action-loss pairs `(x_s, θ_s)` for `s < t`. -/
  step : (t : ℕ) → Ω →
    (Fin t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d)
  /-- Joint Borel measurability of round-`t` loss with respect to `(ω, hist)`. -/
  step_measurable : ∀ t, Measurable (fun q :
    Ω × (Fin t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ step t q.1 q.2)

attribute [scoped instance] Adversary.instMeas Adversary.instProb

/-- Prefix of coupled action-loss pairs `n ↦ Fin n → (x_s, θ_s)` produced by learner `L` and
adversary `A`. -/
def coupledPrefix {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω) :
    (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => Fin.elim0
  | n + 1 =>
    let prev := coupledPrefix L A ωL ωA n
    let x := L.step n ωL (fun i : Fin n ↦ (prev i).2)
    let θ := A.step n ωA prev
    Fin.snoc prev (x, θ)

/-- Coupled action played at round `t` by learner `L` against adversary `A`. -/
def coupledAction {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω)
    (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (coupledPrefix L A ωL ωA (t + 1) (Fin.last t)).1

/-- Coupled loss chosen at round `t` by adversary `A` against learner `L`. -/
def coupledLoss {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω)
    (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (coupledPrefix L A ωL ωA (t + 1) (Fin.last t)).2

/-- Base case of `coupledPrefix`. -/
@[simp]
theorem coupledPrefix_zero {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω) :
    coupledPrefix L A ωL ωA 0 = Fin.elim0 := by rfl

/-- Recursive step of `coupledPrefix`. -/
@[simp]
theorem coupledPrefix_succ {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω) (n : ℕ) :
    coupledPrefix L A ωL ωA (n + 1) =
      let prev := coupledPrefix L A ωL ωA n
      Fin.snoc prev
        (L.step n ωL (fun i : Fin n ↦ (prev i).2), A.step n ωA prev) := by rfl

/-- Final entry of `coupledPrefix L A ωL ωA (n + 1)`. -/
@[simp]
theorem coupledPrefix_last {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω) (n : ℕ) :
    coupledPrefix L A ωL ωA (n + 1) (Fin.last n) =
      (L.step n ωL (fun i : Fin n ↦ (coupledPrefix L A ωL ωA n i).2),
        A.step n ωA (coupledPrefix L A ωL ωA n)) := by
  simp [coupledPrefix]

/-- Coupled trajectory prefix agrees with earlier prefixes on indices `< n`. -/
theorem coupledPrefix_castSucc {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω)
    (n : ℕ) (i : Fin n) :
    coupledPrefix L A ωL ωA (n + 1) i.castSucc = coupledPrefix L A ωL ωA n i := by
  simp [coupledPrefix]

/-- Pointwise unfolding of `coupledAction`. -/
theorem coupledAction_apply {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω)
    (t : ℕ) :
    coupledAction L A ωL ωA t = (coupledPrefix L A ωL ωA (t + 1) (Fin.last t)).1 := by rfl

/-- Pointwise unfolding of `coupledLoss`. -/
theorem coupledLoss_apply {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (A : Adversary d) (ωL : L.Ω) (ωA : A.Ω)
    (t : ℕ) :
    coupledLoss L A ωL ωA t = (coupledPrefix L A ωL ωA (t + 1) (Fin.last t)).2 := by rfl

/-- Admissible adversary class $\mathcal A$ from Proposition `prop:minimax`: unit dual-norm
losses, $H_T \le \bar H$, and $\Delta_T \le \bar\Delta$ on every path against every learner. -/
def AdmissibleAdversary (d : ℕ) (p : ℝ) (T : ℕ) (Hbar Deltabar : ℝ)
    (A : Adversary d) : Prop :=
  ∀ (L : RandomizedCausalLearner d (lpBall d p)) (ωL : L.Ω) (ωA : A.Ω),
    let θ := coupledLoss L A ωL ωA
    (∀ t < T, supportFun p (θ t) ≤ 1) ∧
      cumLossNorm p θ T ≤ Hbar ∧ slack p θ T ≤ Deltabar

/-- Unfolding of `AdmissibleAdversary`. -/
theorem AdmissibleAdversary_def (d : ℕ) (p : ℝ) (T : ℕ) (Hbar Deltabar : ℝ)
    (A : Adversary d) :
    AdmissibleAdversary d p T Hbar Deltabar A ↔
      ∀ (L : RandomizedCausalLearner d (lpBall d p)) (ωL : L.Ω) (ωA : A.Ω),
        let θ := coupledLoss L A ωL ωA
        (∀ t < T, supportFun p (θ t) ≤ 1) ∧
          cumLossNorm p θ T ≤ Hbar ∧ slack p θ T ≤ Deltabar := by rfl

/-- Expected coupled regret $\mathbb E_{\mathsf L, \mathsf A}[\Reg_T]$. -/
def expectedCoupledRegret {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (p : ℝ) (T : ℕ) (L : RandomizedCausalLearner d K) (A : Adversary d) : ℝ :=
  ∫ q : L.Ω × A.Ω, regret p (coupledAction L A q.1 q.2) (coupledLoss L A q.1 q.2) T
    ∂(L.prob.prod A.prob)

/-- Pointwise unfolding of `expectedCoupledRegret`. -/
theorem expectedCoupledRegret_apply {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (p : ℝ) (T : ℕ) (L : RandomizedCausalLearner d K) (A : Adversary d) :
    expectedCoupledRegret p T L A =
      ∫ q : L.Ω × A.Ω, regret p (coupledAction L A q.1 q.2) (coupledLoss L A q.1 q.2) T
        ∂(L.prob.prod A.prob) := by rfl

/-- Minimax regret value $\inf_{\mathsf L} \sup_{\mathsf A \in \mathcal A}
\mathbb E_{\mathsf L, \mathsf A}[\Reg_T]$. -/
def minimaxRegret (d : ℕ) (p : ℝ) (T : ℕ) (Hbar Deltabar : ℝ) : ℝ :=
  sInf (Set.range fun L : RandomizedCausalLearner d (lpBall d p) ↦
    sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
      expectedCoupledRegret p T L A = v})

/-- Pointwise unfolding of `minimaxRegret`. -/
theorem minimaxRegret_apply (d : ℕ) (p : ℝ) (T : ℕ) (Hbar Deltabar : ℝ) :
    minimaxRegret d p T Hbar Deltabar =
      sInf (Set.range fun L : RandomizedCausalLearner d (lpBall d p) ↦
        sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
          expectedCoupledRegret p T L A = v}) := by rfl

/-- Small-loss regret coefficient predicate for a family of randomized causal learners `L d T`. -/
def HasSmallLossCoeffFor (p C : ℝ)
    (L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)) : Prop :=
  ∀ d T : ℕ, 1 ≤ d → ∀ θ : ℕ → EuclideanSpace ℝ (Fin d),
    (∀ t < T, supportFun p (θ t) ≤ 1) →
      ∫ ω, regret p (fun t ↦ (L d T).eval ω t θ) θ T ∂(L d T).prob ≤
        C * (1 + widthProfile p (slack p θ T) d)

/-- Unfolding of `HasSmallLossCoeffFor`. -/
theorem HasSmallLossCoeffFor_iff (p C : ℝ)
    (L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)) :
    HasSmallLossCoeffFor p C L ↔
      ∀ d T : ℕ, 1 ≤ d → ∀ θ : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ t < T, supportFun p (θ t) ≤ 1) →
          ∫ ω, regret p (fun t ↦ (L d T).eval ω t θ) θ T ∂(L d T).prob ≤
            C * (1 + widthProfile p (slack p θ T) d) := by rfl

/-- Least uniform small-loss coefficient $C_{\mathsf L}(p)$ of a learner family `L`. -/
def leastCoeff (p : ℝ)
    (L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)) : ℝ :=
  sInf {C : ℝ | HasSmallLossCoeffFor p C L}

/-- Pointwise unfolding of `leastCoeff`. -/
theorem leastCoeff_apply (p : ℝ)
    (L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)) :
    leastCoeff p L = sInf {C : ℝ | HasSmallLossCoeffFor p C L} := by rfl

/-- Universal infimum $\inf_{\mathsf L} C_{\mathsf L}(p)$ over causal learners with finite
small-loss coefficient. -/
def infSmallLossCoeff (p : ℝ) : ℝ :=
  sInf {C : ℝ | ∃ L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p),
    HasSmallLossCoeffFor p C L}

/-- Pointwise unfolding of `infSmallLossCoeff`. -/
theorem infSmallLossCoeff_apply (p : ℝ) :
    infSmallLossCoeff p =
      sInf {C : ℝ | ∃ L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p),
        HasSmallLossCoeffFor p C L} := by rfl

/-- Any valid small-loss coefficient is nonnegative (tested at `d = 1, T = 0, θ = 0`). -/
theorem nonneg_of_hasSmallLossCoeffFor {p C : ℝ} (hp : 1 < p)
    {L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)}
    (hC : HasSmallLossCoeffFor p C L) : 0 ≤ C := by
  have h0 := hC 1 0 le_rfl (fun _ ↦ 0) (fun _ ht ↦ (Nat.not_lt_zero _ ht).elim)
  have hdr : dualExp p ≠ 0 := by
    rw [dualExp_apply]
    exact div_ne_zero (by linarith) (by linarith)
  have h1r : 1 / dualExp p ≠ 0 := one_div_ne_zero hdr
  have hsupp : supportFun p (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [supportFun_apply, WithLp.ofLp_zero, Convex.lpVecNorm_zero hdr]
  have hr0 : ∀ ω : (L 1 0).Ω,
      regret p (fun t ↦ (L 1 0).eval ω t (fun _ ↦ 0)) (fun _ ↦ 0) 0 = 0 := by
    intro ω
    rw [regret_apply, negCumLoss_zero, hsupp]
    simp
  have hsl : slack p (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 = 0 := by
    rw [slack_apply, cumLossNorm_zero, negCumLoss_zero, hsupp, sub_zero]
  have hwp : widthProfile p 0 1 = 0 := by
    rw [widthProfile_apply, Real.zero_rpow h1r]
    simp
  rw [hsl, hwp, add_zero, mul_one] at h0
  simp_rw [hr0] at h0
  simpa using h0

end ProtocolClasses

end Papers.arxiv_2610_36097
