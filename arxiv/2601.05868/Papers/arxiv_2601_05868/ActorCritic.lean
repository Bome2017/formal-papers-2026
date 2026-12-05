module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2601_05868.BayesianInverse
public import Papers.arxiv_2601_05868.ContaminantSetup
public import Papers.arxiv_2601_05868.SurrogateInversion

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Actor-Critic Neural Parameterizations, Sensor Box Safety, and LANO-Accelerated PGRL

This module formalizes Subsection 3.2 (`\label{subsection: actor-critic}`, lines 350–376),
Subsection 5.5 (`\label{alg: pgrl}`, lines 585–616), Subsection 6.3 (`\label{subsection: Optimal
sensor placement}`, line 738), and Subsection 7.3 (lines 975–990) of Kaichen Shen and Peng Chen,
*Sequential Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
Reinforcement Learning* (`arXiv:2601.05868v1`), under standard Lean axioms.

## Main declarations

- **Flattened state & state-action inputs**: `actorInputDim`, `criticInputDim`, `paddedHistoryVec`,
  `actorInputVec`, `criticInputVec`, `actorInputVec_injective`, `criticInputVec_injective`,
  `continuous_actorInputVec`, `continuous_criticInputVec`.
- **Actor network & sensor box safety**: `boxSigmoid`, `boxSigmoid_zero`, `boxSigmoid_neg`,
  `abs_boxSigmoid_lt`, `abs_boxSigmoid_le`, `hasDerivAt_boxSigmoid_coord`, `contDiff_boxSigmoid`,
  `twoHiddenLayerMlp`, `evalActorNet`, `continuous_evalActorNet`, `abs_evalActorNet_le`,
  `sensorStepBound`, `rolloutDesign`, `actorPolicy_sensorTrajectory_mem_box`.
- **Critic network, TD-MSE loss & LR schedule**: `evalCriticNet`, `continuous_evalCriticNet`,
  `criticTdTarget`, `criticTdLoss`, `criticTdLoss_succ`, `criticTdLoss_nonneg`,
  `criticTdLoss_eq_zero_iff`, `criticTdLoss_zero_stage_eq_zero_iff`, `networkCriticTdLoss`,
  `expLrSchedule`, `actorInitLr`, `criticInitLr`, `lrDecayFactor`, `expLrSchedule_pos`,
  `strictAnti_expLrSchedule`, `tendsto_expLrSchedule_atTop_zero`.
- **Algorithm 1 LANO-PGRL rollout & benchmark**: `surrogateStageObs`, `surrogateClosedLoopHistory`,
  `surrogateClosedLoopDesign`, `surrogateClosedLoopObs`, `lanoPgrlTerminalReward`,
  `lanoPgrlRollout`, `lanoPgrlTerminalReward_eq_covDOptimality`, `lanoPgrlTerminalReward_nonneg`,
  `abs_lanoPgrlTerminalReward_sub_map_le`, `benchmark_actor_critic_lano_rollout`.

## Source correspondence

From `main-r1.tex`: Subsection 3.2 (lines 350–376,
`\eqref{eq: state variable neural network input}`–`\eqref{eq: Q-network training loss function}`),
Subsection 5.5 (lines 585–616), Subsection 6.3 (line 738), and Subsection 7.3
(lines 975–990).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_05868

/-! ### 1. Fixed-Size Flattened Neural-Network State and State-Action Inputs -/

section FlattenedInputs
variable {N d_d d_y : ℕ}

private lemma fin_append_inj {α : Type*} {m n : ℕ} {a₁ a₂ : Fin m → α} {b₁ b₂ : Fin n → α} :
    Fin.append a₁ b₁ = Fin.append a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  · simpa only [Fin.append_left] using congrFun h (Fin.castAdd n i)
  · simpa only [Fin.append_right] using congrFun h (Fin.natAdd m j)

private lemma continuous_fin_append {X : Type*} [TopologicalSpace X] {m n : ℕ}
    {f : X → Fin m → ℝ} {g : X → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Fin.append (f x) (g x)) :=
  continuous_pi fun i ↦ Fin.addCases (m := m) (n := n)
    (motive := fun i ↦ Continuous (fun x ↦ Fin.append (f x) (g x) i))
    (fun i₀ ↦ by
      have h : Continuous (fun x ↦ f x i₀) := (continuous_apply i₀).comp hf
      simpa only [Fin.append_left] using h)
    (fun j₀ ↦ by
      have h : Continuous (fun x ↦ g x j₀) := (continuous_apply j₀).comp hg
      simpa only [Fin.append_right] using h) i

/-- Unified policy-network input dimension $N + ((N - 1) d_d + (N - 1) d_y)$. -/
@[expose] def actorInputDim (N d_d d_y : ℕ) : ℕ := N + ((N - 1) * d_d + (N - 1) * d_y)
/-- Definitional unfolding of `actorInputDim`. -/
theorem actorInputDim_def (N d_d d_y : ℕ) :
    actorInputDim N d_d d_y = N + ((N - 1) * d_d + (N - 1) * d_y) := by rfl
/-- Factored dimension formula `actorInputDim N d_d d_y = N + (N - 1) * (d_d + d_y)`. -/
theorem actorInputDim_eq (N d_d d_y : ℕ) :
    actorInputDim N d_d d_y = N + (N - 1) * (d_d + d_y) := by rw [actorInputDim_def, Nat.mul_add]
/-- Unified critic Q-network input dimension `actorInputDim N d_d d_y + d_d`. -/
@[expose] def criticInputDim (N d_d d_y : ℕ) : ℕ := actorInputDim N d_d d_y + d_d
/-- Definitional unfolding of `criticInputDim`. -/
theorem criticInputDim_def (N d_d d_y : ℕ) :
    criticInputDim N d_d d_y = actorInputDim N d_d d_y + d_d := by rfl

/-- Flattened fixed-size zero-padded history vector (`\eqref{eq: state variable neural network
input}`). -/
def paddedHistoryVec (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) :
    Fin ((N - 1) * d_d + (N - 1) * d_y) → ℝ :=
  Fin.append
    (fun q : Fin ((N - 1) * d_d) ↦
      (zeroPadHistory n x).1 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
    (fun q : Fin ((N - 1) * d_y) ↦
      (zeroPadHistory n x).2 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
/-- Definitional unfolding of `paddedHistoryVec`. -/
theorem paddedHistoryVec_def (n : Fin N)
    (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) : paddedHistoryVec n x =
      Fin.append (fun q ↦ (zeroPadHistory n x).1 (finProdFinEquiv.symm q).1
          (finProdFinEquiv.symm q).2)
        (fun q ↦ (zeroPadHistory n x).2 (finProdFinEquiv.symm q).1
          (finProdFinEquiv.symm q).2) := by rfl
/-- At initial stage `n.val = 0`, `paddedHistoryVec` vanishes identically. -/
@[simp, grind =] theorem paddedHistoryVec_of_val_eq_zero {n : Fin N} (hn : n.val = 0)
    (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) : paddedHistoryVec n x = 0 := by
  ext i; rw [paddedHistoryVec_def]
  refine Fin.addCases (m := (N - 1) * d_d) (n := (N - 1) * d_y)
    (motive := fun i ↦ Fin.append _ _ i = 0) (fun _ ↦ ?_) (fun _ ↦ ?_) i
  · simp [Fin.append_left, zeroPadHistory_def, hn]
  · simp [Fin.append_right, zeroPadHistory_def, hn]

/-- Unified policy-network input vector concatenating `oneHotStage n` and `paddedHistoryVec n x`. -/
def actorInputVec (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) :
    Fin (actorInputDim N d_d d_y) → ℝ := Fin.append (oneHotStage n) (paddedHistoryVec n x)
/-- Definitional unfolding of `actorInputVec`. -/
theorem actorInputVec_def (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) :
    actorInputVec n x = Fin.append (oneHotStage n) (paddedHistoryVec n x) := by rfl

/-- Unified critic Q-network input vector appending design `d` to `actorInputVec n x`. -/
def criticInputVec (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val)
    (d : Fin d_d → ℝ) : Fin (criticInputDim N d_d d_y) → ℝ := Fin.append (actorInputVec n x) d
/-- Definitional unfolding of `criticInputVec`. -/
theorem criticInputVec_def (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val)
    (d : Fin d_d → ℝ) : criticInputVec n x d = Fin.append (actorInputVec n x) d := by rfl

/-- **Joint injectivity of `actorInputVec`** across all stages and variable-length histories. -/
theorem actorInputVec_injective :
    Function.Injective (fun s : Σ n : Fin N,
        ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val ↦ actorInputVec s.1 s.2) := by
  intro s₁ s₂ h; dsimp only at h
  rw [actorInputVec_def, actorInputVec_def] at h
  change Fin.append (oneHotStage s₁.1) (paddedHistoryVec s₁.1 s₁.2) =
    Fin.append (oneHotStage s₂.1) (paddedHistoryVec s₂.1 s₂.2) at h
  rw [fin_append_inj] at h; rcases h with ⟨hstage, hpad⟩
  rw [paddedHistoryVec_def, paddedHistoryVec_def, fin_append_inj] at hpad; rcases hpad with ⟨hd, hy⟩
  have hzp : zeroPadHistory s₁.1 s₁.2 = zeroPadHistory s₂.1 s₂.2 := by
    refine Prod.ext (funext fun i ↦ funext fun k ↦ ?_) (funext fun i ↦ funext fun k ↦ ?_)
    · simpa only [finProdFinEquiv.symm_apply_apply] using congrFun hd (finProdFinEquiv (i, k))
    · simpa only [finProdFinEquiv.symm_apply_apply] using congrFun hy (finProdFinEquiv (i, k))
  exact zeroPadHistory_injective (Prod.ext hstage hzp)

/-- **Joint injectivity of `criticInputVec`** across all stages, histories, and designs. -/
theorem criticInputVec_injective :
    Function.Injective (fun s : Σ n : Fin N,
        ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val × (Fin d_d → ℝ) ↦
      criticInputVec s.1 s.2.1 s.2.2) := by
  rintro ⟨n₁, x₁, d₁⟩ ⟨n₂, x₂, d₂⟩ h; dsimp only at h
  rw [criticInputVec_def, criticInputVec_def] at h
  change Fin.append (actorInputVec n₁ x₁) d₁ = Fin.append (actorInputVec n₂ x₂) d₂ at h
  rw [fin_append_inj] at h; rcases h with ⟨hact, rfl⟩
  cases @actorInputVec_injective N d_d d_y ⟨n₁, x₁⟩ ⟨n₂, x₂⟩ hact; rfl

/-- Continuity of `paddedHistoryVec n` on `ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val`. -/
theorem continuous_paddedHistoryVec (n : Fin N) :
    Continuous (paddedHistoryVec (d_d := d_d) (d_y := d_y) n) := by
  have hd : Continuous (fun (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val)
      (q : Fin ((N - 1) * d_d)) ↦
      (zeroPadHistory n x).1 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) := by
    refine continuous_pi fun q ↦ ?_; let p := finProdFinEquiv.symm q
    have hfun : (fun x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val ↦
        (zeroPadHistory n x).1 p.1 p.2) =
        fun x ↦ if h : p.1.val < n.val then (x ⟨p.1.val, h⟩).1 p.2 else 0 := by
      ext x; rw [zeroPadHistory_def]; dsimp only; split_ifs <;> rfl
    rw [hfun]; by_cases h : p.1.val < n.val
    · simp only [h, ↓reduceDIte]
      exact (continuous_apply p.2).comp
        (continuous_fst.comp (continuous_apply (⟨p.1.val, h⟩ : Fin n.val)))
    · simp only [h, ↓reduceDIte]; exact continuous_const
  have hy : Continuous (fun (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val)
      (q : Fin ((N - 1) * d_y)) ↦
      (zeroPadHistory n x).2 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2) := by
    refine continuous_pi fun q ↦ ?_; let p := finProdFinEquiv.symm q
    have hfun : (fun x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val ↦
        (zeroPadHistory n x).2 p.1 p.2) =
        fun x ↦ if h : p.1.val < n.val then (x ⟨p.1.val, h⟩).2 p.2 else 0 := by
      ext x; rw [zeroPadHistory_def]; dsimp only; split_ifs <;> rfl
    rw [hfun]; by_cases h : p.1.val < n.val
    · simp only [h, ↓reduceDIte]
      exact (continuous_apply p.2).comp
        (continuous_snd.comp (continuous_apply (⟨p.1.val, h⟩ : Fin n.val)))
    · simp only [h, ↓reduceDIte]; exact continuous_const
  exact continuous_fin_append hd hy

/-- Continuity of `actorInputVec n` on `ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val`. -/
theorem continuous_actorInputVec (n : Fin N) :
    Continuous (actorInputVec (d_d := d_d) (d_y := d_y) n) :=
  continuous_fin_append continuous_const (continuous_paddedHistoryVec n)

/-- Joint continuity of `(x, d) ↦ criticInputVec n x d`. -/
theorem continuous_criticInputVec (n : Fin N) :
    Continuous (fun p : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val × (Fin d_d → ℝ) ↦
      criticInputVec n p.1 p.2) :=
  continuous_fin_append ((continuous_actorInputVec n).comp continuous_fst) continuous_snd
end FlattenedInputs

/-! ### 2. Unified ReLU–Sigmoid Actor Network and All-Stage Sensor Box Safety -/

section ActorAndBoxSafety
variable {S N d_d d_y d_in d_out : ℕ}

/-- Symmetric box-scaled output sigmoid $b_i (2 \sigma(z_i) - 1)$ into $\prod_i [-b_i, b_i]$. -/
def boxSigmoid (bound : Fin d_d → ℝ) (z : Fin d_d → ℝ) (i : Fin d_d) : ℝ :=
  bound i * (2 * Real.sigmoid (z i) - 1)
/-- Function-level unfolding of `boxSigmoid`. -/
theorem boxSigmoid_def (bound : Fin d_d → ℝ) (z : Fin d_d → ℝ) :
    boxSigmoid bound z = fun i ↦ bound i * (2 * Real.sigmoid (z i) - 1) := by rfl
@[simp, grind =] theorem boxSigmoid_apply (bound : Fin d_d → ℝ) (z : Fin d_d → ℝ) (i : Fin d_d) :
    boxSigmoid bound z i = bound i * (2 * Real.sigmoid (z i) - 1) := by rfl
@[simp, grind =] theorem boxSigmoid_zero (bound : Fin d_d → ℝ) : boxSigmoid bound 0 = 0 := by
  ext i; simp [boxSigmoid_apply]
/-- Odd symmetry `boxSigmoid bound (-z) = -boxSigmoid bound z`. -/
theorem boxSigmoid_neg (bound : Fin d_d → ℝ) (z : Fin d_d → ℝ) :
    boxSigmoid bound (-z) = -boxSigmoid bound z := by
  ext i; simp only [boxSigmoid_apply, Pi.neg_apply, Real.sigmoid_neg]; ring
/-- Strict coordinatewise box bound `|boxSigmoid bound z i| < bound i` when `0 < bound i`. -/
theorem abs_boxSigmoid_lt {bound : Fin d_d → ℝ} (z : Fin d_d → ℝ) {i : Fin d_d}
    (hb : 0 < bound i) : |boxSigmoid bound z i| < bound i := by
  have hmid : |2 * Real.sigmoid (z i) - 1| < 1 :=
    abs_lt.mpr ⟨by linarith [Real.sigmoid_pos (z i)], by linarith [Real.sigmoid_lt_one (z i)]⟩
  rw [boxSigmoid_apply, abs_mul, abs_of_pos hb]; nlinarith
/-- Non-strict coordinatewise box bound `|boxSigmoid bound z i| ≤ bound i` when `0 ≤ bound i`. -/
theorem abs_boxSigmoid_le {bound : Fin d_d → ℝ} (z : Fin d_d → ℝ) {i : Fin d_d}
    (hb : 0 ≤ bound i) : |boxSigmoid bound z i| ≤ bound i := by
  rcases eq_or_lt_of_le hb with h0 | hpos
  · simp [boxSigmoid_apply, ← h0]
  · exact (abs_boxSigmoid_lt z hpos).le
/-- Interval membership `boxSigmoid bound z i ∈ Set.Icc (-bound i) (bound i)` for `0 ≤ bound i`. -/
theorem boxSigmoid_mem_Icc {bound : Fin d_d → ℝ} (z : Fin d_d → ℝ) {i : Fin d_d}
    (hb : 0 ≤ bound i) : boxSigmoid bound z i ∈ Set.Icc (-bound i) (bound i) :=
  abs_le.mp (abs_boxSigmoid_le z hb)
/-- Exact coordinate derivative of `boxSigmoid` along coordinate `i`. -/
theorem hasDerivAt_boxSigmoid_coord (bound : Fin d_d → ℝ) (z : Fin d_d → ℝ) (i : Fin d_d) :
    HasDerivAt (fun t : ℝ ↦ boxSigmoid bound (Function.update z i t) i)
      (2 * bound i * Real.sigmoid (z i) * (1 - Real.sigmoid (z i))) (z i) := by
  have hfun : (fun t : ℝ ↦ boxSigmoid bound (Function.update z i t) i) =
      fun t : ℝ ↦ bound i * (2 * Real.sigmoid t - 1) := by ext t; simp [boxSigmoid_apply]
  rw [hfun]
  convert (((Real.hasDerivAt_sigmoid (z i)).const_mul 2).sub_const 1).const_mul (bound i) using 1
  ring
/-- Global `C^∞` smoothness of `boxSigmoid bound` on `Fin d_d → ℝ`. -/
theorem contDiff_boxSigmoid (bound : Fin d_d → ℝ) : ContDiff ℝ ∞ (boxSigmoid bound) :=
  contDiff_pi.mpr fun i ↦ contDiff_const.mul ((contDiff_const.mul
    ((contDiff_sigmoid.of_le le_top).comp (contDiff_apply ℝ (fun _ : Fin d_d ↦ ℝ) i))).sub
    contDiff_const)
/-- Continuity of `boxSigmoid bound` on `Fin d_d → ℝ`. -/
theorem continuous_boxSigmoid (bound : Fin d_d → ℝ) : Continuous (boxSigmoid bound) :=
  (contDiff_boxSigmoid bound).continuous

/-- Two-hidden-layer MLP architecture of width `10 * d_in` matching Subsection 7.3 (line 980). -/
def twoHiddenLayerMlp (L₁ : NeuralNetwork.AffineLayer d_in (10 * d_in))
    (L₂ : NeuralNetwork.AffineLayer (10 * d_in) (10 * d_in))
    (L₃ : NeuralNetwork.AffineLayer (10 * d_in) d_out) : NeuralNetwork.ANNChain d_in d_out :=
  NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))
/-- Definitional unfolding of `twoHiddenLayerMlp`. -/
theorem twoHiddenLayerMlp_def (L₁ : NeuralNetwork.AffineLayer d_in (10 * d_in))
    (L₂ : NeuralNetwork.AffineLayer (10 * d_in) (10 * d_in))
    (L₃ : NeuralNetwork.AffineLayer (10 * d_in) d_out) : twoHiddenLayerMlp L₁ L₂ L₃ =
      NeuralNetwork.ANNChain.cons L₁
        (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃)) := by rfl
@[simp, grind =] theorem hiddenLength_twoHiddenLayerMlp
    (L₁ : NeuralNetwork.AffineLayer d_in (10 * d_in))
    (L₂ : NeuralNetwork.AffineLayer (10 * d_in) (10 * d_in))
    (L₃ : NeuralNetwork.AffineLayer (10 * d_in) d_out) :
    (twoHiddenLayerMlp L₁ L₂ L₃).hiddenLength = 2 := by simp [twoHiddenLayerMlp_def]
@[simp, grind =] theorem hiddenDim_twoHiddenLayerMlp
    (L₁ : NeuralNetwork.AffineLayer d_in (10 * d_in))
    (L₂ : NeuralNetwork.AffineLayer (10 * d_in) (10 * d_in))
    (L₃ : NeuralNetwork.AffineLayer (10 * d_in) d_out) :
    (twoHiddenLayerMlp L₁ L₂ L₃).hiddenDim = [10 * d_in, 10 * d_in] := by
  simp [twoHiddenLayerMlp_def]
/-- Explicit three-layer realization of `twoHiddenLayerMlp`. -/
theorem realize_twoHiddenLayerMlp (L₁ : NeuralNetwork.AffineLayer d_in (10 * d_in))
    (L₂ : NeuralNetwork.AffineLayer (10 * d_in) (10 * d_in))
    (L₃ : NeuralNetwork.AffineLayer (10 * d_in) d_out) (act : ℝ → ℝ) (x : Fin d_in → ℝ) :
    (twoHiddenLayerMlp L₁ L₂ L₃).realize act x =
      L₃.eval (NeuralNetwork.multidimAct act
        (L₂.eval (NeuralNetwork.multidimAct act (L₁.eval x)))) := by simp [twoHiddenLayerMlp_def]

/-- Unified ReLU–sigmoid actor policy network $\mathcal{P}_{\mathbf{w}}(n, \mathbf{x}_n)$. -/
def evalActorNet (chain : NeuralNetwork.ANNChain (actorInputDim N d_d d_y) d_d)
    (bound : Fin d_d → ℝ) (n : Fin N)
    (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) : Fin d_d → ℝ :=
  boxSigmoid bound (chain.realize NeuralNetwork.relu (actorInputVec n x))
/-- Definitional unfolding of `evalActorNet`. -/
theorem evalActorNet_def (chain : NeuralNetwork.ANNChain (actorInputDim N d_d d_y) d_d)
    (bound : Fin d_d → ℝ) (n : Fin N)
    (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) : evalActorNet chain bound n x =
      boxSigmoid bound (chain.realize NeuralNetwork.relu (actorInputVec n x)) := by rfl
/-- Continuity of the stage-$n$ actor map `x ↦ evalActorNet chain bound n x`. -/
theorem continuous_evalActorNet (chain : NeuralNetwork.ANNChain (actorInputDim N d_d d_y) d_d)
    (bound : Fin d_d → ℝ) (n : Fin N) : Continuous (evalActorNet chain bound n) :=
  (continuous_boxSigmoid bound).comp
    ((chain.continuous_realize NeuralNetwork.continuous_relu).comp (continuous_actorInputVec n))
/-- Uniform stagewise box constraint `|evalActorNet chain bound n x i| ≤ bound i` (`0 ≤ bound i`).
-/
theorem abs_evalActorNet_le (chain : NeuralNetwork.ANNChain (actorInputDim N d_d d_y) d_d)
    {bound : Fin d_d → ℝ} (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val)
    {i : Fin d_d} (hb : 0 ≤ bound i) : |evalActorNet chain bound n x i| ≤ bound i :=
  abs_boxSigmoid_le _ hb
/-- Strict stagewise box constraint `|evalActorNet chain bound n x i| < bound i` (`0 < bound i`). -/
theorem abs_evalActorNet_lt (chain : NeuralNetwork.ANNChain (actorInputDim N d_d d_y) d_d)
    {bound : Fin d_d → ℝ} (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val)
    {i : Fin d_d} (hb : 0 < bound i) : |evalActorNet chain bound n x i| < bound i :=
  abs_boxSigmoid_lt _ hb

/-- Per-stage design step-size bound vector in $\mathbb{R}^{2S}$ (§6.3, line 738). -/
def sensorStepBound (N : ℕ) (a₁ b₁ a₂ b₂ : Fin S → ℝ) (p₀ : Fin S → Fin 2 → ℝ)
    (q : Fin (2 * S)) : ℝ :=
  let s : Fin S := ⟨q.val / 2, by omega⟩
  if q.val % 2 = 0 then sensorClearanceX a₁ b₁ p₀ s / (N : ℝ)
  else sensorClearanceY a₂ b₂ p₀ s / (N : ℝ)
/-- Definitional unfolding of `sensorStepBound`. -/
theorem sensorStepBound_def (N : ℕ) (a₁ b₁ a₂ b₂ : Fin S → ℝ) (p₀ : Fin S → Fin 2 → ℝ)
    (q : Fin (2 * S)) : sensorStepBound N a₁ b₁ a₂ b₂ p₀ q =
      (let s : Fin S := ⟨q.val / 2, by omega⟩
       if q.val % 2 = 0 then sensorClearanceX a₁ b₁ p₀ s / (N : ℝ)
       else sensorClearanceY a₂ b₂ p₀ s / (N : ℝ)) := by rfl
@[simp, grind =] theorem sensorStepBound_even (N : ℕ) (a₁ b₁ a₂ b₂ : Fin S → ℝ)
    (p₀ : Fin S → Fin 2 → ℝ) (s : Fin S) (h : 2 * s.val < 2 * S := by omega) :
    sensorStepBound N a₁ b₁ a₂ b₂ p₀ ⟨2 * s.val, h⟩ = sensorClearanceX a₁ b₁ p₀ s / (N : ℝ) := by
  rw [sensorStepBound_def]
  have hmod : (2 * s.val) % 2 = 0 := by omega
  simp [hmod]
@[simp, grind =] theorem sensorStepBound_odd (N : ℕ) (a₁ b₁ a₂ b₂ : Fin S → ℝ)
    (p₀ : Fin S → Fin 2 → ℝ) (s : Fin S) (h : 2 * s.val + 1 < 2 * S := by omega) :
    sensorStepBound N a₁ b₁ a₂ b₂ p₀ ⟨2 * s.val + 1, h⟩ =
      sensorClearanceY a₂ b₂ p₀ s / (N : ℝ) := by
  rw [sensorStepBound_def]
  have hdiv : (⟨(2 * s.val + 1) / 2, by omega⟩ : Fin S) = s := Fin.ext (by dsimp; omega)
  simp [hdiv]

/-- Sequence of stage designs `d_n = π_n(x_n)` generated along `rolloutHistory π y_seq`. -/
def rolloutDesign {D Y : Type*} (π : PolicySeq D Y N) (y_seq : Fin N → Y) (n : Fin N) : D :=
  π n (rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt))
/-- Definitional unfolding of `rolloutDesign`. -/
theorem rolloutDesign_def {D Y : Type*} (π : PolicySeq D Y N) (y_seq : Fin N → Y) :
    rolloutDesign π y_seq = fun n ↦ π n (rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)) := by
  rfl
@[simp, grind =] theorem rolloutDesign_apply {D Y : Type*} (π : PolicySeq D Y N)
    (y_seq : Fin N → Y) (n : Fin N) :
    rolloutDesign π y_seq n = π n (rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)) := by rfl
/-- Every entry `j : Fin k` of `rolloutHistory π y_seq k hk` records `(rolloutDesign, y_seq)`. -/
theorem rolloutHistory_apply_eq {D Y : Type*} (π : PolicySeq D Y N) (y_seq : Fin N → Y) :
    ∀ {k : ℕ} (hk : k ≤ N) (j : Fin k), rolloutHistory π y_seq k hk j =
      (rolloutDesign π y_seq ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩,
        y_seq ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
  | 0, _, j => Fin.elim0 j
  | k + 1, hk, j => by
    rw [rolloutHistory_succ π y_seq hk]; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [mdpTransition_last, rolloutDesign_apply]
    · rw [mdpTransition_castSucc, rolloutHistory_apply_eq π y_seq (Nat.le_of_succ_le hk) i]; rfl

/-- **All-stage sensor box safety for unified ReLU–sigmoid actor policies**: when `1 ≤ N` and
sensor `s : Fin S` starts in `[a₁ s, b₁ s] × [a₂ s, b₂ s]`, the closed-loop rollout designs of
`evalActorNet chain (sensorStepBound N a₁ b₁ a₂ b₂ p₀)` for **any** network weights `chain` and
**any** observation sequence `y_seq` keep sensor `s` inside `[a₁ s, b₁ s] × [a₂ s, b₂ s]` at every
stage `k : Fin (N + 1)`. -/
theorem actorPolicy_sensorTrajectory_mem_box (hN : 1 ≤ N)
    (a₁ b₁ a₂ b₂ : Fin S → ℝ) (p₀ : Fin S → Fin 2 → ℝ)
    (chain : NeuralNetwork.ANNChain (actorInputDim N (2 * S) d_y) (2 * S))
    (y_seq : Fin N → Fin d_y → ℝ) {s : Fin S}
    (hp₀_x : p₀ s 0 ∈ Set.Icc (a₁ s) (b₁ s)) (hp₀_y : p₀ s 1 ∈ Set.Icc (a₂ s) (b₂ s))
    (k : Fin (N + 1)) :
    let bound := sensorStepBound N a₁ b₁ a₂ b₂ p₀
    let d_seq := rolloutDesign (evalActorNet chain bound) y_seq
    sensorTrajectory p₀ d_seq k s 0 ∈ Set.Icc (a₁ s) (b₁ s) ∧
      sensorTrajectory p₀ d_seq k s 1 ∈ Set.Icc (a₂ s) (b₂ s) := by
  intro bound d_seq
  have hcx : 0 ≤ sensorClearanceX a₁ b₁ p₀ s := by
    rw [sensorClearanceX_apply]; exact le_min (sub_nonneg.mpr hp₀_x.1) (sub_nonneg.mpr hp₀_x.2)
  have hcy : 0 ≤ sensorClearanceY a₂ b₂ p₀ s := by
    rw [sensorClearanceY_apply]; exact le_min (sub_nonneg.mpr hp₀_y.1) (sub_nonneg.mpr hp₀_y.2)
  refine sensorTrajectory_mem_box hN a₁ b₁ a₂ b₂ p₀ d_seq s hp₀_x hp₀_y (fun n ↦ ?_)
    (fun n ↦ ?_) k
  · dsimp only [d_seq, bound]; rw [rolloutDesign_apply, ← sensorStepBound_even N a₁ b₁ a₂ b₂ p₀ s]
    exact abs_evalActorNet_le chain n _
      (by rw [sensorStepBound_even]; exact div_nonneg hcx (Nat.cast_nonneg N))
  · dsimp only [d_seq, bound]; rw [rolloutDesign_apply, ← sensorStepBound_odd N a₁ b₁ a₂ b₂ p₀ s]
    exact abs_evalActorNet_le chain n _
      (by rw [sensorStepBound_odd]; exact div_nonneg hcy (Nat.cast_nonneg N))
end ActorAndBoxSafety

/-! ### 3. Unified ReLU Critic Q-Network, TD-MSE Loss, and Exponential LR Schedule -/

section CriticAndScheduler
variable {M N d_d d_y : ℕ}

/-- Unified ReLU critic Q-network $\mathcal{Q}_{\boldsymbol{\eta}}(n, \mathbf{x}_n, \mathbf{d}_n)$
with unconstrained scalar output (§3.2 line 367, §7.3 line 981). -/
def evalCriticNet (chain : NeuralNetwork.ANNChain (criticInputDim N d_d d_y) 1) (n : Fin N)
    (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) (d : Fin d_d → ℝ) : ℝ :=
  chain.realize NeuralNetwork.relu (criticInputVec n x d) 0
/-- Definitional unfolding of `evalCriticNet`. -/
theorem evalCriticNet_def (chain : NeuralNetwork.ANNChain (criticInputDim N d_d d_y) 1) (n : Fin N)
    (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) (d : Fin d_d → ℝ) :
    evalCriticNet chain n x d = chain.realize NeuralNetwork.relu (criticInputVec n x d) 0 := by rfl
/-- Joint continuity of `(x, d) ↦ evalCriticNet chain n x d`. -/
theorem continuous_evalCriticNet (chain : NeuralNetwork.ANNChain (criticInputDim N d_d d_y) 1)
    (n : Fin N) :
    Continuous (fun p : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val × (Fin d_d → ℝ) ↦
      evalCriticNet chain n p.1 p.2) :=
  (continuous_apply (0 : Fin 1)).comp
    ((chain.continuous_realize NeuralNetwork.continuous_relu).comp (continuous_criticInputVec n))
/-- Continuity of `d ↦ evalCriticNet chain n x d` in the design vector for fixed `(n, x)`. -/
theorem continuous_evalCriticNet_design
    (chain : NeuralNetwork.ANNChain (criticInputDim N d_d d_y) 1) (n : Fin N)
    (x : ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val) :
    Continuous (evalCriticNet chain n x) :=
  (continuous_evalCriticNet chain n).comp (continuous_const.prodMk continuous_id)

/-- Stage-$n$ Bellman temporal-difference target (`\eqref{eq: Q-network training loss function}`).
-/
def criticTdTarget (qTraj gStageTraj : Fin N → ℝ) (gTerm : ℝ) (n : Fin N) : ℝ :=
  gStageTraj n + if h : n.val + 1 < N then qTraj ⟨n.val + 1, h⟩ else gTerm
/-- Definitional unfolding of `criticTdTarget`. -/
theorem criticTdTarget_def (qTraj gStageTraj : Fin N → ℝ) (gTerm : ℝ) (n : Fin N) :
    criticTdTarget qTraj gStageTraj gTerm n =
      gStageTraj n + if h : n.val + 1 < N then qTraj ⟨n.val + 1, h⟩ else gTerm := by rfl

/-- Empirical Q-network temporal-difference MSE training loss $\mathcal{L}(\boldsymbol{\eta})$
(`\eqref{eq: Q-network training loss function}`, line 372). -/
def criticTdLoss (qVal gStage : Fin M → Fin N → ℝ) (gTerm : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M,
    ((∑ n : Fin N, if h : n.val + 1 < N then
        (qVal i n - (gStage i n + qVal i ⟨n.val + 1, h⟩)) ^ 2 else 0) +
      ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val + 1 = N),
        (qVal i n - (gStage i n + gTerm i)) ^ 2)
/-- Definitional unfolding of `criticTdLoss`. -/
theorem criticTdLoss_def (qVal gStage : Fin M → Fin N → ℝ) (gTerm : Fin M → ℝ) :
    criticTdLoss qVal gStage gTerm = (1 / (M : ℝ)) * ∑ i : Fin M,
      ((∑ n : Fin N, if h : n.val + 1 < N then
          (qVal i n - (gStage i n + qVal i ⟨n.val + 1, h⟩)) ^ 2 else 0) +
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val + 1 = N),
          (qVal i n - (gStage i n + gTerm i)) ^ 2) := by rfl
/-- Unified stage-sum identity rewriting `criticTdLoss` via `criticTdTarget`. -/
theorem criticTdLoss_eq_sum_tdTarget (qVal gStage : Fin M → Fin N → ℝ) (gTerm : Fin M → ℝ) :
    criticTdLoss qVal gStage gTerm = (1 / (M : ℝ)) * ∑ i : Fin M, ∑ n : Fin N,
      (qVal i n - criticTdTarget (qVal i) (gStage i) (gTerm i) n) ^ 2 := by
  rw [criticTdLoss_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [criticTdTarget_def]
  by_cases h : n.val + 1 < N
  · simp [h, Nat.ne_of_lt h]
  · have heq : n.val + 1 = N := by omega
    simp [heq]
/-- Two-sum split of `criticTdLoss` for horizon `N + 1`, matching `\eqref{eq: Q-network training
loss function}` verbatim. -/
theorem criticTdLoss_succ (qVal gStage : Fin M → Fin (N + 1) → ℝ) (gTerm : Fin M → ℝ) :
    criticTdLoss qVal gStage gTerm =
      (1 / (M : ℝ)) * (∑ i : Fin M, ∑ m : Fin N,
          (qVal i m.castSucc - (gStage i m.castSucc + qVal i m.succ)) ^ 2) +
        (1 / (M : ℝ)) * ∑ i : Fin M,
          (qVal i (Fin.last N) - (gStage i (Fin.last N) + gTerm i)) ^ 2 := by
  rw [criticTdLoss_eq_sum_tdTarget, ← mul_add, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : m.castSucc.val + 1 < N + 1 := Nat.succ_lt_succ m.isLt
    have hsucc : (⟨m.castSucc.val + 1, hm⟩ : Fin (N + 1)) = m.succ := Fin.ext rfl
    rw [criticTdTarget_def]; simp only [hm, ↓reduceDIte, hsucc]
  · simp [criticTdTarget_def]
/-- Nonnegativity of `criticTdLoss` for all Q-values and rewards. -/
theorem criticTdLoss_nonneg (qVal gStage : Fin M → Fin N → ℝ) (gTerm : Fin M → ℝ) :
    0 ≤ criticTdLoss qVal gStage gTerm := by
  rw [criticTdLoss_eq_sum_tdTarget]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma filter_le_eq_insert (n : Fin N) :
    Finset.univ.filter (fun ℓ : Fin N ↦ n.val ≤ ℓ.val) =
      insert n (Finset.univ.filter (fun ℓ : Fin N ↦ n.val + 1 ≤ ℓ.val)) := by
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega

private lemma filter_le_eq_singleton_of_last {n : Fin N} (hn : ¬ n.val + 1 < N) :
    Finset.univ.filter (fun ℓ : Fin N ↦ n.val ≤ ℓ.val) = {n} := by
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- **Exact Bellman trajectory zero-loss characterization**: for `0 < M`, `criticTdLoss = 0` iff
every stage prediction equals the cumulative suffix reward `(∑_{ℓ ≥ n} gStage i ℓ) + gTerm i`. -/
theorem criticTdLoss_eq_zero_iff (hM : 0 < M) (qVal gStage : Fin M → Fin N → ℝ)
    (gTerm : Fin M → ℝ) : criticTdLoss qVal gStage gTerm = 0 ↔
      ∀ (i : Fin M) (n : Fin N), qVal i n =
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ n.val ≤ ℓ.val), gStage i ℓ) + gTerm i := by
  have hM0 : (1 / (M : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  rw [criticTdLoss_eq_sum_tdTarget, mul_eq_zero, or_iff_right hM0,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hpt (i : Fin M) :
      (∑ n : Fin N, (qVal i n - criticTdTarget (qVal i) (gStage i) (gTerm i) n) ^ 2 = 0) ↔
        ∀ n : Fin N, qVal i n =
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ n.val ≤ ℓ.val), gStage i ℓ) + gTerm i := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]; constructor
    · intro hrec n
      have haux : ∀ (rem : ℕ) (m : Fin N), N - m.val = rem → qVal i m =
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ m.val ≤ ℓ.val), gStage i ℓ) + gTerm i := by
        intro rem; induction rem with
        | zero => intro m hm; omega
        | succ r ih =>
          intro m hm; have hstep := hrec m; rw [criticTdTarget_def] at hstep
          by_cases hlt : m.val + 1 < N
          · simp only [hlt, ↓reduceDIte] at hstep
            have hnext := ih ⟨m.val + 1, hlt⟩ (by dsimp; omega)
            have hnotmem : m ∉ Finset.univ.filter (fun ℓ : Fin N ↦ m.val + 1 ≤ ℓ.val) := by simp
            rw [hstep, hnext, filter_le_eq_insert m, Finset.sum_insert hnotmem]; ring
          · simp only [hlt, ↓reduceDIte] at hstep
            rw [hstep, filter_le_eq_singleton_of_last hlt, Finset.sum_singleton]
      exact haux (N - n.val) n rfl
    · intro hsum n; rw [hsum n, criticTdTarget_def]
      by_cases hlt : n.val + 1 < N
      · simp only [hlt, ↓reduceDIte, hsum ⟨n.val + 1, hlt⟩]
        have hnotmem : n ∉ Finset.univ.filter (fun ℓ : Fin N ↦ n.val + 1 ≤ ℓ.val) := by simp
        rw [filter_le_eq_insert n, Finset.sum_insert hnotmem]; ring
      · simp only [hlt, ↓reduceDIte, filter_le_eq_singleton_of_last hlt, Finset.sum_singleton]
  exact ⟨fun h i ↦ (hpt i).mp (h i (Finset.mem_univ i)), fun h i _ ↦ (hpt i).mpr (h i)⟩

/-- **Terminal-reward zero-loss corollary**: for `0 < M`, `criticTdLoss qVal 0 gTerm = 0` iff
`qVal i n = gTerm i` at every stage `n`. -/
theorem criticTdLoss_zero_stage_eq_zero_iff (hM : 0 < M) (qVal : Fin M → Fin N → ℝ)
    (gTerm : Fin M → ℝ) :
    criticTdLoss qVal 0 gTerm = 0 ↔ ∀ (i : Fin M) (n : Fin N), qVal i n = gTerm i := by
  rw [criticTdLoss_eq_zero_iff hM]; simp

/-- Empirical TD-MSE loss evaluated directly on a ReLU critic network `evalCriticNet chain`. -/
def networkCriticTdLoss (chain : NeuralNetwork.ANNChain (criticInputDim N d_d d_y) 1)
    (xBatch : Fin M → ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val)
    (dBatch : Fin M → Fin N → Fin d_d → ℝ) (gStage : Fin M → Fin N → ℝ) (gTerm : Fin M → ℝ) : ℝ :=
  criticTdLoss (fun i n ↦ evalCriticNet chain n (xBatch i n) (dBatch i n)) gStage gTerm
/-- Definitional unfolding of `networkCriticTdLoss`. -/
theorem networkCriticTdLoss_def (chain : NeuralNetwork.ANNChain (criticInputDim N d_d d_y) 1)
    (xBatch : Fin M → ∀ n : Fin N, ExperimentHistory (Fin d_d → ℝ) (Fin d_y → ℝ) n.val)
    (dBatch : Fin M → Fin N → Fin d_d → ℝ) (gStage : Fin M → Fin N → ℝ) (gTerm : Fin M → ℝ) :
    networkCriticTdLoss chain xBatch dBatch gStage gTerm =
      criticTdLoss (fun i n ↦ evalCriticNet chain n (xBatch i n) (dBatch i n)) gStage gTerm := by
  rfl

/-- Exponential learning-rate schedule $\mathrm{lr}_k = \mathrm{lr}_0 \cdot \gamma^k$ (§7.3). -/
def expLrSchedule (lr₀ decay : ℝ) (step : ℕ) : ℝ := lr₀ * decay ^ step
/-- Definitional unfolding of `expLrSchedule`. -/
theorem expLrSchedule_def (lr₀ decay : ℝ) (step : ℕ) :
    expLrSchedule lr₀ decay step = lr₀ * decay ^ step := by rfl
@[simp, grind =] theorem expLrSchedule_zero (lr₀ decay : ℝ) : expLrSchedule lr₀ decay 0 = lr₀ := by
  simp [expLrSchedule_def]
/-- Multiplicative one-step decay recurrence of `expLrSchedule`. -/
theorem expLrSchedule_succ (lr₀ decay : ℝ) (step : ℕ) :
    expLrSchedule lr₀ decay (step + 1) = decay * expLrSchedule lr₀ decay step := by
  rw [expLrSchedule_def, expLrSchedule_def, pow_succ]; ring
/-- Case-study actor initial learning rate $1 \times 10^{-4}$ (§7.3, line 986). -/
def actorInitLr : ℝ := 1e-4
/-- Definitional unfolding of `actorInitLr`. -/
theorem actorInitLr_def : actorInitLr = 1e-4 := by rfl
/-- Case-study critic initial learning rate $3 \times 10^{-4}$ (§7.3, line 986). -/
def criticInitLr : ℝ := 3e-4
/-- Definitional unfolding of `criticInitLr`. -/
theorem criticInitLr_def : criticInitLr = 3e-4 := by rfl
/-- Case-study per-step exponential learning-rate decay factor $0.98$ (§7.3, line 986). -/
def lrDecayFactor : ℝ := 0.98
/-- Definitional unfolding of `lrDecayFactor`. -/
theorem lrDecayFactor_def : lrDecayFactor = 0.98 := by rfl
/-- Strict positivity of `expLrSchedule` for `0 < lr₀` and `0 < decay`. -/
theorem expLrSchedule_pos {lr₀ decay : ℝ} (hlr : 0 < lr₀) (hdec : 0 < decay) (step : ℕ) :
    0 < expLrSchedule lr₀ decay step := mul_pos hlr (pow_pos hdec step)
/-- Strict monotonic decay of `expLrSchedule` for `0 < lr₀` and `0 < decay < 1`. -/
theorem strictAnti_expLrSchedule {lr₀ decay : ℝ} (hlr : 0 < lr₀) (hdec₀ : 0 < decay)
    (hdec₁ : decay < 1) : StrictAnti (expLrSchedule lr₀ decay) := fun _ _ hab ↦
  mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hdec₀ hdec₁ hab) hlr
/-- Asymptotic convergence `expLrSchedule lr₀ decay → 0` as `step → ∞` for `0 ≤ decay < 1`. -/
theorem tendsto_expLrSchedule_atTop_zero (lr₀ : ℝ) {decay : ℝ} (hdec₀ : 0 ≤ decay)
    (hdec₁ : decay < 1) : Tendsto (expLrSchedule lr₀ decay) atTop (𝓝 0) := by
  have hfn : expLrSchedule lr₀ decay = fun step ↦ lr₀ * decay ^ step :=
    funext (expLrSchedule_def lr₀ decay)
  rw [hfn]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hdec₀ hdec₁).const_mul lr₀
end CriticAndScheduler

/-! ### 4. Algorithm 1: LANO-Accelerated PGRL Rollout, Terminal Proxy Reward, and Benchmark -/

section LanoPgrlAlgorithm
variable {N K d_d d_m d_u d_y r_m r_u d_enc_m d_enc_u d_z d_a d_ff : ℕ}

/-- Flattened stage-$n$ synthetic observation vector in $\mathbb{R}^{K d_y}$ on $\mathcal{K}_n$
(Algorithm 1, Step 11). -/
def surrogateStageObs (B_n : Matrix (Fin d_y) (Fin d_u) ℝ) (K_n : Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) (q : Fin (K * d_y)) : ℝ :=
  let p := finProdFinEquiv.symm q
  if p.1 ∈ K_n then (B_n *ᵥ u_hat p.1 + noise p.1) p.2 else 0
/-- Definitional unfolding of `surrogateStageObs`. -/
theorem surrogateStageObs_def (B_n : Matrix (Fin d_y) (Fin d_u) ℝ) (K_n : Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) (q : Fin (K * d_y)) :
    surrogateStageObs B_n K_n u_hat noise q = (let p := finProdFinEquiv.symm q
      if p.1 ∈ K_n then (B_n *ᵥ u_hat p.1 + noise p.1) p.2 else 0) := by rfl
@[simp, grind =] theorem surrogateStageObs_finProdFinEquiv_of_mem
    (B_n : Matrix (Fin d_y) (Fin d_u) ℝ) {K_n : Finset (Fin K)} (u_hat : Fin K → Fin d_u → ℝ)
    (noise : Fin K → Fin d_y → ℝ) {k : Fin K} (hk : k ∈ K_n) (j : Fin d_y) :
    surrogateStageObs B_n K_n u_hat noise (finProdFinEquiv (k, j)) =
      (B_n *ᵥ u_hat k + noise k) j := by simp [surrogateStageObs_def, hk]

/-- Sequential closed-loop surrogate history recursion for Algorithm 1 (Steps 8–13). -/
def surrogateClosedLoopHistory (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) :
    (k : ℕ) → k ≤ N → ExperimentHistory (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) k
  | 0, _ => emptyHistory _ _
  | k + 1, hk =>
      let prev := surrogateClosedLoopHistory π B_map K_stage u_hat noise k (Nat.le_of_succ_le hk)
      let d_k := π ⟨k, hk⟩ prev
      mdpTransition prev d_k (surrogateStageObs (B_map d_k) (K_stage ⟨k, hk⟩) u_hat noise)
@[simp, grind =] theorem surrogateClosedLoopHistory_zero
    (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) :
    surrogateClosedLoopHistory π B_map K_stage u_hat noise 0 (Nat.zero_le N) =
      emptyHistory _ _ := by rfl
/-- Step-`(k + 1)` transition equation of `surrogateClosedLoopHistory`. -/
theorem surrogateClosedLoopHistory_succ (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) {k : ℕ} (hk : k + 1 ≤ N) :
    surrogateClosedLoopHistory π B_map K_stage u_hat noise (k + 1) hk =
      let prev := surrogateClosedLoopHistory π B_map K_stage u_hat noise k (Nat.le_of_succ_le hk)
      let d_k := π ⟨k, hk⟩ prev
      mdpTransition prev d_k (surrogateStageObs (B_map d_k) (K_stage ⟨k, hk⟩) u_hat noise) := by rfl

/-- Stage-$n$ design chosen during Algorithm 1's closed-loop surrogate simulation. -/
def surrogateClosedLoopDesign (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) (n : Fin N) : Fin d_d → ℝ :=
  π n (surrogateClosedLoopHistory π B_map K_stage u_hat noise n.val (Nat.le_of_lt n.isLt))
/-- Definitional unfolding of `surrogateClosedLoopDesign`. -/
theorem surrogateClosedLoopDesign_def (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) (n : Fin N) :
    surrogateClosedLoopDesign π B_map K_stage u_hat noise n =
      π n (surrogateClosedLoopHistory π B_map K_stage u_hat noise n.val (Nat.le_of_lt n.isLt)) := by
  rfl

/-- Stage-$n$ synthetic observation realized during Algorithm 1's closed-loop rollout. -/
def surrogateClosedLoopObs (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) (n : Fin N) : Fin (K * d_y) → ℝ :=
  surrogateStageObs (B_map (surrogateClosedLoopDesign π B_map K_stage u_hat noise n))
    (K_stage n) u_hat noise
/-- Definitional unfolding of `surrogateClosedLoopObs`. -/
theorem surrogateClosedLoopObs_def (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) (n : Fin N) :
    surrogateClosedLoopObs π B_map K_stage u_hat noise n =
      surrogateStageObs (B_map (surrogateClosedLoopDesign π B_map K_stage u_hat noise n))
        (K_stage n) u_hat noise := by rfl

/-- Exact consistency identifying `surrogateClosedLoopHistory` with `rolloutHistory`. -/
theorem surrogateClosedLoopHistory_eq_rolloutHistory
    (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ N), surrogateClosedLoopHistory π B_map K_stage u_hat noise k hk =
      rolloutHistory π (surrogateClosedLoopObs π B_map K_stage u_hat noise) k hk
  | 0, _ => by simp
  | k + 1, hk => by
    rw [surrogateClosedLoopHistory_succ, rolloutHistory_succ]
    have ih := surrogateClosedLoopHistory_eq_rolloutHistory π B_map K_stage u_hat noise k
      (Nat.le_of_succ_le hk)
    dsimp only; rw [surrogateClosedLoopObs_def, surrogateClosedLoopDesign_def, ih]

/-- Exact consistency `surrogateClosedLoopDesign = rolloutDesign` along `surrogateClosedLoopObs`. -/
theorem surrogateClosedLoopDesign_eq_rolloutDesign
    (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (u_hat : Fin K → Fin d_u → ℝ) (noise : Fin K → Fin d_y → ℝ) :
    surrogateClosedLoopDesign π B_map K_stage u_hat noise =
      rolloutDesign π (surrogateClosedLoopObs π B_map K_stage u_hat noise) := by
  ext n _; rw [surrogateClosedLoopDesign_def, rolloutDesign_apply,
    surrogateClosedLoopHistory_eq_rolloutHistory]

/-- Algorithm 1 terminal reduced-Hessian D-optimality reward (Step 14 and §5.4 line 583). -/
def lanoPgrlTerminalReward (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (B_seq : Fin N → Matrix (Fin d_y) (Fin d_u) ℝ)
    (K_stage : Fin N → Finset (Fin K)) (eps : ℝ) (β_u0 : Fin r_u → ℝ) (m_samp : Fin d_m → ℝ) : ℝ :=
  let J_red := net.predictReducedJacobian Real.tanh (Real.elu 1) eps
    (asProject C_prior m_prior Ψ_m m_samp) β_u0
  (1 / 2 : ℝ) * Real.log (1 + reducedGaussNewtonHessian Γ_noise B_seq K_stage Ψ_u J_red).det
/-- Definitional unfolding of `lanoPgrlTerminalReward`. -/
theorem lanoPgrlTerminalReward_def (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (B_seq : Fin N → Matrix (Fin d_y) (Fin d_u) ℝ)
    (K_stage : Fin N → Finset (Fin K)) (eps : ℝ) (β_u0 : Fin r_u → ℝ) (m_samp : Fin d_m → ℝ) :
    lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq K_stage eps β_u0 m_samp =
      (1 / 2 : ℝ) * Real.log (1 + reducedGaussNewtonHessian Γ_noise B_seq K_stage Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0)).det := by rfl

/-- Complete Algorithm 1 episode simulation (`\label{alg: pgrl}`, Steps 6–14). -/
def lanoPgrlRollout (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (u_bar : Fin d_u → ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (eps : ℝ) (β_u0 : Fin r_u → ℝ) (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (m_samp : Fin d_m → ℝ) (noise : Fin K → Fin d_y → ℝ) :
    ExperimentHistory (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N × ℝ :=
  let u_hat := net.predictState u_bar Ψ_u Real.tanh (Real.elu 1) eps
    (asProject C_prior m_prior Ψ_m m_samp) β_u0
  let x_term := surrogateClosedLoopHistory π B_map K_stage u_hat noise N le_rfl
  (x_term, lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise
    (fun n ↦ B_map (x_term n).1) K_stage eps β_u0 m_samp)
/-- Definitional unfolding of `lanoPgrlRollout`. -/
theorem lanoPgrlRollout_def (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (u_bar : Fin d_u → ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (eps : ℝ) (β_u0 : Fin r_u → ℝ) (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (m_samp : Fin d_m → ℝ) (noise : Fin K → Fin d_y → ℝ) :
    lanoPgrlRollout net C_prior m_prior Ψ_m u_bar Ψ_u Γ_noise B_map K_stage eps β_u0 π m_samp
        noise =
      (let u_hat := net.predictState u_bar Ψ_u Real.tanh (Real.elu 1) eps
         (asProject C_prior m_prior Ψ_m m_samp) β_u0
       let x_term := surrogateClosedLoopHistory π B_map K_stage u_hat noise N le_rfl
       (x_term, lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise
         (fun n ↦ B_map (x_term n).1) K_stage eps β_u0 m_samp)) := by rfl

/-- Every stage design stored in `(lanoPgrlRollout ...).1` equals `surrogateClosedLoopDesign`. -/
theorem fst_lanoPgrlRollout_design (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (u_bar : Fin d_u → ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (B_map : (Fin d_d → ℝ) → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (eps : ℝ) (β_u0 : Fin r_u → ℝ) (π : PolicySeq (Fin d_d → ℝ) (Fin (K * d_y) → ℝ) N)
    (m_samp : Fin d_m → ℝ) (noise : Fin K → Fin d_y → ℝ) (n : Fin N) :
    ((lanoPgrlRollout net C_prior m_prior Ψ_m u_bar Ψ_u Γ_noise B_map K_stage eps β_u0 π m_samp
        noise).1 n).1 =
      surrogateClosedLoopDesign π B_map K_stage
        (net.predictState u_bar Ψ_u Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0)
        noise n := by
  rw [lanoPgrlRollout_def]; dsimp only
  rw [surrogateClosedLoopHistory_eq_rolloutHistory, rolloutHistory_apply_eq _ _ le_rfl n,
    surrogateClosedLoopDesign_eq_rolloutDesign]

/-- **Exact full-space Laplace and spectral D-optimality equivalence for Algorithm 1**:
`lanoPgrlTerminalReward` equals both full-space surrogate Laplace `covDOptimality` and
`spectralDOptimality lam` of `\eqref{eq: reduced geneig}`. -/
theorem lanoPgrlTerminalReward_eq_covDOptimality
    (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ} (hC : C_prior.PosDef) (m_prior : Fin d_m → ℝ)
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ}
    (hΓ : Γ_noise.PosDef) (B_seq : Fin N → Matrix (Fin d_y) (Fin d_u) ℝ)
    (K_stage : Fin N → Finset (Fin K)) (eps : ℝ) (β_u0 : Fin r_u → ℝ) (m_samp : Fin d_m → ℝ)
    {V : Matrix (Fin r_m) (Fin r_m) ℝ} {lam : Fin r_m → ℝ}
    (hV : Matrix.IsPencilEigenbasis (reducedGaussNewtonHessian Γ_noise B_seq K_stage Ψ_u
      (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
        (asProject C_prior m_prior Ψ_m m_samp) β_u0))
      1 V lam) :
    let J_red := net.predictReducedJacobian Real.tanh (Real.elu 1) eps
      (asProject C_prior m_prior Ψ_m m_samp) β_u0
    lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq K_stage eps β_u0 m_samp =
        covDOptimality C_prior (laplacePostCov C_prior
          (surrogateFullGaussNewtonHessian Γ_noise C_prior B_seq K_stage Ψ_u Ψ_m J_red)) ∧
      lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq K_stage eps β_u0 m_samp =
        spectralDOptimality lam := by
  intro J_red
  have hcov : covDOptimality C_prior (laplacePostCov C_prior
      (surrogateFullGaussNewtonHessian Γ_noise C_prior B_seq K_stage Ψ_u Ψ_m J_red)) =
      lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq K_stage eps β_u0 m_samp :=
    covDOptimality_surrogateFull_eq_log_det_reduced hC hΨ_m
  exact ⟨hcov.symm,
    hcov.symm.trans (covDOptimality_surrogateFull_eq_spectralDOptimality hC hΓ hΨ_m hV)⟩

/-- Nonnegativity of `lanoPgrlTerminalReward` whenever `Γ_noise.PosDef`. -/
theorem lanoPgrlTerminalReward_nonneg (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    (B_seq : Fin N → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (eps : ℝ) (β_u0 : Fin r_u → ℝ) (m_samp : Fin d_m → ℝ) :
    0 ≤ lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq K_stage eps β_u0 m_samp :=
  by
  let J_red := net.predictReducedJacobian Real.tanh (Real.elu 1) eps
    (asProject C_prior m_prior Ψ_m m_samp) β_u0
  have h1 : (1 : Matrix (Fin r_m) (Fin r_m) ℝ)ᵀ *
      (1 : Matrix (Fin r_m) (Fin r_m) ℝ)⁻¹ * (1 : Matrix (Fin r_m) (Fin r_m) ℝ) = 1 := by simp
  have heq := covDOptimality_surrogateFull_eq_log_det_reduced (Γ_noise := Γ_noise) (B := B_seq)
    (K_stage := K_stage) (Ψ_u := Ψ_u) (J_red := J_red) Matrix.PosDef.one h1
  have hnn := (covDOptimality_surrogateFull_nonneg (Γ_noise := Γ_noise) (B := B_seq)
    (K_stage := K_stage) (Ψ_u := Ψ_u) (J_red := J_red) Matrix.PosDef.one hΓ h1).2
  rw [lanoPgrlTerminalReward_def]; exact heq ▸ hnn

/-- **MAP-vs.-prior sample proxy reward error bound** `(r_m / 2) * log (1 + ε)` (§5.4 line 583). -/
theorem abs_lanoPgrlTerminalReward_sub_map_le
    (net : LanoNetwork r_m r_u d_enc_m d_enc_u d_z d_a d_ff K)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (m_prior : Fin d_m → ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    (B_seq : Fin N → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin N → Finset (Fin K))
    (eps : ℝ) (β_u0 : Fin r_u → ℝ) (m_samp : Fin d_m → ℝ) (β_MAP : Fin r_m → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h₁₂ : reducedGaussNewtonHessian Γ_noise B_seq K_stage Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps β_MAP β_u0) ≤
      reducedGaussNewtonHessian Γ_noise B_seq K_stage Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0) + ε • 1)
    (h₂₁ : reducedGaussNewtonHessian Γ_noise B_seq K_stage Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps
          (asProject C_prior m_prior Ψ_m m_samp) β_u0) ≤
      reducedGaussNewtonHessian Γ_noise B_seq K_stage Ψ_u
        (net.predictReducedJacobian Real.tanh (Real.elu 1) eps β_MAP β_u0) + ε • 1) :
    |(1 / 2 : ℝ) * Real.log (1 + reducedGaussNewtonHessian Γ_noise B_seq K_stage Ψ_u
          (net.predictReducedJacobian Real.tanh (Real.elu 1) eps β_MAP β_u0)).det -
        lanoPgrlTerminalReward net C_prior m_prior Ψ_m Ψ_u Γ_noise B_seq K_stage eps β_u0 m_samp| ≤
      ((r_m : ℝ) / 2) * Real.log (1 + ε) := by
  rw [lanoPgrlTerminalReward_def]
  exact (abs_half_log_det_one_add_sub_le
    (posSemidef_reducedGaussNewtonHessian hΓ B_seq K_stage Ψ_u _)
    (posSemidef_reducedGaussNewtonHessian hΓ B_seq K_stage Ψ_u _) hε h₁₂ h₂₁).1

/-- **Concrete non-degenerate `N = 2` Algorithm 1 actor-critic + LANO + 3-sensor box-safety
benchmark** verifying architecture widths, nontrivial sensor displacement, all-stage 3-sensor box
invariance along the closed-loop LANO rollout, full-space Laplace D-optimality reward equivalence
and nonnegativity, zero critic TD-MSE loss, and strict exponential LR decay. -/
theorem benchmark_actor_critic_lano_rollout :
    let d_in := actorInputDim 2 6 2
    let d_crit := criticInputDim 2 6 2
    let actorChain : NeuralNetwork.ANNChain d_in 6 :=
      twoHiddenLayerMlp ⟨0, fun _ ↦ 1⟩ ⟨0, 0⟩ ⟨0, fun _ ↦ 1⟩
    let criticChain : NeuralNetwork.ANNChain d_crit 1 := twoHiddenLayerMlp ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    let a₁ : Fin 3 → ℝ := ![0.600, 0.100, 0.350]
    let b₁ : Fin 3 → ℝ := ![1.000, 0.500, 0.650]
    let a₂ : Fin 3 → ℝ := ![0.150, 0.300, 0.650]
    let b₂ : Fin 3 → ℝ := ![0.600, 0.700, 0.950]
    let p₀ : Fin 3 → Fin 2 → ℝ := ![![0.800, 0.375], ![0.300, 0.500], ![0.500, 0.800]]
    let bound : Fin 6 → ℝ := sensorStepBound 2 a₁ b₁ a₂ b₂ p₀
    let π := evalActorNet actorChain bound
    let C_prior : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 1, 1, 0; 0, 0, 1]
    let Ψ_m : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 0, 1; 0, 0]
    let Ψ_u : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let B_map : (Fin 6 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun d ↦ !![2 + d 0, 1]
    let K_stage : Fin 2 → Finset (Fin 2) := fun n ↦ {n}
    let mlp2 : NeuralNetwork.ANNChain 2 1 :=
      NeuralNetwork.ANNChain.cons ⟨1, 0⟩ (NeuralNetwork.ANNChain.single ⟨!![1, 1], 0⟩)
    let net : LanoNetwork 2 1 1 1 2 1 2 2 :=
      { paramProj := ⟨!![1, 0], 0⟩, initProj := fun _ ↦ ⟨!![1], 0⟩
        latentProj := fun _ ↦ ⟨1, 0⟩, posEmbed := sinusoidalPosEmbed
        attnHead := ⟨⟨!![1, 0], 0⟩, ⟨!![1, 0], 0⟩, ⟨!![0, 1], 0⟩⟩, attnProj := !![1, 0]
        norm1 := ⟨1, 0⟩, ffn := ⟨⟨1, 0⟩, ⟨1, 0⟩⟩, norm2 := ⟨1, 0⟩
        mlpState := fun _ ↦ mlp2, mlpJacobian := fun _ ↦ mlp2 }
    let ep := lanoPgrlRollout net C_prior ![1, -1, 2] Ψ_m ![0, 0] Ψ_u 1 B_map K_stage 1 0 π
      ![2, 0, 2] 0
    let d_ep : Fin 2 → Fin 6 → ℝ := fun n ↦ (ep.1 n).1
    (actorChain.hiddenLength = 2 ∧ actorChain.hiddenDim = [100, 100] ∧
      criticChain.hiddenDim = [160, 160]) ∧
    0 < d_ep 0 0 ∧
    (∀ (k : Fin 3) (s : Fin 3),
      sensorTrajectory p₀ d_ep k s 0 ∈ Set.Icc (a₁ s) (b₁ s) ∧
        sensorTrajectory p₀ d_ep k s 1 ∈ Set.Icc (a₂ s) (b₂ s)) ∧
    (0 ≤ ep.2 ∧ ep.2 = covDOptimality C_prior (laplacePostCov C_prior
      (surrogateFullGaussNewtonHessian 1 C_prior (fun n ↦ B_map (d_ep n)) K_stage Ψ_u Ψ_m
        (net.predictReducedJacobian Real.tanh (Real.elu 1) 1
          (asProject C_prior ![1, -1, 2] Ψ_m ![2, 0, 2]) 0)))) ∧
    criticTdLoss (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ ep.2) 0 (fun _ ↦ ep.2) = 0 ∧
    (0 < expLrSchedule actorInitLr lrDecayFactor 1 ∧
      expLrSchedule actorInitLr lrDecayFactor 1 < expLrSchedule actorInitLr lrDecayFactor 0) := by
  intro d_in d_crit actorChain criticChain a₁ b₁ a₂ b₂ p₀ bound π C_prior Ψ_m Ψ_u B_map K_stage
    mlp2 net ep d_ep
  have harch : actorChain.hiddenLength = 2 ∧ actorChain.hiddenDim = [100, 100] ∧
      criticChain.hiddenDim = [160, 160] :=
    ⟨by simp [actorChain], by simp [actorChain, d_in, actorInputDim_def],
      by simp [criticChain, d_crit, criticInputDim_def, actorInputDim_def]⟩
  have hd_eq : d_ep = rolloutDesign π (surrogateClosedLoopObs π B_map K_stage
      (net.predictState ![0, 0] Ψ_u Real.tanh (Real.elu 1) 1
        (asProject C_prior ![1, -1, 2] Ψ_m ![2, 0, 2]) 0) 0) := by
    ext n q; dsimp only [d_ep, ep]
    rw [fst_lanoPgrlRollout_design, surrogateClosedLoopDesign_eq_rolloutDesign]
  have hd0_pos : 0 < d_ep 0 0 := by
    have hb0 : bound 0 = 0.100 := by
      have h0 : (0 : Fin 6) = ⟨2 * (0 : Fin 3).val, by omega⟩ := rfl
      rw [h0]; dsimp only [bound]; rw [sensorStepBound_even]
      simp only [sensorClearanceX_apply, a₁, b₁, p₀]; norm_num
    have hlogit : actorChain.realize NeuralNetwork.relu (actorInputVec 0 (emptyHistory _ _)) 0 =
        1 := by simp [actorChain, realize_twoHiddenLayerMlp, NeuralNetwork.AffineLayer.eval_def]
    have hsig_gt : (2⁻¹ : ℝ) < Real.sigmoid 1 := by
      rw [← Real.sigmoid_zero]; exact Real.sigmoid_lt zero_lt_one
    have hd0_val : d_ep 0 0 = bound 0 * (2 * Real.sigmoid 1 - 1) := by
      rw [hd_eq, rolloutDesign_apply]
      simp only [Fin.val_zero, rolloutHistory_zero, π, evalActorNet_def, boxSigmoid_apply, hlogit]
    rw [hd0_val, hb0]; linarith
  have hbox : ∀ (k : Fin 3) (s : Fin 3),
      sensorTrajectory p₀ d_ep k s 0 ∈ Set.Icc (a₁ s) (b₁ s) ∧
        sensorTrajectory p₀ d_ep k s 1 ∈ Set.Icc (a₂ s) (b₂ s) := fun k s ↦ by
    rw [hd_eq]
    have hp₀ : p₀ s 0 ∈ Set.Icc (a₁ s) (b₁ s) ∧ p₀ s 1 ∈ Set.Icc (a₂ s) (b₂ s) := by
      fin_cases s <;> simp [p₀, a₁, b₁, a₂, b₂] <;> norm_num
    exact actorPolicy_sensorTrajectory_mem_box (by omega) a₁ b₁ a₂ b₂ p₀ actorChain _ hp₀.1 hp₀.2 k
  let C_inv : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; -1, 2, 0; 0, 0, 1]
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
  have hC_inv : C_prior⁻¹ = C_inv := by
    refine Matrix.inv_eq_left_inv ?_; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, C_prior, C_inv]
  have hC_pd : C_prior.PosDef := by
    have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr
      (by rw [Matrix.det_fin_three]; norm_num [P])
    have hdiag : Pᵀ * C_prior * P = Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) := by
      rw [Matrix.diagonal_one]; ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_three, P, C_prior]
    exact (Matrix.posDef_iff_forall_pos_of_congruence_diag hP hdiag).mpr fun _ ↦ zero_lt_one
  have hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1 := by
    rw [hC_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Ψ_m, C_inv]
  have hep_nn : 0 ≤ ep.2 :=
    lanoPgrlTerminalReward_nonneg net C_prior ![1, -1, 2] Ψ_m Ψ_u Matrix.PosDef.one _ K_stage 1 0
      ![2, 0, 2]
  have hep_eq : ep.2 = covDOptimality C_prior (laplacePostCov C_prior
      (surrogateFullGaussNewtonHessian 1 C_prior (fun n ↦ B_map (d_ep n)) K_stage Ψ_u Ψ_m
        (net.predictReducedJacobian Real.tanh (Real.elu 1) 1
          (asProject C_prior ![1, -1, 2] Ψ_m ![2, 0, 2]) 0))) := by
    have h2 : ep.2 = lanoPgrlTerminalReward net C_prior ![1, -1, 2] Ψ_m Ψ_u 1
        (fun n ↦ B_map (d_ep n)) K_stage 1 0 ![2, 0, 2] := by
      dsimp only [ep, d_ep]; rw [lanoPgrlRollout_def]
    rw [h2, lanoPgrlTerminalReward_def, covDOptimality_surrogateFull_eq_log_det_reduced hC_pd hΨ_m]
  have htd : criticTdLoss (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ ep.2) 0 (fun _ ↦ ep.2) = 0 :=
    (criticTdLoss_zero_stage_eq_zero_iff Nat.zero_lt_one _ _).mpr fun _ _ ↦ rfl
  have hlr : 0 < expLrSchedule actorInitLr lrDecayFactor 1 ∧
      expLrSchedule actorInitLr lrDecayFactor 1 < expLrSchedule actorInitLr lrDecayFactor 0 :=
    ⟨expLrSchedule_pos (by rw [actorInitLr_def]; norm_num) (by rw [lrDecayFactor_def]; norm_num) 1,
      strictAnti_expLrSchedule (by rw [actorInitLr_def]; norm_num)
        (by rw [lrDecayFactor_def]; norm_num) (by rw [lrDecayFactor_def]; norm_num) Nat.zero_lt_one⟩
  exact ⟨harch, hd0_pos, hbox, ⟨hep_nn, hep_eq⟩, htd, hlr⟩
end LanoPgrlAlgorithm

end Papers.arxiv_2601_05868
