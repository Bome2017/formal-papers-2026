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

public import Papers.arxiv_2601_05868.BayesianInverse
public import Papers.arxiv_2601_05868.LaplaceReward

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Parameterized Policies, Bellman Q-Function, and SBOED Reward Equivalence

This module formalizes Sections 1–3 of Section 3.1 (`\label{subsection: Derivation of the policy
gradient}`, lines 318–349) of Kaichen Shen and Peng Chen, *Sequential Bayesian Optimal Experimental
Design in Infinite Dimensions via Policy Gradient Reinforcement Learning* (`arXiv:2601.05868v1`),
under standard Lean axioms:

1. **Parameterized policies & coordinate calculus** (`\eqref{eq: parameterized SBOED MDP
   formulation}`): `unifiedParamPolicySeq`, `stageParamPolicySeq`, `zipHistory`, `coordGrad`, and
   the transposed-Jacobian chain rule `coordGrad_comp`.
2. **Markov trajectory density, Q-function, Bellman recursion & SBOED evidence telescoping**
   (`\eqref{eq: Q-function}`, `\eqref{eq: Q-function recursion}`): `mdpValueAux`, `mdpQFunction`,
   `trajDensity`, `mdpDensityObjective`, `suffixExpectedReturn`, `mdpQFunction_bellman`,
   `mdpQFunction_last`, `mdpQFunction_eq_suffixExpectedReturn`,
   `mdpDensityObjective_eq_mdpValueZero`, `prefixStageTimes`, `sboedPredictiveDensity`, and
   `sboedPredictiveDensity_prod_eq_evidence`.
3. **Incremental vs. terminal D-optimality Q-function equivalence**:
   `mdpQFunction_incremental_eq_terminal_sub`, `fderiv_mdpQFunction_incremental_eq_terminal`, and
   `coordGrad_mdpQFunction_incremental_eq_terminal`.

The Finite-Horizon Deterministic Policy Gradient theorem (`\eqref{eq: policy gradient}`) and Monte
Carlo policy gradient estimator (`\eqref{eq: MC policy gradient}`) are proved in
`Papers.arxiv_2601_05868.PolicyGradientTheorem`.

## Main declarations

- **Parameterized policies & gradients**: `unifiedParamPolicySeq`, `stageParamPolicySeq`,
  `stageParamPolicySeq_eq_unifiedParamPolicySeq`, `zipHistory`, `coordGrad`, `coordGrad_add`,
  `coordGrad_sub`, `coordGrad_const_mul`, `coordGrad_comp`.
- **Bellman & trajectory expectations**: `mdpValueAux`, `mdpQFunction`, `trajDensity`,
  `mdpDensityObjective`, `suffixReturnAux`, `suffixDensityAux`, `suffixExpectedReturn`,
  `mdpQFunction_bellman`, `mdpQFunction_last`, `mdpQFunction_eq_suffixExpectedReturn`,
  `mdpDensityObjective_eq_mdpValueZero`, `prefixStageTimes`, `sboedPredictiveDensity`,
  `sboedPredictiveDensity_prod_eq_evidence`.
- **Incremental vs. terminal Q-function equivalence**: `mdpQFunction_incremental_eq_terminal_sub`,
  `fderiv_mdpQFunction_incremental_eq_terminal`, `coordGrad_mdpQFunction_incremental_eq_terminal`.

## Source correspondence

From `main-r1.tex`, Section 3.1 (lines 318–343):
- `\eqref{eq: parameterized SBOED MDP formulation}` (lines 321–326): `unifiedParamPolicySeq`,
  `stageParamPolicySeq`, `mdpDensityObjective`.
- `\eqref{eq: policy gradient}` chain-rule foundation (lines 327–332): `coordGrad`,
  `coordGrad_comp` (full DPG & MC theorems in `Papers.arxiv_2601_05868.PolicyGradientTheorem`).
- `\eqref{eq: Q-function}` & `\eqref{eq: Q-function recursion}` (lines 332–342): `mdpValueAux`,
  `mdpQFunction`, `suffixExpectedReturn`, `mdpQFunction_bellman`, `mdpQFunction_last`,
  `mdpQFunction_eq_suffixExpectedReturn`, `mdpDensityObjective_eq_mdpValueZero`,
  `sboedPredictiveDensity_prod_eq_evidence`, `mdpQFunction_incremental_eq_terminal_sub`,
  `fderiv_mdpQFunction_incremental_eq_terminal`, `coordGrad_mdpQFunction_incremental_eq_terminal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2601_05868

/-! ### 1. Parameterized Policy Sequences, Coordinate Gradients, and Jacobian Chain Rule -/

section ParameterizedPolicyAndCoordGrad

/-- Unified parameterized policy sequence $\pi_{\mathbf{w}} = \{\pi_n(\mathbf{w}, \cdot)\}_{n=1}^N$
sharing parameter $w \in W$ across all $N$ stages. -/
def unifiedParamPolicySeq {W D Y : Type*} {N : ℕ}
    (π_param : ∀ n : Fin N, W → StagePolicy D Y n.val) (w : W) : PolicySeq D Y N :=
  fun n x ↦ π_param n w x

/-- Definitional unfolding of `unifiedParamPolicySeq`. -/
theorem unifiedParamPolicySeq_def {W D Y : Type*} {N : ℕ}
    (π_param : ∀ n : Fin N, W → StagePolicy D Y n.val) (w : W) :
    unifiedParamPolicySeq π_param w = fun n x ↦ π_param n w x := by rfl

@[simp, grind =] theorem unifiedParamPolicySeq_apply {W D Y : Type*} {N : ℕ}
    (π_param : ∀ n : Fin N, W → StagePolicy D Y n.val) (w : W) (n : Fin N)
    (x : ExperimentHistory D Y n.val) :
    unifiedParamPolicySeq π_param w n x = π_param n w x := by rfl

/-- Stage-split parameterized policy sequence $\pi_{\mathbf{w}} = \{\pi_{\mathbf{w}_n}\}_{n=1}^N$
with stage parameter tuple $\mathbf{w} = (\mathbf{w}_1, \dots, \mathbf{w}_N)$. -/
def stageParamPolicySeq {D Y : Type*} {N : ℕ} {W : Fin N → Type*}
    (π_stage : ∀ n : Fin N, W n → StagePolicy D Y n.val) (w : ∀ n : Fin N, W n) :
    PolicySeq D Y N :=
  fun n x ↦ π_stage n (w n) x

/-- Definitional unfolding of `stageParamPolicySeq`. -/
theorem stageParamPolicySeq_def {D Y : Type*} {N : ℕ} {W : Fin N → Type*}
    (π_stage : ∀ n : Fin N, W n → StagePolicy D Y n.val) (w : ∀ n : Fin N, W n) :
    stageParamPolicySeq π_stage w = fun n x ↦ π_stage n (w n) x := by rfl

@[simp, grind =] theorem stageParamPolicySeq_apply {D Y : Type*} {N : ℕ} {W : Fin N → Type*}
    (π_stage : ∀ n : Fin N, W n → StagePolicy D Y n.val) (w : ∀ n : Fin N, W n) (n : Fin N)
    (x : ExperimentHistory D Y n.val) :
    stageParamPolicySeq π_stage w n x = π_stage n (w n) x := by rfl

/-- `stageParamPolicySeq` is the specialization of `unifiedParamPolicySeq` via coordinate
projection on `∀ n : Fin N, W n`. -/
theorem stageParamPolicySeq_eq_unifiedParamPolicySeq {D Y : Type*} {N : ℕ} {W : Fin N → Type*}
    (π_stage : ∀ n : Fin N, W n → StagePolicy D Y n.val) :
    stageParamPolicySeq π_stage =
      unifiedParamPolicySeq (fun n (w : ∀ k : Fin N, W k) x ↦ π_stage n (w n) x) := by rfl

/-- Assembles a stage-$n$ `ExperimentHistory D Y n` from separate design and observation tuples. -/
def zipHistory {D Y : Type*} {n : ℕ} (dh : Fin n → D) (yh : Fin n → Y) :
    ExperimentHistory D Y n :=
  fun j ↦ (dh j, yh j)

/-- Definitional unfolding of `zipHistory`. -/
theorem zipHistory_def {D Y : Type*} {n : ℕ} (dh : Fin n → D) (yh : Fin n → Y) :
    zipHistory dh yh = fun j ↦ (dh j, yh j) := by rfl

@[simp, grind =] theorem zipHistory_apply {D Y : Type*} {n : ℕ} (dh : Fin n → D) (yh : Fin n → Y)
    (j : Fin n) : zipHistory dh yh j = (dh j, yh j) := by rfl

@[simp] theorem zipHistory_fst_snd {D Y : Type*} {n : ℕ} (x : ExperimentHistory D Y n) :
    zipHistory (fun j ↦ (x j).1) (fun j ↦ (x j).2) = x := by rfl

theorem mdpTransition_zipHistory {D Y : Type*} {n : ℕ} (dh : Fin n → D) (yh : Fin n → Y)
    (d : D) (y : Y) :
    mdpTransition (zipHistory dh yh) d y = zipHistory (Fin.snoc dh d) (Fin.snoc yh y) := by
  ext j <;> refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- Coordinate gradient vector $\nabla_{\mathbf{x}} f(\mathbf{x}) \in \mathbb{R}^d$ along standard
basis vectors `Pi.single j 1`. -/
def coordGrad {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ fderiv ℝ f x (Pi.single j 1)

/-- Definitional unfolding of `coordGrad`. -/
theorem coordGrad_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordGrad f x = fun j ↦ fderiv ℝ f x (Pi.single j 1) := by rfl

@[simp, grind =] theorem coordGrad_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (j : Fin d) : coordGrad f x j = fderiv ℝ f x (Pi.single j 1) := by rfl

@[simp] theorem coordGrad_const {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    coordGrad (fun _ : Fin d → ℝ ↦ c) x = 0 := by ext j; simp [coordGrad_apply]

/-- Additivity of `coordGrad` at a point of differentiability. -/
theorem coordGrad_add {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordGrad (fun u ↦ f u + g u) x = coordGrad f x + coordGrad g x := by
  ext j; rw [coordGrad_apply, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]; simp

/-- Subtraction linearity of `coordGrad` at a point of differentiability. -/
theorem coordGrad_sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordGrad (fun u ↦ f u - g u) x = coordGrad f x - coordGrad g x := by
  ext j; rw [coordGrad_apply, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]; simp

/-- Scalar-multiple homogeneity of `coordGrad`. -/
theorem coordGrad_const_mul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    coordGrad (fun u ↦ c * f u) x = c • coordGrad f x := by
  ext j
  change fderiv ℝ (c • f) x (Pi.single j 1) = c * fderiv ℝ f x (Pi.single j 1)
  rw [fderiv_const_smul_field c]; simp

private lemma adjoint_jacobianMatrix_mulVec {d_w d_d : ℕ}
    {g : (Fin d_w → ℝ) → (Fin d_d → ℝ)} {w : Fin d_w → ℝ} (L : (Fin d_d → ℝ) →L[ℝ] ℝ) :
    (fun j : Fin d_w ↦ L (fderiv ℝ g w (Pi.single j 1))) =
      (jacobianMatrix g w)ᵀ *ᵥ fun i : Fin d_d ↦ L (Pi.single i 1) := by
  ext j
  have hv : fderiv ℝ g w (Pi.single j 1) =
      ∑ i : Fin d_d, fderiv ℝ g w (Pi.single j 1) i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [Matrix.mulVec, dotProduct, jacobianMatrix_apply]

/-- **Transposed-Jacobian coordinate gradient chain rule**: for differentiable
$g : \mathbb{R}^{d_w} \to \mathbb{R}^{d_d}$ at $w$ and differentiable $f : \mathbb{R}^{d_d} \to
\mathbb{R}$ at $g(w)$, $\nabla_w (f \circ g)(w) = J_g(w)^\top \nabla f(g(w))$. -/
theorem coordGrad_comp {d_w d_d : ℕ} {f : (Fin d_d → ℝ) → ℝ}
    {g : (Fin d_w → ℝ) → (Fin d_d → ℝ)} {w : Fin d_w → ℝ}
    (hf : DifferentiableAt ℝ f (g w)) (hg : DifferentiableAt ℝ g w) :
    coordGrad (f ∘ g) w = (jacobianMatrix g w)ᵀ *ᵥ coordGrad f (g w) := by
  ext j
  rw [coordGrad_apply, (hf.hasFDerivAt.comp w hg.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,
    congrFun (adjoint_jacobianMatrix_mulVec (g := g) (w := w) (fderiv ℝ f (g w))) j]
  rfl

end ParameterizedPolicyAndCoordGrad

/-! ### 2. Markov Trajectory Density, Q-Function, Bellman Recursion, and SBOED Telescoping -/

section MdpValueQAndTrajectory

/-- Backward dynamic-programming state-value function $V_n^\pi(\mathbf{x}_n)$ over `rem` remaining
stages ($n + \mathrm{rem} = N$) with transition density $p$ against reference measure $\nu$. -/
def mdpValueAux {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ n, ExperimentHistory D Y n → D → Y → ℝ)
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) : ∀ (rem n : ℕ), n + rem = N → ExperimentHistory D Y n → ℝ
  | 0, _, hn, x => gTerm fun i ↦ x (Fin.cast (by omega) i)
  | rem + 1, n, hn, x =>
      let d := π ⟨n, by omega⟩ x
      ∫ y, (g n x d y +
        mdpValueAux ν p g gTerm π rem (n + 1) (by omega) (mdpTransition x d y)) * p n x d y ∂ν

@[simp] theorem mdpValueAux_zero {D Y : Type*} [MeasurableSpace Y] {N n : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (hn : n + 0 = N) (x : ExperimentHistory D Y n) :
    mdpValueAux ν p g gTerm π 0 n hn x = gTerm fun i ↦ x (Fin.cast (by omega) i) := by
  simp [mdpValueAux]

theorem mdpValueAux_succ {D Y : Type*} [MeasurableSpace Y] {N rem n : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (hn : n + (rem + 1) = N) (x : ExperimentHistory D Y n) :
    mdpValueAux ν p g gTerm π (rem + 1) n hn x =
      let d := π ⟨n, by omega⟩ x
      ∫ y, (g n x d y +
        mdpValueAux ν p g gTerm π rem (n + 1) (by omega) (mdpTransition x d y)) * p n x d y ∂ν := by
  simp [mdpValueAux]

/-- Proof-irrelevance congruence in the remaining-stage count of `mdpValueAux`. -/
theorem mdpValueAux_congr_rem {D Y : Type*} [MeasurableSpace Y] {N rem₁ rem₂ n : ℕ}
    (ν : Measure Y) (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (h₁ : n + rem₁ = N) (h₂ : n + rem₂ = N) (x : ExperimentHistory D Y n) :
    mdpValueAux ν p g gTerm π rem₁ n h₁ x = mdpValueAux ν p g gTerm π rem₂ n h₂ x := by
  have hrem : rem₁ = rem₂ := by omega
  subst hrem; rfl

/-- Stage-$n$ action-value Q-function $Q_n^\pi(\mathbf{x}_n, \mathbf{d}_n)$. -/
def mdpQFunction {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ n, ExperimentHistory D Y n → D → Y → ℝ)
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (x : ExperimentHistory D Y n.val) (d : D) : ℝ :=
  ∫ y, (g n.val x d y +
    mdpValueAux ν p g gTerm π (N - (n.val + 1)) (n.val + 1) (by omega)
      (mdpTransition x d y)) * p n.val x d y ∂ν

/-- Definitional unfolding of `mdpQFunction`. -/
theorem mdpQFunction_def {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ n, ExperimentHistory D Y n → D → Y → ℝ)
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (x : ExperimentHistory D Y n.val) (d : D) :
    mdpQFunction ν p g gTerm π n x d =
      ∫ y, (g n.val x d y +
        mdpValueAux ν p g gTerm π (N - (n.val + 1)) (n.val + 1) (by omega)
          (mdpTransition x d y)) * p n.val x d y ∂ν := by rfl

/-- On-policy identity $V_n^\pi(\mathbf{x}_n) = Q_n^\pi(\mathbf{x}_n, \pi_n(\mathbf{x}_n))$. -/
theorem mdpValueAux_succ_eq_mdpQFunction {D Y : Type*} [MeasurableSpace Y] {N rem n : ℕ}
    (ν : Measure Y) (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (hn : n + (rem + 1) = N) (x : ExperimentHistory D Y n) :
    mdpValueAux ν p g gTerm π (rem + 1) n hn x =
      mdpQFunction ν p g gTerm π ⟨n, by omega⟩ x (π ⟨n, by omega⟩ x) := by
  rw [mdpValueAux_succ, mdpQFunction_def]
  refine congrArg (integral ν) (funext fun y ↦ ?_)
  dsimp only
  rw [mdpValueAux_congr_rem (rem₁ := rem) (rem₂ := N - (n + 1)) ν p g gTerm π (by omega)
    (by omega)]

/-- **Bellman recursion for `mdpQFunction` (`\eqref{eq: Q-function recursion}`)**: for every
non-terminal stage $n + 1 < N$, $Q_n^\pi(\mathbf{x}_n, \mathbf{d}_n) = \int_{\mathcal{Y}}
(g_n(\mathbf{x}_n, \mathbf{d}_n, \mathbf{y}_n) + Q_{n+1}^\pi(\mathbf{x}_{n+1},
\pi_{n+1}(\mathbf{x}_{n+1}))) p_n(\mathbf{x}_n, \mathbf{d}_n, \mathbf{y}_n) \, d\nu(\mathbf{y}_n)$.
-/
theorem mdpQFunction_bellman {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (hn : n.val + 1 < N)
    (x : ExperimentHistory D Y n.val) (d : D) :
    mdpQFunction ν p g gTerm π n x d =
      ∫ y, (g n.val x d y +
        mdpQFunction ν p g gTerm π ⟨n.val + 1, hn⟩ (mdpTransition x d y)
          (π ⟨n.val + 1, hn⟩ (mdpTransition x d y))) * p n.val x d y ∂ν := by
  rw [mdpQFunction_def]
  refine congrArg (integral ν) (funext fun y ↦ ?_)
  have hrem : (n.val + 1) + ((N - (n.val + 2)) + 1) = N := by omega
  rw [mdpValueAux_congr_rem ν p g gTerm π (by omega) hrem,
    mdpValueAux_succ_eq_mdpQFunction ν p g gTerm π hrem]

/-- Terminal-stage evaluation of `mdpQFunction` at $n + 1 = N$. -/
theorem mdpQFunction_last {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (hn : n.val + 1 = N)
    (x : ExperimentHistory D Y n.val) (d : D) :
    mdpQFunction ν p g gTerm π n x d =
      ∫ y, (g n.val x d y +
        gTerm (fun i ↦ mdpTransition x d y (Fin.cast hn.symm i))) * p n.val x d y ∂ν := by
  rw [mdpQFunction_def]
  refine congrArg (integral ν) (funext fun y ↦ ?_)
  have h0 : (n.val + 1) + 0 = N := by omega
  rw [mdpValueAux_congr_rem ν p g gTerm π (by omega) h0, mdpValueAux_zero]

/-- Full-episode Markov rollout trajectory density
$p^\pi(\mathbf{y}_{1:N}) = \prod_{n=0}^{N-1} p_n(\mathbf{x}_n, \pi_n(\mathbf{x}_n), \mathbf{y}_n)$.
-/
def trajDensity {D Y : Type*} {N : ℕ}
    (p : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (π : PolicySeq D Y N)
    (y_seq : Fin N → Y) : ℝ :=
  ∏ n : Fin N,
    let x_n := rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)
    p n.val x_n (π n x_n) (y_seq n)

/-- Definitional unfolding of `trajDensity`. -/
theorem trajDensity_def {D Y : Type*} {N : ℕ}
    (p : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (π : PolicySeq D Y N) (y_seq : Fin N → Y) :
    trajDensity p π y_seq =
      ∏ n : Fin N,
        let x_n := rolloutHistory π y_seq n.val (Nat.le_of_lt n.isLt)
        p n.val x_n (π n x_n) (y_seq n) := by rfl

/-- Expected cumulative reward objective $U(\pi)$ integrated against `trajDensity p π` over
$\nu^{\otimes N}$. -/
def mdpDensityObjective {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ n, ExperimentHistory D Y n → D → Y → ℝ)
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) : ℝ :=
  ∫ y_seq, episodeReturn g gTerm π y_seq * trajDensity p π y_seq ∂(Measure.pi fun _ : Fin N ↦ ν)

/-- Definitional unfolding of `mdpDensityObjective`. -/
theorem mdpDensityObjective_def {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ n, ExperimentHistory D Y n → D → Y → ℝ)
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) :
    mdpDensityObjective ν p g gTerm π =
      ∫ y_seq, episodeReturn g gTerm π y_seq * trajDensity p π y_seq
        ∂(Measure.pi fun _ : Fin N ↦ ν) := by rfl

/-- Remaining cumulative return from stage `n` over `rem` remaining observations (`n + rem = N`). -/
def suffixReturnAux {D Y : Type*} {N : ℕ}
    (g : ∀ n, ExperimentHistory D Y n → D → Y → ℝ)
    (gTerm : ExperimentHistory D Y N → ℝ) (π : PolicySeq D Y N) :
    ∀ (rem n : ℕ), n + rem = N → ExperimentHistory D Y n → (Fin rem → Y) → ℝ
  | 0, _, hn, x, _ => gTerm fun i ↦ x (Fin.cast (by omega) i)
  | rem + 1, n, hn, x, y_rem =>
      let d := π ⟨n, by omega⟩ x
      g n x d (y_rem 0) + suffixReturnAux g gTerm π rem (n + 1) (by omega)
        (mdpTransition x d (y_rem 0)) (Fin.tail y_rem)

@[simp] theorem suffixReturnAux_zero {D Y : Type*} {N n : ℕ}
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (hn : n + 0 = N) (x : ExperimentHistory D Y n) (y_rem : Fin 0 → Y) :
    suffixReturnAux g gTerm π 0 n hn x y_rem = gTerm fun i ↦ x (Fin.cast (by omega) i) := by
  simp [suffixReturnAux]

theorem suffixReturnAux_succ {D Y : Type*} {N rem n : ℕ}
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (hn : n + (rem + 1) = N) (x : ExperimentHistory D Y n)
    (y_rem : Fin (rem + 1) → Y) :
    suffixReturnAux g gTerm π (rem + 1) n hn x y_rem =
      let d := π ⟨n, by omega⟩ x
      g n x d (y_rem 0) + suffixReturnAux g gTerm π rem (n + 1) (by omega)
        (mdpTransition x d (y_rem 0)) (Fin.tail y_rem) := by
  simp [suffixReturnAux]

/-- Conditional Markov transition density product from stage `n` over `rem` remaining observations
(`n + rem = N`). -/
def suffixDensityAux {D Y : Type*} {N : ℕ}
    (p : ∀ n, ExperimentHistory D Y n → D → Y → ℝ) (π : PolicySeq D Y N) :
    ∀ (rem n : ℕ), n + rem = N → ExperimentHistory D Y n → (Fin rem → Y) → ℝ
  | 0, _, _, _, _ => 1
  | rem + 1, n, hn, x, y_rem =>
      let d := π ⟨n, by omega⟩ x
      p n x d (y_rem 0) * suffixDensityAux p π rem (n + 1) (by omega)
        (mdpTransition x d (y_rem 0)) (Fin.tail y_rem)

@[simp] theorem suffixDensityAux_zero {D Y : Type*} {N n : ℕ}
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (π : PolicySeq D Y N)
    (hn : n + 0 = N) (x : ExperimentHistory D Y n) (y_rem : Fin 0 → Y) :
    suffixDensityAux p π 0 n hn x y_rem = 1 := by
  simp [suffixDensityAux]

theorem suffixDensityAux_succ {D Y : Type*} {N rem n : ℕ}
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (π : PolicySeq D Y N)
    (hn : n + (rem + 1) = N) (x : ExperimentHistory D Y n) (y_rem : Fin (rem + 1) → Y) :
    suffixDensityAux p π (rem + 1) n hn x y_rem =
      let d := π ⟨n, by omega⟩ x
      p n x d (y_rem 0) * suffixDensityAux p π rem (n + 1) (by omega)
        (mdpTransition x d (y_rem 0)) (Fin.tail y_rem) := by
  simp [suffixDensityAux]

/-- Multi-step suffix trajectory expectation representation of $Q_n^\pi(\mathbf{x}_n, \mathbf{d}_n)$
(`\eqref{eq: Q-function}`) over `Measure.pi (fun _ : Fin (N - n.val) ↦ ν)`. -/
def suffixExpectedReturn {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (x : ExperimentHistory D Y n.val) (d : D) : ℝ :=
  ∫ y_suf : Fin (N - n.val) → Y,
    (let y₀ := y_suf ⟨0, by omega⟩
     let y_rest : Fin (N - (n.val + 1)) → Y := fun j ↦ y_suf ⟨j.val + 1, by omega⟩
     let x' := mdpTransition x d y₀
     (g n.val x d y₀ +
       suffixReturnAux g gTerm π (N - (n.val + 1)) (n.val + 1) (by omega) x' y_rest) *
     (p n.val x d y₀ * suffixDensityAux p π (N - (n.val + 1)) (n.val + 1) (by omega) x' y_rest))
    ∂(Measure.pi fun _ : Fin (N - n.val) ↦ ν)

/-- Definitional unfolding of `suffixExpectedReturn`. -/
theorem suffixExpectedReturn_def {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (x : ExperimentHistory D Y n.val) (d : D) :
    suffixExpectedReturn ν p g gTerm π n x d =
      ∫ y_suf : Fin (N - n.val) → Y,
        (let y₀ := y_suf ⟨0, by omega⟩
         let y_rest : Fin (N - (n.val + 1)) → Y := fun j ↦ y_suf ⟨j.val + 1, by omega⟩
         let x' := mdpTransition x d y₀
         (g n.val x d y₀ +
           suffixReturnAux g gTerm π (N - (n.val + 1)) (n.val + 1) (by omega) x' y_rest) *
         (p n.val x d y₀ *
           suffixDensityAux p π (N - (n.val + 1)) (n.val + 1) (by omega) x' y_rest))
        ∂(Measure.pi fun _ : Fin (N - n.val) ↦ ν) := by rfl

private def overrideStagePolicy {D Y : Type*} {N : ℕ} (π : PolicySeq D Y N) (n : Fin N) (d : D) :
    PolicySeq D Y N :=
  fun k x ↦ if k.val = n.val then d else π k x

private lemma mdpValueAux_override_gt {D Y : Type*} [MeasurableSpace Y] {N : ℕ} (ν : Measure Y)
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (d : D) :
    ∀ (rem m : ℕ) (hm : m + rem = N), n.val < m → ∀ x : ExperimentHistory D Y m,
      mdpValueAux ν p g gTerm (overrideStagePolicy π n d) rem m hm x =
        mdpValueAux ν p g gTerm π rem m hm x
  | 0, _, _, _, _ => rfl
  | rem + 1, m, hm, hlt, x => by
      have hne : m ≠ n.val := by omega
      simp only [mdpValueAux_succ, overrideStagePolicy, hne, ↓reduceIte]
      refine congrArg (integral ν) (funext fun y ↦ ?_)
      rw [mdpValueAux_override_gt ν p g gTerm π n d rem (m + 1) (by omega) (by omega)]

private lemma mdpQFunction_eq_mdpValueAux_override {D Y : Type*} [MeasurableSpace Y] {N : ℕ}
    (ν : Measure Y) (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (x : ExperimentHistory D Y n.val) (d : D) :
    mdpQFunction ν p g gTerm π n x d =
      mdpValueAux ν p g gTerm (overrideStagePolicy π n d) ((N - (n.val + 1)) + 1) n.val
        (by omega) x := by
  rw [mdpQFunction_def, mdpValueAux_succ]
  simp only [overrideStagePolicy, ↓reduceIte]
  refine congrArg (integral ν) (funext fun y ↦ ?_)
  rw [mdpValueAux_override_gt ν p g gTerm π n d _ (n.val + 1) (by omega) (by omega)]

private lemma suffixAux_override_gt {D Y : Type*} {N : ℕ}
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (n : Fin N) (d : D) :
    ∀ (rem m : ℕ) (hm : m + rem = N), n.val < m → ∀ (x : ExperimentHistory D Y m)
      (y_rem : Fin rem → Y),
      suffixReturnAux g gTerm (overrideStagePolicy π n d) rem m hm x y_rem =
        suffixReturnAux g gTerm π rem m hm x y_rem ∧
      suffixDensityAux p (overrideStagePolicy π n d) rem m hm x y_rem =
        suffixDensityAux p π rem m hm x y_rem
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | rem + 1, m, hm, hlt, x, y_rem => by
      have hne : m ≠ n.val := by omega
      obtain ⟨hr, hp⟩ := suffixAux_override_gt p g gTerm π n d rem (m + 1) (by omega) (by omega)
        (mdpTransition x (π ⟨m, by omega⟩ x) (y_rem 0)) (Fin.tail y_rem)
      simp [suffixReturnAux, suffixDensityAux, overrideStagePolicy, hne, hr, hp]

/-- Joint measurability of the single-step history transition `mdpTransition`. -/
theorem measurable_mdpTransition {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    {n : ℕ} :
    Measurable fun q : ExperimentHistory D Y n × D × Y ↦ mdpTransition q.1 q.2.1 q.2.2 :=
  Measurable.of_eval fun i : Fin (n + 1) ↦ Fin.lastCases
    (motive := fun i ↦ Measurable fun q : ExperimentHistory D Y n × D × Y ↦
      mdpTransition q.1 q.2.1 q.2.2 i)
    (by simp only [mdpTransition_last]; exact measurable_snd)
    (fun j : Fin n ↦ by
      simp only [mdpTransition_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst) i

private lemma measurable_overrideStagePolicy {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    {N : ℕ} {π : PolicySeq D Y N} (hπ : ∀ k : Fin N, Measurable (π k)) (n : Fin N) (d : D)
    (k : Fin N) : Measurable (overrideStagePolicy π n d k) := by
  by_cases hk : k.val = n.val
  · have heq : overrideStagePolicy π n d k = fun _ ↦ d :=
      funext fun _ ↦ by simp [overrideStagePolicy, hk]
    rw [heq]; exact measurable_const
  · have heq : overrideStagePolicy π n d k = π k :=
      funext fun _ ↦ by simp [overrideStagePolicy, hk]
    rw [heq]; exact hπ k

/-- Unified Banach-space Markov-step Fubini decomposition over `Fin (rem + 1) → Y`. -/
theorem integral_pi_succ_mul_density {Y E : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {rem : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p₀ : Y → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ y, 0 ≤ p₀ y) (hp₀_int : Integrable p₀ ν)
    {P : Y → (Fin rem → Y) → ℝ} (hP_meas : Measurable fun q : Y × (Fin rem → Y) ↦ P q.1 q.2)
    (hP_nn : ∀ y w, 0 ≤ P y w)
    (hP_int : ∀ y, Integrable (P y) (Measure.pi fun _ : Fin rem ↦ ν))
    (hP_norm : ∀ y, ∫ w, P y w ∂(Measure.pi fun _ : Fin rem ↦ ν) = 1)
    {R : Y → (Fin rem → Y) → E}
    (hR_meas : StronglyMeasurable fun q : Y × (Fin rem → Y) ↦ R q.1 q.2)
    {C : ℝ} (hR_bdd : ∀ y w, ‖R y w‖ ≤ C) :
    let F : (Fin (rem + 1) → Y) → E :=
      fun z ↦ (p₀ (z 0) * P (z 0) (Fin.tail z)) • R (z 0) (Fin.tail z)
    Integrable F (Measure.pi fun _ : Fin (rem + 1) ↦ ν) ∧
      (∫ z, F z ∂(Measure.pi fun _ : Fin (rem + 1) ↦ ν)) =
        ∫ y₀, p₀ y₀ • (∫ w, P y₀ w • R y₀ w ∂(Measure.pi fun _ : Fin rem ↦ ν)) ∂ν := by
  intro F
  let μ_rem := Measure.pi fun _ : Fin rem ↦ ν
  have hdom_meas : Measurable fun q : Y × (Fin rem → Y) ↦ p₀ q.1 * P q.1 q.2 :=
    (hp₀_meas.comp measurable_fst).mul hP_meas
  have hdom_int : Integrable (fun q : Y × (Fin rem → Y) ↦ p₀ q.1 * P q.1 q.2) (ν.prod μ_rem) := by
    refine ⟨hdom_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : (fun q : Y × (Fin rem → Y) ↦ ‖p₀ q.1 * P q.1 q.2‖ₑ) =
        fun q ↦ ENNReal.ofReal (p₀ q.1 * P q.1 q.2) :=
      funext fun q ↦ Real.eNorm_eq_ofReal (mul_nonneg (hp₀_nn q.1) (hP_nn q.1 q.2))
    rw [henorm, lintegral_prod _ hdom_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ y₀ : Y, (∫⁻ w, ENNReal.ofReal (p₀ y₀ * P y₀ w) ∂μ_rem) =
        ENNReal.ofReal (p₀ y₀) * ENNReal.ofReal 1 := fun y₀ ↦ by
      simp_rw [ENNReal.ofReal_mul (hp₀_nn y₀)]
      have hPy₀ : Measurable fun w : Fin rem → Y ↦ ENNReal.ofReal (P y₀ w) :=
        (hP_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [lintegral_const_mul _ hPy₀,
        ← ofReal_integral_eq_lintegral_ofReal (hP_int y₀) (ae_of_all _ (hP_nn y₀)), hP_norm y₀]
    simp_rw [hinner, ENNReal.ofReal_one, mul_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hp₀_int (ae_of_all _ hp₀_nn)]
    exact ENNReal.ofReal_lt_top
  let C' := max C 0
  have hprod_sm : StronglyMeasurable fun q : Y × (Fin rem → Y) ↦ F (Fin.cons q.1 q.2) :=
    hdom_meas.stronglyMeasurable.smul hR_meas
  have hprod_int : Integrable (fun q : Y × (Fin rem → Y) ↦ F (Fin.cons q.1 q.2))
      (ν.prod μ_rem) := by
    refine (hdom_int.const_mul C').mono' hprod_sm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simp only [F, Fin.cons_zero, Fin.tail_cons, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hp₀_nn q.1) (hP_nn q.1 q.2)), mul_comm C']
    exact mul_le_mul_of_nonneg_left ((hR_bdd q.1 q.2).trans (le_max_left C 0))
      (mul_nonneg (hp₀_nn q.1) (hP_nn q.1 q.2))
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (rem + 1) ↦ ν) 0).symm
  have hF_int : Integrable F (Measure.pi fun _ : Fin (rem + 1) ↦ ν) := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simpa only [Function.comp_def,
      fun q : Y × (Fin rem → Y) ↦ MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons
        q.1 q.2] using hprod_int
  refine ⟨hF_int, ?_⟩
  have hswap : Integrable (Function.uncurry fun w y₀ ↦ F (Fin.cons y₀ w)) (μ_rem.prod ν) :=
    hprod_int.swap
  rw [Measure.integral_pi_fin_succ_eq_integral_integral_finCons ν F hprod_int,
    integral_integral_swap hswap]
  refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
  dsimp only
  have hpt : (fun w : Fin rem → Y ↦ F (Fin.cons y₀ w)) =
      fun w ↦ p₀ y₀ • (P y₀ w • R y₀ w) := funext fun w ↦ by
    simp only [F, Fin.cons_zero, Fin.tail_cons, mul_smul]
  rw [hpt, integral_smul]

/-- Joint measurability of `suffixDensityAux` in the current history and remaining observations. -/
theorem measurable_suffixDensityAux {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    {N : ℕ} {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    ∀ (rem n : ℕ) (hn : n + rem = N),
      Measurable fun q : ExperimentHistory D Y n × (Fin rem → Y) ↦
        suffixDensityAux p π rem n hn q.1 q.2
  | 0, _, _ => measurable_const
  | rem + 1, n, hn => by
      simp only [suffixDensityAux]
      have hd : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦
          π ⟨n, by omega⟩ q.1 := (hπ_meas ⟨n, by omega⟩).comp measurable_fst
      have hy0 : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦ q.2 0 :=
        (measurable_pi_apply (0 : Fin (rem + 1))).comp measurable_snd
      have htail : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦
          Fin.tail q.2 :=
        Measurable.of_eval fun j : Fin rem ↦ (measurable_pi_apply j.succ).comp measurable_snd
      have hx' := measurable_mdpTransition.comp (measurable_fst.prodMk (hd.prodMk hy0))
      exact ((hp_meas n).comp (measurable_fst.prodMk (hd.prodMk hy0))).mul
        ((measurable_suffixDensityAux hp_meas hπ_meas rem (n + 1) (by omega)).comp
          (hx'.prodMk htail))

/-- Joint measurability of `suffixReturnAux` in the current history and remaining observations. -/
theorem measurable_suffixReturnAux {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    {N : ℕ} {g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ g k q.1 q.2.1 q.2.2)
    {gTerm : ExperimentHistory D Y N → ℝ} (hgTerm_meas : Measurable gTerm)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    ∀ (rem n : ℕ) (hn : n + rem = N),
      Measurable fun q : ExperimentHistory D Y n × (Fin rem → Y) ↦
        suffixReturnAux g gTerm π rem n hn q.1 q.2
  | 0, _, hn => hgTerm_meas.comp <| Measurable.of_eval fun i : Fin N ↦
      (measurable_pi_apply (Fin.cast (by omega) i)).comp measurable_fst
  | rem + 1, n, hn => by
      simp only [suffixReturnAux]
      have hd : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦
          π ⟨n, by omega⟩ q.1 := (hπ_meas ⟨n, by omega⟩).comp measurable_fst
      have hy0 : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦ q.2 0 :=
        (measurable_pi_apply (0 : Fin (rem + 1))).comp measurable_snd
      have htail : Measurable fun q : ExperimentHistory D Y n × (Fin (rem + 1) → Y) ↦
          Fin.tail q.2 :=
        Measurable.of_eval fun j : Fin rem ↦ (measurable_pi_apply j.succ).comp measurable_snd
      have hx' := measurable_mdpTransition.comp (measurable_fst.prodMk (hd.prodMk hy0))
      exact ((hg_meas n).comp (measurable_fst.prodMk (hd.prodMk hy0))).add
        ((measurable_suffixReturnAux hg_meas hgTerm_meas hπ_meas rem (n + 1) (by omega)).comp
          (hx'.prodMk htail))

/-- Nonnegativity, integrability, and unit-normalization of `suffixDensityAux` over $\nu^{\otimes
\mathrm{rem}}$. -/
theorem suffixDensityAux_props {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    {N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    ∀ (rem n : ℕ) (hn : n + rem = N) (x : ExperimentHistory D Y n),
      (∀ w, 0 ≤ suffixDensityAux p π rem n hn x w) ∧
      Integrable (suffixDensityAux p π rem n hn x) (Measure.pi fun _ : Fin rem ↦ ν) ∧
      ∫ w, suffixDensityAux p π rem n hn x w ∂(Measure.pi fun _ : Fin rem ↦ ν) = 1
  | 0, _, _, _ => by
      have : ∀ i : Fin 0, IsProbabilityMeasure ((fun _ : Fin 0 ↦ ν) i) := fun i ↦ i.elim0
      exact ⟨fun _ ↦ zero_le_one, integrable_const 1, by simp [suffixDensityAux]⟩
  | rem + 1, n, hn, x => by
      let d := π ⟨n, by omega⟩ x
      have ih := fun y₀ ↦ suffixDensityAux_props ν hp_meas hp_nn hp_int hp_norm hπ_meas rem
        (n + 1) (by omega) (mdpTransition x d y₀)
      have hx_m : Measurable fun q : Y × (Fin rem → Y) ↦ (mdpTransition x d q.1, q.2) :=
        (measurable_mdpTransition.comp (measurable_const.prodMk (measurable_const.prodMk
          measurable_fst))).prodMk measurable_snd
      have hfub := integral_pi_succ_mul_density ν
        ((hp_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (hp_nn n x d) (hp_int n x d)
        (P := fun y₀ w ↦ suffixDensityAux p π rem (n + 1) (by omega) (mdpTransition x d y₀) w)
        ((measurable_suffixDensityAux hp_meas hπ_meas rem (n + 1) (by omega)).comp hx_m)
        (fun y₀ w ↦ (ih y₀).1 w) (fun y₀ ↦ (ih y₀).2.1) (fun y₀ ↦ (ih y₀).2.2)
        (R := fun _ _ ↦ (1 : ℝ)) stronglyMeasurable_const (C := 1) (fun _ _ ↦ by norm_num)
      refine ⟨fun z ↦ mul_nonneg (hp_nn n x d _) ((ih _).1 _), ?_, ?_⟩
      · simpa [suffixDensityAux, d] using hfub.1
      · have heq := hfub.2
        simp only [smul_eq_mul, mul_one] at heq
        simpa [suffixDensityAux, d, fun y₀ ↦ (ih y₀).2.2, hp_norm n x d] using heq

private lemma suffixExpected_aux_eq_mdpValueAux {D Y : Type*}
    [MeasurableSpace D] [MeasurableSpace Y] {N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ g k q.1 q.2.1 q.2.2)
    {gTerm : ExperimentHistory D Y N → ℝ} (hgTerm_meas : Measurable gTerm)
    {B : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B) (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    ∀ (rem n : ℕ) (hn : n + rem = N) (x : ExperimentHistory D Y n),
      (∀ w, |suffixReturnAux g gTerm π rem n hn x w| ≤ ((rem : ℝ) + 1) * max B 0) ∧
      Integrable (fun w ↦ suffixReturnAux g gTerm π rem n hn x w *
        suffixDensityAux p π rem n hn x w) (Measure.pi fun _ : Fin rem ↦ ν) ∧
      (∫ w, suffixReturnAux g gTerm π rem n hn x w * suffixDensityAux p π rem n hn x w
          ∂(Measure.pi fun _ : Fin rem ↦ ν)) = mdpValueAux ν p g gTerm π rem n hn x
  | 0, n, hn, x => by
      have : ∀ i : Fin 0, IsProbabilityMeasure ((fun _ : Fin 0 ↦ ν) i) := fun i ↦ i.elim0
      refine ⟨fun _ ↦ ?_, ?_, by simp [suffixReturnAux, suffixDensityAux, mdpValueAux]⟩
      · dsimp only [suffixReturnAux]
        push_cast
        linarith [(hgTerm_bdd (fun i ↦ x (Fin.cast (by omega) i))).trans (le_max_left B 0)]
      · simp only [suffixReturnAux, suffixDensityAux, mul_one]
        exact integrable_const _
  | rem + 1, n, hn, x => by
      let B' := max B 0
      let d := π ⟨n, by omega⟩ x
      have hd_sub := fun y₀ ↦ suffixDensityAux_props ν hp_meas hp_nn hp_int hp_norm hπ_meas rem
        (n + 1) (by omega) (mdpTransition x d y₀)
      have ih := fun y₀ ↦ suffixExpected_aux_eq_mdpValueAux ν hp_meas hp_nn hp_int hp_norm
        hg_meas hgTerm_meas hg_bdd hgTerm_bdd hπ_meas rem (n + 1) (by omega) (mdpTransition x d y₀)
      have hR_bdd : ∀ y₀ (w : Fin rem → Y),
          |g n x d y₀ + suffixReturnAux g gTerm π rem (n + 1) (by omega) (mdpTransition x d y₀) w| ≤
            (((rem + 1 : ℕ) : ℝ) + 1) * B' := fun y₀ w ↦ by
        calc |g n x d y₀ + suffixReturnAux g gTerm π rem (n + 1) (by omega) _ w|
            ≤ |g n x d y₀| + |suffixReturnAux g gTerm π rem (n + 1) (by omega) _ w| :=
              abs_add_le _ _
          _ ≤ B' + ((rem : ℝ) + 1) * B' :=
              add_le_add ((hg_bdd n x d y₀).trans (le_max_left B 0)) ((ih y₀).1 w)
          _ = (((rem + 1 : ℕ) : ℝ) + 1) * B' := by push_cast; ring
      have hx_m : Measurable fun q : Y × (Fin rem → Y) ↦ (mdpTransition x d q.1, q.2) :=
        (measurable_mdpTransition.comp (measurable_const.prodMk (measurable_const.prodMk
          measurable_fst))).prodMk measurable_snd
      have hR_meas : Measurable fun q : Y × (Fin rem → Y) ↦
          g n x d q.1 + suffixReturnAux g gTerm π rem (n + 1) (by omega)
            (mdpTransition x d q.1) q.2 :=
        ((hg_meas n).comp (measurable_const.prodMk (measurable_const.prodMk
          measurable_fst))).add ((measurable_suffixReturnAux hg_meas hgTerm_meas hπ_meas rem
            (n + 1) (by omega)).comp hx_m)
      have hfub := integral_pi_succ_mul_density ν (p₀ := p n x d)
        ((hp_meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (hp_nn n x d) (hp_int n x d)
        (P := fun y₀ w ↦ suffixDensityAux p π rem (n + 1) (by omega) (mdpTransition x d y₀) w)
        ((measurable_suffixDensityAux hp_meas hπ_meas rem (n + 1) (by omega)).comp hx_m)
        (fun y₀ w ↦ (hd_sub y₀).1 w) (fun y₀ ↦ (hd_sub y₀).2.1) (fun y₀ ↦ (hd_sub y₀).2.2)
        (R := fun y₀ w ↦ g n x d y₀ +
          suffixReturnAux g gTerm π rem (n + 1) (by omega) (mdpTransition x d y₀) w)
        hR_meas.stronglyMeasurable (C := (((rem + 1 : ℕ) : ℝ) + 1) * B')
        (fun y₀ w ↦ by rw [Real.norm_eq_abs]; exact hR_bdd y₀ w)
      have hcomm : (fun z : Fin (rem + 1) → Y ↦
          suffixReturnAux g gTerm π (rem + 1) n hn x z *
            suffixDensityAux p π (rem + 1) n hn x z) =
          fun z ↦ (p n x d (z 0) * suffixDensityAux p π rem (n + 1) (by omega)
            (mdpTransition x d (z 0)) (Fin.tail z)) •
            (g n x d (z 0) + suffixReturnAux g gTerm π rem (n + 1) (by omega)
              (mdpTransition x d (z 0)) (Fin.tail z)) :=
        funext fun z ↦ by simp only [suffixReturnAux, suffixDensityAux, d, smul_eq_mul, mul_comm]
      refine ⟨fun z ↦ hR_bdd (z 0) (Fin.tail z), hcomm ▸ hfub.1, ?_⟩
      rw [hcomm, hfub.2, mdpValueAux_succ]
      refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
      dsimp only
      have hsplit : (fun w : Fin rem → Y ↦
          suffixDensityAux p π rem (n + 1) (by omega) (mdpTransition x d y₀) w •
            (g n x d y₀ + suffixReturnAux g gTerm π rem (n + 1) (by omega)
              (mdpTransition x d y₀) w)) =
          fun w ↦ g n x d y₀ *
              suffixDensityAux p π rem (n + 1) (by omega) (mdpTransition x d y₀) w +
            suffixReturnAux g gTerm π rem (n + 1) (by omega) (mdpTransition x d y₀) w *
              suffixDensityAux p π rem (n + 1) (by omega) (mdpTransition x d y₀) w :=
        funext fun w ↦ by simp only [smul_eq_mul]; ring
      rw [hsplit, integral_add ((hd_sub y₀).2.1.const_mul _) (ih y₀).2.1, integral_const_mul,
        (hd_sub y₀).2.2, (ih y₀).2.2, smul_eq_mul]; ring

/-- **Equivalence of backward DP `mdpQFunction` and multi-step trajectory expectation
`suffixExpectedReturn` (`\eqref{eq: Q-function}`)** under `[SigmaFinite ν]`. -/
theorem mdpQFunction_eq_suffixExpectedReturn {D Y : Type*}
    [MeasurableSpace D] [MeasurableSpace Y] {N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ g k q.1 q.2.1 q.2.2)
    {gTerm : ExperimentHistory D Y N → ℝ} (hgTerm_meas : Measurable gTerm)
    {B : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B) (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k))
    (n : Fin N) (x : ExperimentHistory D Y n.val) (d : D) :
    mdpQFunction ν p g gTerm π n x d = suffixExpectedReturn ν p g gTerm π n x d := by
  let rem := N - (n.val + 1)
  have hval := (suffixExpected_aux_eq_mdpValueAux ν hp_meas hp_nn hp_int hp_norm hg_meas
    hgTerm_meas hg_bdd hgTerm_bdd (measurable_overrideStagePolicy hπ_meas n d) (rem + 1) n.val
    (by omega) x).2.2
  rw [mdpQFunction_eq_mdpValueAux_override ν p g gTerm π n x d, ← hval, suffixExpectedReturn_def]
  have hm : rem + 1 = N - n.val := by omega
  have hmp := measurePreserving_piCongrLeft (α := fun _ : Fin (N - n.val) ↦ Y) (μ := fun _ ↦ ν)
    (finCongr hm)
  rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hy0 : MeasurableEquiv.piCongrLeft (fun _ : Fin (N - n.val) ↦ Y) (finCongr hm) z
      ⟨0, by omega⟩ = z 0 := by rfl
  have hyr : (fun j : Fin rem ↦ MeasurableEquiv.piCongrLeft (fun _ : Fin (N - n.val) ↦ Y)
      (finCongr hm) z ⟨j.val + 1, by omega⟩) = Fin.tail z := by rfl
  obtain ⟨hr, hp⟩ := suffixAux_override_gt p g gTerm π n d rem (n.val + 1) (by omega) (by omega)
    (mdpTransition x d (z 0)) (Fin.tail z)
  dsimp only [Function.comp_def]
  rw [hy0, hyr]
  simp only [suffixReturnAux, suffixDensityAux, overrideStagePolicy, ↓reduceIte, hr, hp]
  rfl

/-- Evaluation of `suffixReturnAux` and `suffixDensityAux` along a closed-loop rollout trajectory.
-/
theorem suffixAux_eq_rollout {D Y : Type*} {N : ℕ}
    (p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ)
    (g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ) (gTerm : ExperimentHistory D Y N → ℝ)
    (π : PolicySeq D Y N) (y_seq : Fin N → Y) :
    ∀ (rem n : ℕ) (hn : n + rem = N),
      suffixReturnAux g gTerm π rem n hn (rolloutHistory π y_seq n (by omega))
        (fun j : Fin rem ↦ y_seq ⟨n + j.val, by omega⟩) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n ≤ k.val),
          let x_k := rolloutHistory π y_seq k.val (Nat.le_of_lt k.isLt)
          g k.val x_k (π k x_k) (y_seq k)) + gTerm (rolloutHistory π y_seq N le_rfl) ∧
      suffixDensityAux p π rem n hn (rolloutHistory π y_seq n (by omega))
        (fun j : Fin rem ↦ y_seq ⟨n + j.val, by omega⟩) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ n ≤ k.val),
          let x_k := rolloutHistory π y_seq k.val (Nat.le_of_lt k.isLt)
          p k.val x_k (π k x_k) (y_seq k)
  | 0, n, hn => by
      have hn' : n = N := by omega
      subst hn'
      have hemp : Finset.univ.filter (fun k : Fin n ↦ n ≤ k.val) = ∅ := by ext k; simp
      simp [suffixReturnAux, suffixDensityAux, hemp]
  | rem + 1, n, hn => by
      simp only [suffixReturnAux, suffixDensityAux]
      have hy0 : y_seq ⟨n + (0 : Fin (rem + 1)).val, by omega⟩ = y_seq ⟨n, by omega⟩ :=
        congrArg y_seq (Fin.ext (by simp))
      have htrans : mdpTransition (rolloutHistory π y_seq n (by omega))
          (π ⟨n, by omega⟩ (rolloutHistory π y_seq n (by omega))) (y_seq ⟨n, by omega⟩) =
          rolloutHistory π y_seq (n + 1) (by omega) := (rolloutHistory_succ π y_seq (by omega)).symm
      have htail : Fin.tail (fun j : Fin (rem + 1) ↦ y_seq ⟨n + j.val, by omega⟩) =
          fun j : Fin rem ↦ y_seq ⟨(n + 1) + j.val, by omega⟩ :=
        funext fun j ↦ congrArg y_seq (Fin.ext (by simp; omega))
      obtain ⟨ih_r, ih_p⟩ := suffixAux_eq_rollout p g gTerm π y_seq rem (n + 1) (by omega)
      rw [hy0, htrans, htail, ih_r, ih_p]
      let nFin : Fin N := ⟨n, by omega⟩
      have hfilt : Finset.univ.filter (fun k : Fin N ↦ n ≤ k.val) =
          insert nFin (Finset.univ.filter (fun k : Fin N ↦ n + 1 ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, nFin]; omega
      have hnotmem : nFin ∉ Finset.univ.filter (fun k : Fin N ↦ n + 1 ≤ k.val) := by simp [nFin]
      rw [hfilt, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem]
      exact ⟨by dsimp only [nFin]; ring, rfl⟩

/-- **Full-horizon trajectory expectation identity**: for $0 < N$, `mdpDensityObjective` equals
`mdpQFunction` at stage `0` and `emptyHistory D Y`. -/
theorem mdpDensityObjective_eq_mdpValueZero {D Y : Type*}
    [MeasurableSpace D] [MeasurableSpace Y] {N : ℕ} (hN : 0 < N) (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {g : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hg_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ g k q.1 q.2.1 q.2.2)
    {gTerm : ExperimentHistory D Y N → ℝ} (hgTerm_meas : Measurable gTerm)
    {B : ℝ} (hg_bdd : ∀ k x d y, |g k x d y| ≤ B) (hgTerm_bdd : ∀ xN, |gTerm xN| ≤ B)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    mdpDensityObjective ν p g gTerm π =
      mdpQFunction ν p g gTerm π ⟨0, hN⟩ (emptyHistory D Y) (π ⟨0, hN⟩ (emptyHistory D Y)) := by
  have hval := (suffixExpected_aux_eq_mdpValueAux ν hp_meas hp_nn hp_int hp_norm hg_meas
    hgTerm_meas hg_bdd hgTerm_bdd hπ_meas N 0 (Nat.zero_add N) (emptyHistory D Y)).2.2
  have hN_succ : 0 + ((N - 1) + 1) = N := by omega
  rw [mdpValueAux_congr_rem ν p g gTerm π (Nat.zero_add N) hN_succ,
    mdpValueAux_succ_eq_mdpQFunction ν p g gTerm π hN_succ] at hval
  rw [← hval, mdpDensityObjective_def]
  refine integral_congr_ae (ae_of_all _ fun y_seq ↦ ?_)
  dsimp only
  obtain ⟨hr, hp_eq⟩ := suffixAux_eq_rollout p g gTerm π y_seq N 0 (Nat.zero_add N)
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ 0 ≤ k.val) = Finset.univ := by ext k; simp
  have hy_id : (fun j : Fin N ↦ y_seq ⟨0 + j.val, by omega⟩) = y_seq := by ext j; simp
  rw [rolloutHistory_zero, hy_id, hfilt] at hr hp_eq
  rw [hr, hp_eq, episodeReturn_def, trajDensity_def]

/-! #### Sequential Bayesian Predictive Density Telescoping -/

/-- Accumulated observation time index set $\bigcup_{j < m} \mathcal{K}_j$ prior to stage $m$. -/
def prefixStageTimes {N K : ℕ} (stageTimes : Fin N → Finset (Fin K)) (m : ℕ) : Finset (Fin K) :=
  (Finset.univ.filter fun j : Fin N ↦ j.val < m).biUnion stageTimes

/-- Definitional unfolding of `prefixStageTimes`. -/
theorem prefixStageTimes_def {N K : ℕ} (stageTimes : Fin N → Finset (Fin K)) (m : ℕ) :
    prefixStageTimes stageTimes m =
      (Finset.univ.filter fun j : Fin N ↦ j.val < m).biUnion stageTimes := by rfl

@[simp] theorem prefixStageTimes_zero {N K : ℕ} (stageTimes : Fin N → Finset (Fin K)) :
    prefixStageTimes stageTimes 0 = ∅ := by ext k; simp [prefixStageTimes_def]

/-- Stage-$n$ normalized Gaussian posterior-predictive observation density
$p(\mathbf{y}_n \mid \mathbf{x}_n, \mathbf{d}_n)$. -/
def sboedPredictiveDensity {M : Type*} [MeasurableSpace M] {N K d_y : ℕ}
    (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (stageTimes : Fin N → Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (n : Fin N) : ℝ :=
  (2 * Real.pi) ^ (-((stageTimes n).card * d_y : ℝ) / 2) *
    Γ_noise.det ^ (-((stageTimes n).card : ℝ) / 2) *
    modelEvidence (bayesianPosterior μ_prior Γ_noise (prefixStageTimes stageTimes n.val) F y)
      Γ_noise (stageTimes n) F y

/-- Definitional unfolding of `sboedPredictiveDensity`. -/
theorem sboedPredictiveDensity_def {M : Type*} [MeasurableSpace M] {N K d_y : ℕ}
    (μ_prior : Measure M) (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (stageTimes : Fin N → Finset (Fin K)) (F : Fin K → M → EuclideanSpace ℝ (Fin d_y))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) (n : Fin N) :
    sboedPredictiveDensity μ_prior Γ_noise stageTimes F y n =
      (2 * Real.pi) ^ (-((stageTimes n).card * d_y : ℝ) / 2) *
        Γ_noise.det ^ (-((stageTimes n).card : ℝ) / 2) *
        modelEvidence (bayesianPosterior μ_prior Γ_noise (prefixStageTimes stageTimes n.val) F y)
          Γ_noise (stageTimes n) F y := by rfl

private lemma fin_prod_div_telescope {N : ℕ} {f : Fin (N + 1) → ℝ} (hf : ∀ k, f k ≠ 0) :
    (∏ n : Fin N, f n.succ / f (Fin.castSucc n)) = f (Fin.last N) / f 0 := by
  induction N with
  | zero => simp [div_self (hf 0)]
  | succ N ih =>
    rw [Fin.prod_univ_castSucc]
    have hprev := ih (f := fun k : Fin (N + 1) ↦ f (Fin.castSucc k)) (fun k ↦ hf (Fin.castSucc k))
    have hcomm : ∀ k : Fin N, (Fin.castSucc k).succ = Fin.castSucc k.succ := fun _ ↦ Fin.ext rfl
    simp only [Fin.castSucc_zero] at hprev
    simp_rw [hcomm]; rw [hprev, Fin.succ_last]
    have h1 := hf (Fin.castSucc (Fin.last N)); have h0 := hf 0
    field_simp

/-- **Bayesian SBOED posterior-predictive density telescoping**: for any probability prior
`μ_prior`, positive-definite `Γ_noise`, and `IsStageTimePartition N K stageTimes`, the product of
stagewise posterior-predictive densities equals the full-horizon prior-predictive Gaussian
evidence. -/
theorem sboedPredictiveDensity_prod_eq_evidence {M : Type*} [MeasurableSpace M] {N K d_y : ℕ}
    (μ_prior : Measure M) [IsProbabilityMeasure μ_prior]
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    {stageTimes : Fin N → Finset (Fin K)} (hp : IsStageTimePartition N K stageTimes)
    {F : Fin K → M → EuclideanSpace ℝ (Fin d_y)} (hF : ∀ k, Measurable (F k))
    (y : Fin K → EuclideanSpace ℝ (Fin d_y)) :
    (∏ n : Fin N, sboedPredictiveDensity μ_prior Γ_noise stageTimes F y n) =
      (2 * Real.pi) ^ (-(K * d_y : ℝ) / 2) * Γ_noise.det ^ (-(K : ℝ) / 2) *
        modelEvidence μ_prior Γ_noise Finset.univ F y ∧
    (∏ n : Fin N, sboedPredictiveDensity μ_prior Γ_noise stageTimes F y n) =
      ∫ m, (∏ k : Fin K, TauCeti.Probability.multivariateGaussianPDFReal (F k m) Γ_noise (y k))
        ∂μ_prior := by
  obtain ⟨_, hp_disj, hp_union⟩ := isStageTimePartition_iff.mp hp
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  let evSeq : Fin (N + 1) → ℝ := fun k ↦
    modelEvidence μ_prior Γ_noise (prefixStageTimes stageTimes k.val) F y
  have hstep : ∀ n : Fin N,
      modelEvidence (bayesianPosterior μ_prior Γ_noise (prefixStageTimes stageTimes n.val) F y)
        Γ_noise (stageTimes n) F y = evSeq n.succ / evSeq (Fin.castSucc n) := fun n ↦ by
    let prev := prefixStageTimes stageTimes n.val
    have hdisj : Disjoint prev (stageTimes n) := by
      dsimp only [prev]
      rw [prefixStageTimes_def, Finset.disjoint_biUnion_left]
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hp_disj (Set.mem_univ j) (Set.mem_univ n) (fun h ↦ by subst h; omega)
    have hunion : prev ∪ stageTimes n = prefixStageTimes stageTimes (n.val + 1) := by
      have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < n.val + 1) =
          insert n (Finset.univ.filter (fun j : Fin N ↦ j.val < n.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      dsimp only [prev]
      rw [prefixStageTimes_def, prefixStageTimes_def, hfilt, Finset.biUnion_insert,
        Finset.union_comm]
    have hev_prev := modelEvidence_pos μ_prior hΓ prev hF y
    have hm_prev := ((measurable_hilbertLikelihood Γ_noise prev hF y).div_const
      (modelEvidence μ_prior Γ_noise prev F y)).ennreal_ofReal
    rw [modelEvidence_def, bayesianPosterior_def,
      integral_withDensity_eq_integral_toReal_smul hm_prev
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun m ↦ (ENNReal.ofReal (hilbertLikelihood Γ_noise prev F y m /
          modelEvidence μ_prior Γ_noise prev F y)).toReal •
          hilbertLikelihood Γ_noise (stageTimes n) F y m) =
        fun m ↦ hilbertLikelihood Γ_noise (prev ∪ stageTimes n) F y m /
          modelEvidence μ_prior Γ_noise prev F y := funext fun m ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg
        (hilbertLikelihood_pos Γ_noise prev F y m).le hev_prev.le),
        hilbertLikelihood_union Γ_noise hdisj, div_mul_eq_mul_div]
    rw [hcongr, integral_div, ← modelEvidence_def, hunion]; rfl
  have hcard_sum : (∑ n : Fin N, ((stageTimes n).card : ℝ)) = (K : ℝ) := by
    exact_mod_cast hp.sum_card
  have hpi_prod : (∏ n : Fin N, (2 * Real.pi) ^ (-((stageTimes n).card * d_y : ℝ) / 2)) =
      (2 * Real.pi) ^ (-(K * d_y : ℝ) / 2) := by
    rw [← Real.rpow_sum_of_pos h2π]; congr 1
    have hsum : (∑ x : Fin N, -(((stageTimes x).card : ℝ) * (d_y : ℝ)) / 2) =
        -(∑ x : Fin N, ((stageTimes x).card : ℝ)) * ((d_y : ℝ) / 2) := by
      simp_rw [show ∀ a : ℝ, -(a * (d_y : ℝ)) / 2 = (-a) * ((d_y : ℝ) / 2) by intro a; ring]
      rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hsum, hcard_sum]; ring
  have hdet_prod : (∏ n : Fin N, Γ_noise.det ^ (-((stageTimes n).card : ℝ) / 2)) =
      Γ_noise.det ^ (-(K : ℝ) / 2) := by
    rw [← Real.rpow_sum_of_pos hΓ.det_pos]; congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hcard_sum]
  have hlast : prefixStageTimes stageTimes N = Finset.univ := by
    have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < N) = Finset.univ := by ext j; simp
    rw [prefixStageTimes_def, hfilt, hp_union]
  have hprod_ev : (∏ n : Fin N,
      modelEvidence (bayesianPosterior μ_prior Γ_noise (prefixStageTimes stageTimes n.val) F y)
        Γ_noise (stageTimes n) F y) = modelEvidence μ_prior Γ_noise Finset.univ F y := by
    simp_rw [hstep]
    rw [fin_prod_div_telescope (f := evSeq) (fun k ↦ (modelEvidence_pos μ_prior hΓ _ hF y).ne')]
    simp only [evSeq, Fin.val_last, Fin.val_zero, prefixStageTimes_zero, modelEvidence_empty,
      div_one, hlast]
  have hfirst : (∏ n : Fin N, sboedPredictiveDensity μ_prior Γ_noise stageTimes F y n) =
      (2 * Real.pi) ^ (-(K * d_y : ℝ) / 2) * Γ_noise.det ^ (-(K : ℝ) / 2) *
        modelEvidence μ_prior Γ_noise Finset.univ F y := by
    simp_rw [sboedPredictiveDensity_def]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpi_prod, hdet_prod, hprod_ev]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, modelEvidence_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun m ↦
    (gaussianNoiseDensityProd_eq_hilbertLikelihood hΓ F y m).symm)

end MdpValueQAndTrajectory

/-! ### 3. Incremental vs. Terminal D-Optimality Q-Function and Action-Gradient Equivalence -/

section IncrementalVsTerminalQFunction

private lemma mdpValueAux_incremental_eq_terminal_sub {D Y : Type*}
    [MeasurableSpace D] [MeasurableSpace Y] {d_m N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {covFn : ∀ k, ExperimentHistory D Y k → Matrix (Fin d_m) (Fin d_m) ℝ}
    (hPD : ∀ k (x : ExperimentHistory D Y k), (covFn k x).PosDef)
    (hcov_meas : Measurable fun xN : ExperimentHistory D Y N ↦
      logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y)))
    {B : ℝ} (hcov_bdd : ∀ xN : ExperimentHistory D Y N,
      |logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))| ≤ B)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k)) :
    ∀ (rem n : ℕ) (hn : n + rem = N),
      Measurable (mdpValueAux ν p (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))) π rem n hn) ∧
      (∀ x : ExperimentHistory D Y n,
        |mdpValueAux ν p (terminalStageReward (D := D) (Y := Y))
          (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))) π rem n hn x| ≤
          max B 0) ∧
      (∀ x : ExperimentHistory D Y n,
        mdpValueAux ν p (fun k x' d' y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x' d' y))
            (covFn k x')) (incrementalTerminalReward N) π rem n hn x =
          mdpValueAux ν p (terminalStageReward (D := D) (Y := Y))
            (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))) π rem n hn x -
            logDetDOpt (covFn n x) (covFn 0 (emptyHistory D Y)))
  | 0, n, hn => by
      have hn' : n = N := by omega
      subst hn'
      refine ⟨hcov_meas, fun x ↦ (hcov_bdd x).trans (le_max_left B 0),
        fun x ↦ by simp [mdpValueAux, incrementalTerminalReward_def]⟩
  | rem + 1, n, hn => by
      let B' := max B 0
      let gTermFin : ExperimentHistory D Y N → ℝ :=
        fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))
      obtain ⟨ih_meas, ih_bdd, ih_eq⟩ := mdpValueAux_incremental_eq_terminal_sub ν hp_meas hp_nn
        hp_int hp_norm hPD hcov_meas hcov_bdd hπ_meas rem (n + 1) (by omega)
      have hprod_meas : Measurable fun q : ExperimentHistory D Y n × Y ↦
          mdpValueAux ν p (terminalStageReward (D := D) (Y := Y)) gTermFin π rem (n + 1)
            (by omega) (mdpTransition q.1 (π ⟨n, by omega⟩ q.1) q.2) *
            p n q.1 (π ⟨n, by omega⟩ q.1) q.2 := by
        have hd : Measurable fun q : ExperimentHistory D Y n × Y ↦ π ⟨n, by omega⟩ q.1 :=
          (hπ_meas ⟨n, by omega⟩).comp measurable_fst
        have hx' := measurable_mdpTransition.comp
          (measurable_fst.prodMk (hd.prodMk measurable_snd))
        exact (ih_meas.comp hx').mul ((hp_meas n).comp (measurable_fst.prodMk
          (hd.prodMk measurable_snd)))
      have hV_eq : mdpValueAux ν p (terminalStageReward (D := D) (Y := Y)) gTermFin π
          (rem + 1) n hn = fun x ↦ ∫ y, mdpValueAux ν p (terminalStageReward (D := D) (Y := Y))
            gTermFin π rem (n + 1) (by omega) (mdpTransition x (π ⟨n, by omega⟩ x) y) *
            p n x (π ⟨n, by omega⟩ x) y ∂ν :=
        funext fun x ↦ by simp_rw [mdpValueAux_succ, terminalStageReward_def, zero_add]
      have hv_int : ∀ x : ExperimentHistory D Y n, Integrable (fun y ↦
          mdpValueAux ν p (terminalStageReward (D := D) (Y := Y)) gTermFin π rem (n + 1)
            (by omega) (mdpTransition x (π ⟨n, by omega⟩ x) y) *
            p n x (π ⟨n, by omega⟩ x) y) ν := fun x ↦ by
        let d := π ⟨n, by omega⟩ x
        refine ((hp_int n x d).const_mul B').mono'
          (hprod_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn n x d y)]
        exact mul_le_mul_of_nonneg_right (ih_bdd _) (hp_nn n x d y)
      refine ⟨hV_eq ▸ (hprod_meas.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable,
        fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [hV_eq]
        let d := π ⟨n, by omega⟩ x
        calc |∫ y, mdpValueAux ν p (terminalStageReward (D := D) (Y := Y)) gTermFin π rem
              (n + 1) (by omega) (mdpTransition x d y) * p n x d y ∂ν|
            ≤ ∫ y, B' * p n x d y ∂ν := by
              refine (abs_integral_le_integral_abs).trans (integral_mono (hv_int x).abs
                ((hp_int n x d).const_mul B') fun y ↦ ?_)
              rw [abs_mul, abs_of_nonneg (hp_nn n x d y)]
              exact mul_le_mul_of_nonneg_right (ih_bdd _) (hp_nn n x d y)
          _ = B' := by rw [integral_const_mul, hp_norm n x d, mul_one]
      · rw [mdpValueAux_succ, hV_eq]
        dsimp only
        let d := π ⟨n, by omega⟩ x
        let c := logDetDOpt (covFn n x) (covFn 0 (emptyHistory D Y))
        have hcongr : (fun y : Y ↦
            (logDetDOpt (covFn (n + 1) (mdpTransition x d y)) (covFn n x) +
              mdpValueAux ν p (fun k x' d' y' ↦
                logDetDOpt (covFn (k + 1) (mdpTransition x' d' y')) (covFn k x'))
                (incrementalTerminalReward N) π rem (n + 1) (by omega)
                (mdpTransition x d y)) *
              p n x d y) =
            fun y ↦ mdpValueAux ν p (terminalStageReward (D := D) (Y := Y)) gTermFin π rem
              (n + 1) (by omega) (mdpTransition x d y) * p n x d y - c * p n x d y :=
          funext fun y ↦ by
            rw [ih_eq (mdpTransition x d y)]
            have hlog : logDetDOpt (covFn (n + 1) (mdpTransition x d y)) (covFn n x) -
                logDetDOpt (covFn (n + 1) (mdpTransition x d y))
                  (covFn 0 (emptyHistory D Y)) = -c := by
              simp only [c, logDetDOpt_def]
              rw [Real.log_div (hPD n x).det_pos.ne'
                  (hPD (n + 1) (mdpTransition x d y)).det_pos.ne',
                Real.log_div (hPD 0 (emptyHistory D Y)).det_pos.ne'
                  (hPD (n + 1) (mdpTransition x d y)).det_pos.ne',
                Real.log_div (hPD 0 (emptyHistory D Y)).det_pos.ne' (hPD n x).det_pos.ne']
              ring
            linarith [congrArg (· * p n x d y) hlog]
        rw [hcongr, integral_sub (hv_int x) ((hp_int n x d).const_mul c), integral_const_mul,
          hp_norm n x d, mul_one]

/-- **Incremental vs. terminal D-optimality Q-function shift identity**: at every stage `n` and
history `x`, the incremental D-optimality Q-function equals the terminal D-optimality Q-function
minus `logDetDOpt (covFn n.val x) (covFn 0 (emptyHistory D Y))`. -/
theorem mdpQFunction_incremental_eq_terminal_sub {D Y : Type*}
    [MeasurableSpace D] [MeasurableSpace Y] {d_m N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {covFn : ∀ k, ExperimentHistory D Y k → Matrix (Fin d_m) (Fin d_m) ℝ}
    (hPD : ∀ k (x : ExperimentHistory D Y k), (covFn k x).PosDef)
    (hcov_meas : Measurable fun xN : ExperimentHistory D Y N ↦
      logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y)))
    {B : ℝ} (hcov_bdd : ∀ xN : ExperimentHistory D Y N,
      |logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))| ≤ B)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k))
    (n : Fin N) (x : ExperimentHistory D Y n.val) (d : D) :
    mdpQFunction ν p
        (fun k x' d' y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x' d' y)) (covFn k x'))
        (incrementalTerminalReward N) π n x d =
      mdpQFunction ν p (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))) π n x d -
        logDetDOpt (covFn n.val x) (covFn 0 (emptyHistory D Y)) := by
  rw [mdpQFunction_eq_mdpValueAux_override, mdpQFunction_eq_mdpValueAux_override]
  exact (mdpValueAux_incremental_eq_terminal_sub ν hp_meas hp_nn hp_int hp_norm hPD hcov_meas
    hcov_bdd (measurable_overrideStagePolicy hπ_meas n d) ((N - (n.val + 1)) + 1) n.val
    (by omega)).2.2 x

/-- **Identical action Fréchet derivatives of incremental and terminal D-optimality Q-functions**.
-/
theorem fderiv_mdpQFunction_incremental_eq_terminal {D Y : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace D] [MeasurableSpace Y]
    {d_m N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory D Y k → D → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory D Y k × D × Y ↦ p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {covFn : ∀ k, ExperimentHistory D Y k → Matrix (Fin d_m) (Fin d_m) ℝ}
    (hPD : ∀ k (x : ExperimentHistory D Y k), (covFn k x).PosDef)
    (hcov_meas : Measurable fun xN : ExperimentHistory D Y N ↦
      logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y)))
    {B : ℝ} (hcov_bdd : ∀ xN : ExperimentHistory D Y N,
      |logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))| ≤ B)
    {π : PolicySeq D Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k))
    (n : Fin N) (x : ExperimentHistory D Y n.val) (d : D) :
    fderiv ℝ (mdpQFunction ν p
        (fun k x' d' y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x' d' y)) (covFn k x'))
        (incrementalTerminalReward N) π n x) d =
      fderiv ℝ (mdpQFunction ν p (terminalStageReward (D := D) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory D Y))) π n x) d := by
  have hfun := funext (mdpQFunction_incremental_eq_terminal_sub ν hp_meas hp_nn hp_int hp_norm
    hPD hcov_meas hcov_bdd hπ_meas n x)
  rw [hfun, fderiv_sub_const]

/-- **Identical Euclidean coordinate action gradients of incremental and terminal D-optimality
Q-functions** ($\nabla_{\mathbf{d}_n} Q_{n, \mathrm{inc}}^\pi = \nabla_{\mathbf{d}_n}
Q_{n, \mathrm{term}}^\pi$). -/
theorem coordGrad_mdpQFunction_incremental_eq_terminal {Y : Type*} [MeasurableSpace Y]
    {d_d d_m N : ℕ} (ν : Measure Y) [SigmaFinite ν]
    {p : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → (Fin d_d → ℝ) → Y → ℝ}
    (hp_meas : ∀ k, Measurable fun q : ExperimentHistory (Fin d_d → ℝ) Y k × (Fin d_d → ℝ) × Y ↦
      p k q.1 q.2.1 q.2.2)
    (hp_nn : ∀ k x d y, 0 ≤ p k x d y) (hp_int : ∀ k x d, Integrable (p k x d) ν)
    (hp_norm : ∀ k x d, ∫ y, p k x d y ∂ν = 1)
    {covFn : ∀ k, ExperimentHistory (Fin d_d → ℝ) Y k → Matrix (Fin d_m) (Fin d_m) ℝ}
    (hPD : ∀ k (x : ExperimentHistory (Fin d_d → ℝ) Y k), (covFn k x).PosDef)
    (hcov_meas : Measurable fun xN : ExperimentHistory (Fin d_d → ℝ) Y N ↦
      logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y)))
    {B : ℝ} (hcov_bdd : ∀ xN : ExperimentHistory (Fin d_d → ℝ) Y N,
      |logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y))| ≤ B)
    {π : PolicySeq (Fin d_d → ℝ) Y N} (hπ_meas : ∀ k : Fin N, Measurable (π k))
    (n : Fin N) (x : ExperimentHistory (Fin d_d → ℝ) Y n.val) (d : Fin d_d → ℝ) :
    coordGrad (mdpQFunction ν p
        (fun k x' d' y ↦ logDetDOpt (covFn (k + 1) (mdpTransition x' d' y)) (covFn k x'))
        (incrementalTerminalReward N) π n x) d =
      coordGrad (mdpQFunction ν p (terminalStageReward (D := Fin d_d → ℝ) (Y := Y))
        (fun xN ↦ logDetDOpt (covFn N xN) (covFn 0 (emptyHistory (Fin d_d → ℝ) Y))) π n x) d := by
  ext j
  rw [coordGrad_apply, coordGrad_apply,
    fderiv_mdpQFunction_incremental_eq_terminal ν hp_meas hp_nn hp_int hp_norm hPD hcov_meas
      hcov_bdd hπ_meas n x d]

end IncrementalVsTerminalQFunction

end Papers.arxiv_2601_05868
