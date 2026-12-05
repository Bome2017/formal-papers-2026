module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bemporad, T. Tatarenko, "Learning
   Approximate Solutions to Multiparametric Generalized Nash Equilibrium Problems",
   arXiv:2605.28757, https://arxiv.org/abs/2605.28757. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_28757.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Surrogate Value-Function Learning, Constraint Relaxation, and Single-Agent Reduction

This module formalizes under standard Lean axioms the bilevel-free Nikaido–Isoda (NI) learning
formulation for multiparametric generalized Nash equilibrium problems (GNEPs), the worst-case and
smooth log-sum-exp constraint penalties, post-training Euclidean projection and closed-form box
clipping, and the reduction to standard single-agent multiparametric programming and decoupled
multi-agent optimization.

## Mathematical overview

Direct empirical minimization of the Nikaido–Isoda gap function over a parametric family of
candidate equilibrium mappings $\hat{x}(p, \theta_2)$ subject to shared coupling constraints at
sampled parameters $p_1, \dots, p_M$ yields a constrained bilevel optimization problem because each
agent's optimal best-response value $\bar{J}_i(\hat{x}_{-i}(p_k, \theta_2), p_k)$ is an infimum
over unilateral deviations. Following the paper's two-stage surrogate architecture:

1. From best-response training samples $(x_k, p_k, \bar{J}_k)$ (`TrainingSample`,
   `ParametricGNEP.IsWellPosedSample`), each agent fits a value-function surrogate
   $\hat{J}_i(x_{-i}, p, \theta_{1i})$ via regularized least squares (`valueLearningObjective`,
   `elasticNetReg`) and substitutes $\hat{J}_i$ into the individual NI gap terms to obtain
   bilevel-free approximate NI residuals (`ParametricGNEP.approxNITerm`).
2. Joint feasibility across all $M$ training parameters is reformulated as vanishing of the
   worst-case sample constraint violation $V(\theta_2)$ (`ParametricGNEP.maxConstraintViolation`)
   and relaxed via the smooth log-sum-exp penalty $\ell^{\,c}_{\beta, \gamma}(\theta_2)$
   (`ParametricGNEP.smoothConstraintPenalty`), yielding the unconstrained training objective
   (`ParametricGNEP.gneLearningObjective`) with linear, positive-part, or smooth-max NI losses
   (`niLossSum`, `niLossPosPart`, `niLossSoftMax`).
3. At prediction time, constraint satisfaction can be enforced by Euclidean least-distance
   projection onto $X(p)$ (`ParametricGNEP.IsProjectedPrediction`), which admits an exact unique
   closed-form coordinatewise clipping formula on hyper-boxes (`boxClip`).
4. When $N = 1$, GNEs coincide with constrained global minimizers of the single-agent objective, and
   the exact NI learning objective differs from the value-function-free multiparametric objective
   (`ParametricGNEP.singleAgentLearningObjective`) by a $\theta_2$-independent constant, so both
   share identical global minimizers. More generally, $N$-agent games with decoupled costs and
   product feasible sets split into $N$ independent parametric optimization problems.

## Main declarations

- `Papers.arxiv_2605_28757.TrainingSample`,
  `Papers.arxiv_2605_28757.ParametricGNEP.IsWellPosedSample`,
  `Papers.arxiv_2605_28757.ParametricGNEP.not_isWellPosedSample_of_agentFeasibleSet_empty`,
  `Papers.arxiv_2605_28757.ParametricGNEP.IsConsistentSampleFamily`: best-response dataset
  samples and slice-nonempty well-posedness conditions.
- `Papers.arxiv_2605_28757.ParametricGNEP.niTerm`,
  `Papers.arxiv_2605_28757.ParametricGNEP.niDirectObjective`,
  `Papers.arxiv_2605_28757.ParametricGNEP.niDirectObjective_nonneg`,
  `Papers.arxiv_2605_28757.ParametricGNEP.niDirectObjective_eq_zero_iff_forall_isGNE`: exact NI
  residual vector, empirical NI objective, non-negativity, and zero-loss GNE equivalence.
- `Papers.arxiv_2605_28757.elasticNetReg`,
  `Papers.arxiv_2605_28757.valueLearningObjective`,
  `Papers.arxiv_2605_28757.ParametricGNEP.approxNITerm`,
  `Papers.arxiv_2605_28757.ParametricGNEP.abs_approxNITerm_sub_niTerm`: elastic-net regularizer,
  value-function regression objective, surrogate NI residual vector, and surrogate error identity.
- `Papers.arxiv_2605_28757.ParametricGNEP.maxConstraintViolation`,
  `Papers.arxiv_2605_28757.ParametricGNEP.maxConstraintViolation_eq_zero_iff`,
  `Papers.arxiv_2605_28757.ParametricGNEP.smoothConstraintPenalty`,
  `Papers.arxiv_2605_28757.ParametricGNEP.smoothConstraintPenalty_bounds`,
  `Papers.arxiv_2605_28757.ParametricGNEP.tendsto_smoothConstraintPenalty_atTop`: worst-case
  violation equivalence, non-asymptotic sandwich bounds, and sharp $\gamma \to +\infty$ limit.
- `Papers.arxiv_2605_28757.ParametricGNEP.gneLearningObjective`,
  `Papers.arxiv_2605_28757.niLossSum`, `Papers.arxiv_2605_28757.niLossPosPart`,
  `Papers.arxiv_2605_28757.niLossSoftMax`,
  `Papers.arxiv_2605_28757.niLossSoftMax_sub_niLossPosPart_le`,
  `Papers.arxiv_2605_28757.tendsto_niLossSoftMax_nhdsWithin_zero`: unconstrained GNE learning
  objective, NI loss variants, uniform $N \sqrt{\varepsilon} / 2$ smoothing bound, and
  $\varepsilon \to 0^+$ convergence.
- `Papers.arxiv_2605_28757.ParametricGNEP.IsProjectedPrediction`,
  `Papers.arxiv_2605_28757.boxClip`,
  `Papers.arxiv_2605_28757.boxClip_unique_minimizer`: post-training Euclidean projection and
  unique closed-form hyper-box clipping.
- `Papers.arxiv_2605_28757.ParametricGNEP.isGNE_singleAgent_iff_isMinOn`,
  `Papers.arxiv_2605_28757.ParametricGNEP.singleAgentNITerm`,
  `Papers.arxiv_2605_28757.ParametricGNEP.singleAgentLearningObjective`,
  `Papers.arxiv_2605_28757.ParametricGNEP.gneLearningObjective_eq_singleAgent_sub_const`,
  `Papers.arxiv_2605_28757.ParametricGNEP.isMinOn_gneLearningObjective_iff_singleAgent`,
  `Papers.arxiv_2605_28757.ParametricGNEP.isGNE_decoupled_iff`: single-agent multiparametric
  programming reduction and decoupled $N$-agent equivalence.

## Source correspondence

Anchored to `main.tex` (arXiv:2605.28757):
- Section 3.1 (`\label{eq:dataset}`, lines 213–231): `TrainingSample`,
  `ParametricGNEP.IsWellPosedSample`, `ParametricGNEP.IsConsistentSampleFamily`.
- Section 3.2 (`\label{eq:NI-based-learning}`, lines 232–267):
  `ParametricGNEP.niTerm`, `ParametricGNEP.niDirectObjective`, `elasticNetReg`,
  `valueLearningObjective`, `ParametricGNEP.approxNITerm`.
- Section 3.3 (`\label{eq:max-constraint}`, lines 268–336):
  `ParametricGNEP.maxConstraintViolation`, `ParametricGNEP.smoothConstraintPenalty`,
  `ParametricGNEP.gneLearningObjective`, `niLossSum`, `niLossPosPart`, `niLossSoftMax`,
  `ParametricGNEP.IsProjectedPrediction`, `boxClip`.
- Section 5 (`\label{sec:single-agent}`, lines
  414–445): `ParametricGNEP.isGNE_singleAgent_iff_isMinOn`, `ParametricGNEP.singleAgentNITerm`,
  `ParametricGNEP.singleAgentLearningObjective`,
  `ParametricGNEP.gneLearningObjective_eq_singleAgent_sub_const`,
  `ParametricGNEP.isMinOn_gneLearningObjective_iff_singleAgent`,
  `ParametricGNEP.isGNE_decoupled_iff`.

## Formalization Notes

- In Section 3.3 (line 288 of `main.tex`, arXiv:2605.28757), the
  prose remark immediately following `\label{eq:smooth-max}` states that as $\gamma \to \infty$,
  the smooth penalty $\ell^{\,c}_{\beta, \gamma}(\theta_2) = \frac{\beta}{\gamma} \log(\dots)$
  converges to the left-hand side $V(\theta_2)$ of `\label{eq:max-constraint}`. Because
  $\ell^{\,c}_{\beta, \gamma}(\theta_2)$ carries the leading weight factor $\beta > 0$, its actual
  limit as $\gamma \to +\infty$ is $\beta \cdot V(\theta_2)$ rather than $V(\theta_2)$ whenever
  $\beta \neq 1$ and $V(\theta_2) > 0$ (in particular in the paper's standing regime $\beta \gg 1$,
  such as $\beta = 100$ in Section 6.1). We prove the sharp weighted limit
  $\lim_{\gamma \to +\infty} \ell^{\,c}_{\beta, \gamma}(\theta_2) = \beta \cdot V(\theta_2)$ in
  `ParametricGNEP.tendsto_smoothConstraintPenalty_atTop` (along with the rescaled limit
  $\ell^{\,c}_{\beta, \gamma}(\theta_2) / \beta \to V(\theta_2)$ and the feasible-point case
  $V(\theta_2) = 0$), and provide a concrete counterexample with $\beta = 100$ in
  `not_tendsto_smoothConstraintPenalty_unweighted`.
-/

@[expose] public section

namespace Papers.arxiv_2605_28757

/-! ### Finite Maximum Fold Helpers -/

private theorem fold_max_le_iff {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) (c : ℝ) :
    s.fold max b f ≤ c ↔ b ≤ c ∧ ∀ a ∈ s, f a ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons, max_le_iff, ih]
    simp only [Finset.mem_cons, forall_eq_or_imp]
    tauto

private theorem fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f :=
  ((fold_max_le_iff s 0 f (s.fold max 0 f)).mp le_rfl).1

private theorem le_fold_max_zero {α : Type*} {s : Finset α} (f : α → ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max (0 : ℝ) f :=
  ((fold_max_le_iff s 0 f (s.fold max 0 f)).mp le_rfl).2 a ha

private theorem fold_max_zero_eq_zero_iff {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    s.fold max (0 : ℝ) f = 0 ↔ ∀ a ∈ s, f a = 0 := by
  constructor
  · intro h0 a ha
    have h := le_fold_max_zero f ha
    rw [h0] at h
    exact le_antisymm h (hf a ha)
  · intro h0
    refine le_antisymm ?_ (fold_max_zero_nonneg s f)
    rw [fold_max_le_iff]
    exact ⟨le_rfl, fun a ha ↦ (h0 a ha).le⟩

private theorem exists_mem_eq_fold_max_zero {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    ∃ a ∈ s, f a = s.fold max (0 : ℝ) f := by
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons a s ha ih =>
    rw [Finset.fold_cons]
    by_cases hs' : s.Nonempty
    · rcases ih hs' (fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)) with ⟨x, hx, hfx⟩
      rcases max_choice (f a) (s.fold max 0 f) with hmax | hmax
      · exact ⟨a, Finset.mem_cons_self a s, hmax.symm⟩
      · exact ⟨x, Finset.mem_cons_of_mem hx, hfx.trans hmax.symm⟩
    · have hs0 : s.fold max (0 : ℝ) f = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp hs', Finset.fold_empty]
      rw [hs0, max_eq_left (hf a (Finset.mem_cons_self a _))]
      exact ⟨a, Finset.mem_cons_self a _, rfl⟩

/-! ### Training Samples, Surrogate Models, and Bilevel-Free NI Reformulation -/

/-- A best-response training sample $(x_k, p_k, \bar{J}_k)$ consisting of a joint decision vector
$x_k \in \prod_i \mathbb{R}^{n_i}$, a parameter vector $p_k \in \mathbb{R}^{n_p}$, and the vector
$\bar{J}_k \in \mathbb{R}^N$ recording each agent's optimal best-response cost. -/
@[ext]
structure TrainingSample {N : ℕ} (n : Fin N → ℕ) (nP : ℕ) where
  /-- Sampled joint decision vector $x_k$. -/
  decision : JointSpace n
  /-- Sampled parameter vector $p_k$. -/
  param : ParamSpace nP
  /-- Vector $\bar{J}_k \in \mathbb{R}^N$ of agents' optimal best-response values. -/
  bestValue : EuclideanSpace ℝ (Fin N)

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- A training sample $s = (x_k, p_k, \bar{J}_k)$ is well-posed for `G` if $X(p_k)$ is nonempty,
every agent's unilateral feasible slice at $(x_{-i, k}, p_k)$ is nonempty, every agent's
unilateral cost slice at $(x_{-i, k}, p_k)$ is bounded below, and $\bar{J}_{k, i}$ equals agent
$i$'s optimal value function $\bar{J}_i(x_{-i, k}, p_k)$. -/
def IsWellPosedSample (G : ParametricGNEP N n nP nG nH) (s : TrainingSample n nP) : Prop :=
  (G.feasibleSet s.param).Nonempty ∧
    (∀ i, (G.agentFeasibleSet i (opponentProfile s.decision i) s.param).Nonempty) ∧
    (∀ i, BddBelow
      ((fun xi ↦ G.cost i (combineProfile xi (opponentProfile s.decision i)) s.param) ''
        G.agentFeasibleSet i (opponentProfile s.decision i) s.param)) ∧
    (∀ i, s.bestValue i = G.valueFunction i (opponentProfile s.decision i) s.param)

/-- Definitional unfolding of `IsWellPosedSample`. -/
theorem isWellPosedSample_def (G : ParametricGNEP N n nP nG nH) (s : TrainingSample n nP) :
    G.IsWellPosedSample s =
      ((G.feasibleSet s.param).Nonempty ∧
        (∀ i, (G.agentFeasibleSet i (opponentProfile s.decision i) s.param).Nonempty) ∧
        (∀ i, BddBelow
          ((fun xi ↦ G.cost i (combineProfile xi (opponentProfile s.decision i)) s.param) ''
            G.agentFeasibleSet i (opponentProfile s.decision i) s.param)) ∧
        (∀ i, s.bestValue i = G.valueFunction i (opponentProfile s.decision i) s.param)) := rfl

/-- Logical characterization of `IsWellPosedSample`. -/
@[simp, grind =]
theorem isWellPosedSample_iff (G : ParametricGNEP N n nP nG nH) {s : TrainingSample n nP} :
    G.IsWellPosedSample s ↔
      (G.feasibleSet s.param).Nonempty ∧
        (∀ i, (G.agentFeasibleSet i (opponentProfile s.decision i) s.param).Nonempty) ∧
        (∀ i, BddBelow
          ((fun xi ↦ G.cost i (combineProfile xi (opponentProfile s.decision i)) s.param) ''
            G.agentFeasibleSet i (opponentProfile s.decision i) s.param)) ∧
        (∀ i, s.bestValue i = G.valueFunction i (opponentProfile s.decision i) s.param) :=
  Iff.rfl

/-- Any sample constructed from a feasible decision $x_k \in X(p_k)$ and attained best responses
$\bar{x}_i$ at $(x_{-i, k}, p_k)$ is a well-posed training sample. -/
theorem isWellPosedSample_of_feasible_of_isBestResponse (G : ParametricGNEP N n nP nG nH)
    {s : TrainingSample n nP} (hFeas : s.decision ∈ G.feasibleSet s.param)
    {xBar : ∀ i, AgentSpace n i}
    (hBR : ∀ i, G.IsBestResponse i (opponentProfile s.decision i) s.param (xBar i))
    (hVal : ∀ i,
      s.bestValue i = G.cost i (combineProfile (xBar i) (opponentProfile s.decision i)) s.param) :
    G.IsWellPosedSample s := by
  refine ⟨⟨s.decision, hFeas⟩, fun i ↦ ⟨s.decision i, G.mem_agentFeasibleSet_self hFeas i⟩,
    fun i ↦ G.bddBelow_cost_image_of_isBestResponse (hBR i), fun i ↦ ?_⟩
  rw [hVal i, G.valueFunction_eq_of_isBestResponse (hBR i)]

/-- Any sample whose opponent profile leaves some agent's unilateral feasible slice empty cannot
satisfy `IsWellPosedSample`, ruling out vacuous `sInf ∅ = 0` value-function evaluations. -/
theorem not_isWellPosedSample_of_agentFeasibleSet_empty (G : ParametricGNEP N n nP nG nH)
    {s : TrainingSample n nP} (i : Fin N)
    (hEmpty : G.agentFeasibleSet i (opponentProfile s.decision i) s.param = ∅) :
    ¬ G.IsWellPosedSample s :=
  fun hWP ↦ Set.not_nonempty_empty (hEmpty ▸ hWP.2.1 i)

/-- An indexed family of $M$ training samples is consistent with `G` if every sample is
well-posed. -/
def IsConsistentSampleFamily {M : ℕ} (G : ParametricGNEP N n nP nG nH)
    (samples : Fin M → TrainingSample n nP) : Prop :=
  ∀ k, G.IsWellPosedSample (samples k)

/-- Definitional unfolding of `IsConsistentSampleFamily`. -/
theorem isConsistentSampleFamily_def {M : ℕ} (G : ParametricGNEP N n nP nG nH)
    (samples : Fin M → TrainingSample n nP) :
    G.IsConsistentSampleFamily samples = ∀ k, G.IsWellPosedSample (samples k) := rfl

/-- Logical characterization of `IsConsistentSampleFamily`. -/
@[simp, grind =]
theorem isConsistentSampleFamily_iff {M : ℕ} (G : ParametricGNEP N n nP nG nH)
    {samples : Fin M → TrainingSample n nP} :
    G.IsConsistentSampleFamily samples ↔ ∀ k, G.IsWellPosedSample (samples k) := Iff.rfl

/-- Vector $\nu(p, \theta_2) \in \mathbb{R}^N$ collecting each agent's exact Nikaido–Isoda gap term
$\nu_i(p, \theta_2) = J_i(\hat{x}(p, \theta_2), p) - \bar{J}_i(\hat{x}_{-i}(p, \theta_2), p)$. -/
noncomputable def niTerm {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    G.cost i (xHat p θ₂) p - G.valueFunction i (opponentProfile (xHat p θ₂) i) p

/-- Definitional unfolding of `niTerm`. -/
theorem niTerm_def {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) :
    G.niTerm xHat p θ₂ =
      WithLp.toLp 2 (fun i ↦
        G.cost i (xHat p θ₂) p - G.valueFunction i (opponentProfile (xHat p θ₂) i) p) := rfl

/-- Coordinate evaluation of `niTerm` at agent $i$. -/
@[simp, grind =]
theorem niTerm_apply {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) (i : Fin N) :
    G.niTerm xHat p θ₂ i =
      G.cost i (xHat p θ₂) p - G.valueFunction i (opponentProfile (xHat p θ₂) i) p := rfl

/-- Non-negativity of agent $i$'s coordinate of `niTerm` when `xHat p θ₂` is jointly feasible and
agent $i$'s unilateral cost slice is bounded below. -/
theorem niTerm_nonneg {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    {xHat : ParamSpace nP → Θ₂ → JointSpace n} {p : ParamSpace nP} {θ₂ : Θ₂} {i : Fin N}
    (hx : xHat p θ₂ ∈ G.feasibleSet p)
    (hbdd : BddBelow ((fun yi ↦ G.cost i (combineProfile yi (opponentProfile (xHat p θ₂) i)) p) ''
      G.agentFeasibleSet i (opponentProfile (xHat p θ₂) i) p)) :
    0 ≤ G.niTerm xHat p θ₂ i := by
  rw [niTerm_apply, ← G.agentNIGap_def]
  exact G.agentNIGap_nonneg hx hbdd

/-- Summing `G.niTerm xHat p θ₂` across all agents recovers `G.nikaidoIsodaGap (xHat p θ₂) p`. -/
theorem sum_niTerm_eq_nikaidoIsodaGap {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) :
    ∑ i : Fin N, G.niTerm xHat p θ₂ i = G.nikaidoIsodaGap (xHat p θ₂) p := by
  rw [G.nikaidoIsodaGap_def]
  rfl

/-- Direct empirical Nikaido–Isoda learning objective
$\frac{1}{M} \sum_{k=1}^M \sum_{i=1}^N \nu_i(p_k, \theta_2)$ over $M$ parameter samples. -/
noncomputable def niDirectObjective {M : ℕ} {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (pSample : Fin M → ParamSpace nP) (xHat : ParamSpace nP → Θ₂ → JointSpace n) (θ₂ : Θ₂) : ℝ :=
  (1 / (M : ℝ)) * ∑ k : Fin M, ∑ i : Fin N, G.niTerm xHat (pSample k) θ₂ i

/-- Definitional unfolding of `niDirectObjective`. -/
theorem niDirectObjective_def {M : ℕ} {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (pSample : Fin M → ParamSpace nP) (xHat : ParamSpace nP → Θ₂ → JointSpace n) (θ₂ : Θ₂) :
    G.niDirectObjective pSample xHat θ₂ =
      (1 / (M : ℝ)) * ∑ k : Fin M, ∑ i : Fin N, G.niTerm xHat (pSample k) θ₂ i := rfl

/-- Expresses `niDirectObjective` as the empirical mean of `nikaidoIsodaGap`. -/
theorem niDirectObjective_eq_avg_nikaidoIsodaGap {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (θ₂ : Θ₂) :
    G.niDirectObjective pSample xHat θ₂ =
      (1 / (M : ℝ)) * ∑ k : Fin M, G.nikaidoIsodaGap (xHat (pSample k) θ₂) (pSample k) := by
  simp_rw [niDirectObjective_def, G.sum_niTerm_eq_nikaidoIsodaGap]

/-- Non-negativity of `niDirectObjective` for $M > 0$ under samplewise feasibility and boundedness
below of unilateral cost slices. -/
theorem niDirectObjective_nonneg {M : ℕ} {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    {pSample : Fin M → ParamSpace nP} {xHat : ParamSpace nP → Θ₂ → JointSpace n} {θ₂ : Θ₂}
    (hM : 0 < M) (hFeas : ∀ k, xHat (pSample k) θ₂ ∈ G.feasibleSet (pSample k))
    (hbdd : ∀ k i, BddBelow ((fun yi ↦
        G.cost i (combineProfile yi (opponentProfile (xHat (pSample k) θ₂) i)) (pSample k)) ''
      G.agentFeasibleSet i (opponentProfile (xHat (pSample k) θ₂) i) (pSample k))) :
    0 ≤ G.niDirectObjective pSample xHat θ₂ := by
  rw [G.niDirectObjective_eq_avg_nikaidoIsodaGap]
  refine mul_nonneg (one_div_pos.mpr (Nat.cast_pos.mpr hM)).le ?_
  exact Finset.sum_nonneg fun k _ ↦ G.nikaidoIsodaGap_nonneg (hFeas k) (hbdd k)

/-- Exact zero-objective characterization of `niDirectObjective`: for $M > 0$ under samplewise
feasibility and boundedness below of unilateral cost slices, `niDirectObjective` vanishes if and
only if $\hat{x}(p_k, \theta_2)$ is a GNE at every sampled parameter $p_k$. -/
theorem niDirectObjective_eq_zero_iff_forall_isGNE {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) {pSample : Fin M → ParamSpace nP}
    {xHat : ParamSpace nP → Θ₂ → JointSpace n} {θ₂ : Θ₂} (hM : 0 < M)
    (hFeas : ∀ k, xHat (pSample k) θ₂ ∈ G.feasibleSet (pSample k))
    (hbdd : ∀ k i, BddBelow ((fun yi ↦
        G.cost i (combineProfile yi (opponentProfile (xHat (pSample k) θ₂) i)) (pSample k)) ''
      G.agentFeasibleSet i (opponentProfile (xHat (pSample k) θ₂) i) (pSample k))) :
    G.niDirectObjective pSample xHat θ₂ = 0 ↔
      ∀ k, G.IsGNE (pSample k) (xHat (pSample k) θ₂) := by
  rw [G.niDirectObjective_eq_avg_nikaidoIsodaGap]
  have hM_ne : (1 / (M : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hM.ne')
  rw [mul_eq_zero, or_iff_right hM_ne, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ G.nikaidoIsodaGap_nonneg (hFeas k) (hbdd k))]
  constructor
  · intro hZero k
    exact G.isGNE_of_feasible_of_nikaidoIsodaGap_eq_zero (hFeas k) (hbdd k)
      (hZero k (Finset.mem_univ k))
  · intro hGNE k _
    exact (hGNE k).nikaidoIsodaGap_eq_zero

/-- Vector $\hat{\nu}(p, \theta_2) \in \mathbb{R}^N$ of approximate Nikaido–Isoda gap values
$\hat{\nu}_i(p, \theta_2) = J_i(\hat{x}(p, \theta_2), p) - \hat{J}_i(\hat{x}_{-i}(p, \theta_2), p)$
obtained by substituting value-function surrogates $\hat{J}_i$ for $\bar{J}_i$. -/
def approxNITerm {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (jHat : ∀ i, OpponentSpace n i → ParamSpace nP → ℝ)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦
    G.cost i (xHat p θ₂) p - jHat i (opponentProfile (xHat p θ₂) i) p

/-- Definitional unfolding of `approxNITerm`. -/
theorem approxNITerm_def {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (jHat : ∀ i, OpponentSpace n i → ParamSpace nP → ℝ)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) :
    G.approxNITerm jHat xHat p θ₂ =
      WithLp.toLp 2 (fun i ↦
        G.cost i (xHat p θ₂) p - jHat i (opponentProfile (xHat p θ₂) i) p) := rfl

/-- Coordinate evaluation of `approxNITerm` at agent $i$. -/
@[simp, grind =]
theorem approxNITerm_apply {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (jHat : ∀ i, OpponentSpace n i → ParamSpace nP → ℝ)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) (i : Fin N) :
    G.approxNITerm jHat xHat p θ₂ i =
      G.cost i (xHat p θ₂) p - jHat i (opponentProfile (xHat p θ₂) i) p := rfl

/-- Substituting `G.valueFunction` into `approxNITerm` recovers `G.niTerm` identically. -/
@[simp, grind =]
theorem approxNITerm_valueFunction {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) :
    G.approxNITerm G.valueFunction xHat p θ₂ = G.niTerm xHat p θ₂ := rfl

/-- Pointwise agreement of `approxNITerm` and `niTerm` whenever `jHat` matches `G.valueFunction`
along `opponentProfile (xHat p θ₂)`. -/
theorem approxNITerm_eq_niTerm_of_eq_valueFunction {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    {jHat : ∀ i, OpponentSpace n i → ParamSpace nP → ℝ}
    {xHat : ParamSpace nP → Θ₂ → JointSpace n} {p : ParamSpace nP} {θ₂ : Θ₂}
    (hj : ∀ i, jHat i (opponentProfile (xHat p θ₂) i) p =
      G.valueFunction i (opponentProfile (xHat p θ₂) i) p) :
    G.approxNITerm jHat xHat p θ₂ = G.niTerm xHat p θ₂ := by
  ext i
  simp [hj i]

/-- Exact coordinatewise perturbation identity between `approxNITerm` and `niTerm`:
$|\hat{\nu}_i(p, \theta_2) - \nu_i(p, \theta_2)| =
|\hat{J}_i(\hat{x}_{-i}(p, \theta_2), p) - \bar{J}_i(\hat{x}_{-i}(p, \theta_2), p)|$. -/
theorem abs_approxNITerm_sub_niTerm {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (jHat : ∀ i, OpponentSpace n i → ParamSpace nP → ℝ)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) (i : Fin N) :
    |G.approxNITerm jHat xHat p θ₂ i - G.niTerm xHat p θ₂ i| =
      |jHat i (opponentProfile (xHat p θ₂) i) p -
        G.valueFunction i (opponentProfile (xHat p θ₂) i) p| := by
  have hSub : G.approxNITerm jHat xHat p θ₂ i - G.niTerm xHat p θ₂ i =
      G.valueFunction i (opponentProfile (xHat p θ₂) i) p -
        jHat i (opponentProfile (xHat p θ₂) i) p := by
    simp only [approxNITerm_apply, niTerm_apply]
    ring
  rw [hSub, abs_sub_comm]

/-- Aggregate perturbation bound between summed surrogate NI residuals and `nikaidoIsodaGap`. -/
theorem abs_sum_approxNITerm_sub_nikaidoIsodaGap_le {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (jHat : ∀ i, OpponentSpace n i → ParamSpace nP → ℝ)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) :
    |(∑ i : Fin N, G.approxNITerm jHat xHat p θ₂ i) - G.nikaidoIsodaGap (xHat p θ₂) p| ≤
      ∑ i : Fin N,
        |jHat i (opponentProfile (xHat p θ₂) i) p -
          G.valueFunction i (opponentProfile (xHat p θ₂) i) p| := by
  rw [← G.sum_niTerm_eq_nikaidoIsodaGap xHat p θ₂, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  exact G.abs_approxNITerm_sub_niTerm jHat xHat p θ₂ i

end ParametricGNEP

/-- Elastic-net parameter regularizer
$r(\theta) = \rho \|\theta\|_2^2 + \tau \sum_{r} |\theta_r|$ on $\mathbb{R}^d$. -/
noncomputable def elasticNetReg {d : ℕ} (ρ τ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ * ‖θ‖ ^ 2 + τ * ∑ r : Fin d, |θ r|

/-- Definitional unfolding of `elasticNetReg`. -/
theorem elasticNetReg_def {d : ℕ} (ρ τ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    elasticNetReg ρ τ θ = ρ * ‖θ‖ ^ 2 + τ * ∑ r : Fin d, |θ r| := rfl

@[simp, grind =]
theorem elasticNetReg_zero {d : ℕ} (ρ τ : ℝ) :
    elasticNetReg ρ τ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [elasticNetReg]

/-- Non-negativity of `elasticNetReg` for $\rho, \tau \ge 0$. -/
theorem elasticNetReg_nonneg {d : ℕ} {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ elasticNetReg ρ τ θ := by
  rw [elasticNetReg_def]
  exact add_nonneg (mul_nonneg hρ (sq_nonneg _))
    (mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- With $\rho > 0$ and $\tau \ge 0$, `elasticNetReg ρ τ θ` vanishes iff $\theta = 0$. -/
theorem elasticNetReg_eq_zero_iff_of_pos {d : ℕ} {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    {θ : EuclideanSpace ℝ (Fin d)} :
    elasticNetReg ρ τ θ = 0 ↔ θ = 0 := by
  constructor
  · intro h
    rw [elasticNetReg_def] at h
    have h2 : 0 ≤ τ * ∑ r : Fin d, |θ r| :=
      mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hsq_nonneg : 0 ≤ ‖θ‖ ^ 2 := sq_nonneg _
    have hsq_zero : ‖θ‖ ^ 2 = 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  · rintro rfl
    exact elasticNetReg_zero ρ τ

/-- Regularized empirical least-squares objective
$\frac{1}{M} \sum_{k=1}^M (\hat{J}_i(x_{-i, k}, p_k, \theta_{1i}) - \bar{J}_{k, i})^2 +
r_{1i}(\theta_{1i})$ for fitting agent $i$'s value-function surrogate $\hat{J}_i$. -/
noncomputable def valueLearningObjective {M N nP d : ℕ} {n : Fin N → ℕ}
    (samples : Fin M → TrainingSample n nP) (i : Fin N)
    (jHat : OpponentSpace n i → ParamSpace nP → EuclideanSpace ℝ (Fin d) → ℝ)
    (r1 : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (M : ℝ)) *
      ∑ k : Fin M,
        (jHat (opponentProfile (samples k).decision i) (samples k).param θ₁ -
          (samples k).bestValue i) ^ 2 +
    r1 θ₁

/-- Definitional unfolding of `valueLearningObjective`. -/
theorem valueLearningObjective_def {M N nP d : ℕ} {n : Fin N → ℕ}
    (samples : Fin M → TrainingSample n nP) (i : Fin N)
    (jHat : OpponentSpace n i → ParamSpace nP → EuclideanSpace ℝ (Fin d) → ℝ)
    (r1 : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) :
    valueLearningObjective samples i jHat r1 θ₁ =
      (1 / (M : ℝ)) *
          ∑ k : Fin M,
            (jHat (opponentProfile (samples k).decision i) (samples k).param θ₁ -
              (samples k).bestValue i) ^ 2 +
        r1 θ₁ := rfl

/-- Non-negativity of `valueLearningObjective` whenever `0 ≤ r1 θ₁`. -/
theorem valueLearningObjective_nonneg {M N nP d : ℕ} {n : Fin N → ℕ}
    (samples : Fin M → TrainingSample n nP) (i : Fin N)
    (jHat : OpponentSpace n i → ParamSpace nP → EuclideanSpace ℝ (Fin d) → ℝ)
    {r1 : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} (hr1 : 0 ≤ r1 θ₁) :
    0 ≤ valueLearningObjective samples i jHat r1 θ₁ := by
  rw [valueLearningObjective_def]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hr1

/-- On a consistent training dataset, any parameter $\theta_1$ whose surrogate $\hat{J}_i$ matches
`G.valueFunction i` on the samples reduces `valueLearningObjective` to `r1 θ₁`. -/
theorem valueLearningObjective_eq_reg_of_consistent {M N nP nG nH d : ℕ} {n : Fin N → ℕ}
    (G : ParametricGNEP N n nP nG nH) {samples : Fin M → TrainingSample n nP}
    (hCons : G.IsConsistentSampleFamily samples) (i : Fin N)
    (jHat : OpponentSpace n i → ParamSpace nP → EuclideanSpace ℝ (Fin d) → ℝ)
    (r1 : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (hExact : ∀ k,
      jHat (opponentProfile (samples k).decision i) (samples k).param θ₁ =
        G.valueFunction i (opponentProfile (samples k).decision i) (samples k).param) :
    valueLearningObjective samples i jHat r1 θ₁ = r1 θ₁ := by
  rw [valueLearningObjective_def]
  have hsum : ∑ k : Fin M,
      (jHat (opponentProfile (samples k).decision i) (samples k).param θ₁ -
        (samples k).bestValue i) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hExact k, (hCons k).2.2.2 i, sub_self, sq, mul_zero]
  rw [hsum, mul_zero, zero_add]

/-! ### Max-Constraint Reformulation, Smooth Log-Sum-Exp Penalty, and Limit Analysis -/

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- Worst-case constraint violation across all $M$ training parameter samples:
$\max_{k} \max(\max_j \max(g_j(\hat{x}(p_k, \theta_2), p_k), 0),
\max_t |h_t(\hat{x}(p_k, \theta_2), p_k)|)$. -/
def maxConstraintViolation {M : ℕ} {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (pSample : Fin M → ParamSpace nP) (xHat : ParamSpace nP → Θ₂ → JointSpace n)
    (θ₂ : Θ₂) : ℝ :=
  (Finset.univ : Finset (Fin M)).fold max 0 fun k ↦
    max ((Finset.univ : Finset (Fin nG)).fold max 0
          fun j ↦ max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0)
      ((Finset.univ : Finset (Fin nH)).fold max 0
          fun t ↦ |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|)

/-- Definitional unfolding of `maxConstraintViolation`. -/
theorem maxConstraintViolation_def {M : ℕ} {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (pSample : Fin M → ParamSpace nP) (xHat : ParamSpace nP → Θ₂ → JointSpace n)
    (θ₂ : Θ₂) :
    G.maxConstraintViolation pSample xHat θ₂ =
      (Finset.univ : Finset (Fin M)).fold max 0 (fun k ↦
        max ((Finset.univ : Finset (Fin nG)).fold max 0
              fun j ↦ max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0)
          ((Finset.univ : Finset (Fin nH)).fold max 0
              fun t ↦ |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|)) := rfl

/-- Non-negativity of `maxConstraintViolation`. -/
theorem maxConstraintViolation_nonneg {M : ℕ} {Θ₂ : Type*} (G : ParametricGNEP N n nP nG nH)
    (pSample : Fin M → ParamSpace nP) (xHat : ParamSpace nP → Θ₂ → JointSpace n)
    (θ₂ : Θ₂) :
    0 ≤ G.maxConstraintViolation pSample xHat θ₂ :=
  fold_max_zero_nonneg _ _

/-- Every individual positive inequality violation $\max(g_j(\hat{x}(p_k, \theta_2), p_k), 0)$ is
bounded above by `maxConstraintViolation`. -/
theorem ineq_violation_le_maxConstraintViolation {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (θ₂ : Θ₂) (k : Fin M) (j : Fin nG) :
    max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0 ≤
      G.maxConstraintViolation pSample xHat θ₂ := by
  have hj := le_fold_max_zero
    (fun j' : Fin nG ↦ max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j') 0)
    (Finset.mem_univ j)
  have hk := le_fold_max_zero
    (fun k' : Fin M ↦
      max ((Finset.univ : Finset (Fin nG)).fold max 0
            fun j' ↦ max (G.ineqConstr (xHat (pSample k') θ₂) (pSample k') j') 0)
        ((Finset.univ : Finset (Fin nH)).fold max 0
            fun t' ↦ |G.eqConstr (xHat (pSample k') θ₂) (pSample k') t'|))
    (Finset.mem_univ k)
  exact hj.trans ((le_max_left _ _).trans hk)

/-- Every individual equality violation $|h_t(\hat{x}(p_k, \theta_2), p_k)|$ is bounded above by
`maxConstraintViolation`. -/
theorem eq_violation_le_maxConstraintViolation {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (θ₂ : Θ₂) (k : Fin M) (t : Fin nH) :
    |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t| ≤
      G.maxConstraintViolation pSample xHat θ₂ := by
  have ht := le_fold_max_zero
    (fun t' : Fin nH ↦ |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t'|)
    (Finset.mem_univ t)
  have hk := le_fold_max_zero
    (fun k' : Fin M ↦
      max ((Finset.univ : Finset (Fin nG)).fold max 0
            fun j' ↦ max (G.ineqConstr (xHat (pSample k') θ₂) (pSample k') j') 0)
        ((Finset.univ : Finset (Fin nH)).fold max 0
            fun t' ↦ |G.eqConstr (xHat (pSample k') θ₂) (pSample k') t'|))
    (Finset.mem_univ k)
  exact ht.trans ((le_max_right _ _).trans hk)

/-- Attainment of `maxConstraintViolation`: when $M > 0$ and $n_g + n_h > 0$, some sample $k$ and
either an inequality index $j$ or an equality index $t$ attains `maxConstraintViolation`. -/
theorem exists_attains_maxConstraintViolation {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (θ₂ : Θ₂) (hM : 0 < M) (hGH : 0 < nG + nH) :
    ∃ k : Fin M,
      (∃ j : Fin nG,
        max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0 =
          G.maxConstraintViolation pSample xHat θ₂) ∨
      (∃ t : Fin nH,
        |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t| =
          G.maxConstraintViolation pSample xHat θ₂) := by
  let ptViol : Fin M → ℝ := fun k ↦
    max ((Finset.univ : Finset (Fin nG)).fold max 0
          fun j ↦ max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0)
      ((Finset.univ : Finset (Fin nH)).fold max 0
          fun t ↦ |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|)
  have hUnivM : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rcases exists_mem_eq_fold_max_zero hUnivM ptViol
    (fun _ _ ↦ (fold_max_zero_nonneg _ _).trans (le_max_left _ _)) with ⟨k, _, hk⟩
  refine ⟨k, ?_⟩
  have hkEq : G.maxConstraintViolation pSample xHat θ₂ = ptViol k := hk.symm
  rw [hkEq]
  dsimp only [ptViol]
  set vG := (Finset.univ : Finset (Fin nG)).fold max 0
    (fun j ↦ max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0)
  set vH := (Finset.univ : Finset (Fin nH)).fold max 0
    (fun t ↦ |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|)
  by_cases hnG : 0 < nG
  · have hUnivG : (Finset.univ : Finset (Fin nG)).Nonempty := ⟨⟨0, hnG⟩, Finset.mem_univ _⟩
    rcases exists_mem_eq_fold_max_zero hUnivG _ (fun _ _ ↦ le_max_right _ _) with ⟨j, _, hj⟩
    by_cases hnH : 0 < nH
    · have hUnivH : (Finset.univ : Finset (Fin nH)).Nonempty := ⟨⟨0, hnH⟩, Finset.mem_univ _⟩
      rcases exists_mem_eq_fold_max_zero hUnivH _ (fun _ _ ↦ abs_nonneg _) with ⟨t, _, ht⟩
      rcases max_choice vG vH with hmax | hmax
      · exact Or.inl ⟨j, hj.trans hmax.symm⟩
      · exact Or.inr ⟨t, ht.trans hmax.symm⟩
    · have hnH0 : nH = 0 := Nat.eq_zero_of_not_pos hnH
      have hvH : vH = 0 := by subst hnH0; exact Finset.fold_empty
      rw [hvH, max_eq_left (fold_max_zero_nonneg _ _)]
      exact Or.inl ⟨j, hj⟩
  · have hnG0 : nG = 0 := Nat.eq_zero_of_not_pos hnG
    have hnH : 0 < nH := by omega
    have hvG : vG = 0 := by subst hnG0; exact Finset.fold_empty
    have hUnivH : (Finset.univ : Finset (Fin nH)).Nonempty := ⟨⟨0, hnH⟩, Finset.mem_univ _⟩
    rcases exists_mem_eq_fold_max_zero hUnivH _ (fun _ _ ↦ abs_nonneg _) with ⟨t, _, ht⟩
    rw [hvG, max_eq_right (fold_max_zero_nonneg _ _)]
    exact Or.inr ⟨t, ht⟩

/-- Exact samplewise feasibility equivalence: `maxConstraintViolation` vanishes if and only if
$\hat{x}(p_k, \theta_2) \in X(p_k)$ for every sample index $k$. -/
theorem maxConstraintViolation_eq_zero_iff {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) {pSample : Fin M → ParamSpace nP}
    {xHat : ParamSpace nP → Θ₂ → JointSpace n} {θ₂ : Θ₂} :
    G.maxConstraintViolation pSample xHat θ₂ = 0 ↔
      ∀ k : Fin M, xHat (pSample k) θ₂ ∈ G.feasibleSet (pSample k) := by
  rw [maxConstraintViolation_def, fold_max_zero_eq_zero_iff _ _
    (fun _ _ ↦ (fold_max_zero_nonneg _ _).trans (le_max_left _ _))]
  constructor
  · intro h k
    have hk : max ((Finset.univ : Finset (Fin nG)).fold max 0
          (fun j ↦ max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0))
        ((Finset.univ : Finset (Fin nH)).fold max 0
          (fun t ↦ |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|)) ≤ 0 :=
      (h k (Finset.mem_univ k)).le
    rw [max_le_iff] at hk
    have hG0 := (fold_max_zero_eq_zero_iff _ _ fun _ _ ↦ le_max_right _ _).mp
      (le_antisymm hk.1 (fold_max_zero_nonneg _ _))
    have hH0 := (fold_max_zero_eq_zero_iff _ _ fun _ _ ↦ abs_nonneg _).mp
      (le_antisymm hk.2 (fold_max_zero_nonneg _ _))
    rw [G.mem_feasibleSet_iff]
    exact ⟨fun j ↦ max_eq_right_iff.mp (hG0 j (Finset.mem_univ j)),
      fun t ↦ abs_eq_zero.mp (hH0 t (Finset.mem_univ t))⟩
  · intro h k _
    rcases (G.mem_feasibleSet_iff).mp (h k) with ⟨hG, hH⟩
    have hG0 : (Finset.univ : Finset (Fin nG)).fold max 0
        (fun j ↦ max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0) = 0 :=
      (fold_max_zero_eq_zero_iff _ _ fun _ _ ↦ le_max_right _ _).mpr
        fun j _ ↦ max_eq_right (hG j)
    have hH0 : (Finset.univ : Finset (Fin nH)).fold max 0
        (fun t ↦ |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|) = 0 :=
      (fold_max_zero_eq_zero_iff _ _ fun _ _ ↦ abs_nonneg _).mpr
        fun t _ ↦ abs_eq_zero.mpr (hH t)
    rw [hG0, hH0, max_self]

/-- Smooth log-sum-exp constraint violation penalty
$\ell^{\,c}_{\beta, \gamma}(\theta_2) = \frac{\beta}{\gamma} \log \sum_{k}
(\sum_j e^{\gamma \max(g_j(\hat{x}(p_k, \theta_2), p_k), 0)} +
\sum_t e^{\gamma |h_t(\hat{x}(p_k, \theta_2), p_k)|})$ with weight $\beta$ and smoothing parameter
$\gamma$. -/
noncomputable def smoothConstraintPenalty {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (β γ : ℝ) (θ₂ : Θ₂) : ℝ :=
  (β / γ) * Real.log (∑ k : Fin M,
    ((∑ j : Fin nG,
        Real.exp (γ * max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0)) +
      (∑ t : Fin nH,
        Real.exp (γ * |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|))))

/-- Definitional unfolding of `smoothConstraintPenalty`. -/
theorem smoothConstraintPenalty_def {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (β γ : ℝ) (θ₂ : Θ₂) :
    G.smoothConstraintPenalty pSample xHat β γ θ₂ =
      (β / γ) * Real.log (∑ k : Fin M,
        ((∑ j : Fin nG,
            Real.exp (γ * max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0)) +
          (∑ t : Fin nH,
            Real.exp (γ * |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|)))) := rfl

/-- Non-asymptotic sandwich bounds for `smoothConstraintPenalty`: when $M > 0$, $n_g + n_h > 0$,
$\beta > 0$, and $\gamma > 0$, the smooth penalty satisfies
$\beta V(\theta_2) \le \ell^{\,c}_{\beta, \gamma}(\theta_2) \le
\beta V(\theta_2) + \frac{\beta}{\gamma} \log(M (n_g + n_h))$. -/
theorem smoothConstraintPenalty_bounds {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) {β γ : ℝ} (θ₂ : Θ₂)
    (hM : 0 < M) (hGH : 0 < nG + nH) (hβ : 0 < β) (hγ : 0 < γ) :
    β * G.maxConstraintViolation pSample xHat θ₂ ≤
        G.smoothConstraintPenalty pSample xHat β γ θ₂ ∧
      G.smoothConstraintPenalty pSample xHat β γ θ₂ ≤
        β * G.maxConstraintViolation pSample xHat θ₂ +
          (β / γ) * Real.log ((M : ℝ) * ((nG + nH : ℕ) : ℝ)) := by
  have hAtt := G.exists_attains_maxConstraintViolation pSample xHat θ₂ hM hGH
  have hIneqLe := G.ineq_violation_le_maxConstraintViolation pSample xHat θ₂
  have hEqLe := G.eq_violation_le_maxConstraintViolation pSample xHat θ₂
  set V := G.maxConstraintViolation pSample xHat θ₂
  let termK : Fin M → ℝ := fun k ↦
    (∑ j : Fin nG, Real.exp (γ * max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0)) +
      (∑ t : Fin nH, Real.exp (γ * |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|))
  have hTermNonneg : ∀ k : Fin M, 0 ≤ termK k := fun _ ↦
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hLowerExp : Real.exp (γ * V) ≤ ∑ k : Fin M, termK k := by
    rcases hAtt with ⟨k₀, ⟨j₀, hj₀⟩ | ⟨t₀, ht₀⟩⟩
    · have hk₀ : Real.exp (γ * V) ≤ termK k₀ := by
        have hj_le : Real.exp (γ * V) ≤
            ∑ j : Fin nG,
              Real.exp (γ * max (G.ineqConstr (xHat (pSample k₀) θ₂) (pSample k₀) j) 0) := by
          rw [← hj₀]
          exact Finset.single_le_sum
            (f := fun j ↦
              Real.exp (γ * max (G.ineqConstr (xHat (pSample k₀) θ₂) (pSample k₀) j) 0))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
        have ht_nn : 0 ≤ ∑ t : Fin nH,
            Real.exp (γ * |G.eqConstr (xHat (pSample k₀) θ₂) (pSample k₀) t|) :=
          Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        linarith
      exact hk₀.trans (Finset.single_le_sum (fun k _ ↦ hTermNonneg k) (Finset.mem_univ k₀))
    · have hk₀ : Real.exp (γ * V) ≤ termK k₀ := by
        have ht_le : Real.exp (γ * V) ≤
            ∑ t : Fin nH,
              Real.exp (γ * |G.eqConstr (xHat (pSample k₀) θ₂) (pSample k₀) t|) := by
          rw [← ht₀]
          exact Finset.single_le_sum
            (f := fun t ↦ Real.exp (γ * |G.eqConstr (xHat (pSample k₀) θ₂) (pSample k₀) t|))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ t₀)
        have hj_nn : 0 ≤ ∑ j : Fin nG,
            Real.exp (γ * max (G.ineqConstr (xHat (pSample k₀) θ₂) (pSample k₀) j) 0) :=
          Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        linarith
      exact hk₀.trans (Finset.single_le_sum (fun k _ ↦ hTermNonneg k) (Finset.mem_univ k₀))
  have hSumPos : 0 < ∑ k : Fin M, termK k := (Real.exp_pos (γ * V)).trans_le hLowerExp
  have hUpperExp : ∑ k : Fin M, termK k ≤
      ((M : ℝ) * ((nG + nH : ℕ) : ℝ)) * Real.exp (γ * V) := by
    have hk_le : ∀ k : Fin M, termK k ≤ ((nG + nH : ℕ) : ℝ) * Real.exp (γ * V) := by
      intro k
      have hG_le : ∑ j : Fin nG,
          Real.exp (γ * max (G.ineqConstr (xHat (pSample k) θ₂) (pSample k) j) 0) ≤
            (nG : ℝ) * Real.exp (γ * V) := by
        refine (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hIneqLe k j) hγ.le)).trans ?_
        simp
      have hH_le : ∑ t : Fin nH,
          Real.exp (γ * |G.eqConstr (xHat (pSample k) θ₂) (pSample k) t|) ≤
            (nH : ℝ) * Real.exp (γ * V) := by
        refine (Finset.sum_le_sum fun t _ ↦ Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hEqLe k t) hγ.le)).trans ?_
        simp
      push_cast
      linarith
    refine (Finset.sum_le_sum fun k _ ↦ hk_le k).trans ?_
    simp [mul_assoc]
  have hβγ_pos : 0 < β / γ := div_pos hβ hγ
  have hCountPos : 0 < (M : ℝ) * ((nG + nH : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr hGH)
  constructor
  · have hLogLower : γ * V ≤ Real.log (∑ k : Fin M, termK k) := by
      rw [← Real.log_exp (γ * V)]
      exact Real.log_le_log (Real.exp_pos _) hLowerExp
    calc
      β * V = (β / γ) * (γ * V) := by field_simp [hγ.ne']
      _ ≤ (β / γ) * Real.log (∑ k : Fin M, termK k) :=
        mul_le_mul_of_nonneg_left hLogLower hβγ_pos.le
      _ = G.smoothConstraintPenalty pSample xHat β γ θ₂ := rfl
  · have hLogUpper : Real.log (∑ k : Fin M, termK k) ≤
        Real.log ((M : ℝ) * ((nG + nH : ℕ) : ℝ)) + γ * V := by
      refine (Real.log_le_log hSumPos hUpperExp).trans (le_of_eq ?_)
      rw [Real.log_mul hCountPos.ne' (Real.exp_pos _).ne', Real.log_exp]
    calc
      G.smoothConstraintPenalty pSample xHat β γ θ₂ =
          (β / γ) * Real.log (∑ k : Fin M, termK k) := rfl
      _ ≤ (β / γ) * (Real.log ((M : ℝ) * ((nG + nH : ℕ) : ℝ)) + γ * V) :=
        mul_le_mul_of_nonneg_left hLogUpper hβγ_pos.le
      _ = β * V + (β / γ) * Real.log ((M : ℝ) * ((nG + nH : ℕ) : ℝ)) := by
        field_simp [hγ.ne']
        ring

/-- Non-negativity of `smoothConstraintPenalty` for $M > 0$, $n_g + n_h > 0$, $\beta > 0$, and
$\gamma > 0$. -/
theorem smoothConstraintPenalty_nonneg {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) {β γ : ℝ} (θ₂ : Θ₂)
    (hM : 0 < M) (hGH : 0 < nG + nH) (hβ : 0 < β) (hγ : 0 < γ) :
    0 ≤ G.smoothConstraintPenalty pSample xHat β γ θ₂ :=
  (mul_nonneg hβ.le (G.maxConstraintViolation_nonneg pSample xHat θ₂)).trans
    (G.smoothConstraintPenalty_bounds pSample xHat θ₂ hM hGH hβ hγ).1

/-- Sharp asymptotic limit of `smoothConstraintPenalty` as $\gamma \to +\infty$: for $M > 0$,
$n_g + n_h > 0$, and $\beta > 0$, $\ell^{\,c}_{\beta, \gamma}(\theta_2)$ converges to
$\beta \cdot V(\theta_2)$. -/
theorem tendsto_smoothConstraintPenalty_atTop {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) {β : ℝ} (θ₂ : Θ₂)
    (hM : 0 < M) (hGH : 0 < nG + nH) (hβ : 0 < β) :
    Filter.Tendsto (fun γ ↦ G.smoothConstraintPenalty pSample xHat β γ θ₂)
      Filter.atTop (nhds (β * G.maxConstraintViolation pSample xHat θ₂)) := by
  set V := G.maxConstraintViolation pSample xHat θ₂
  set C := Real.log ((M : ℝ) * ((nG + nH : ℕ) : ℝ))
  have hUpperTendsto : Filter.Tendsto (fun γ : ℝ ↦ β * V + (β * C) * γ⁻¹)
      Filter.atTop (nhds (β * V)) := by
    simpa [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_const_nhds (x := β * C)).mul tendsto_inv_atTop_zero)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTendsto ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact (G.smoothConstraintPenalty_bounds pSample xHat θ₂ hM hGH hβ hγ).1
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with γ hγ
    have h := (G.smoothConstraintPenalty_bounds pSample xHat θ₂ hM hGH hβ hγ).2
    have hEq : (β / γ) * C = (β * C) * γ⁻¹ := by ring
    linarith

/-- Dividing `smoothConstraintPenalty` by $\beta > 0$ recovers `maxConstraintViolation` as
$\gamma \to +\infty$. -/
theorem tendsto_smoothConstraintPenalty_div_atTop {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) {β : ℝ} (θ₂ : Θ₂)
    (hM : 0 < M) (hGH : 0 < nG + nH) (hβ : 0 < β) :
    Filter.Tendsto (fun γ ↦ G.smoothConstraintPenalty pSample xHat β γ θ₂ / β)
      Filter.atTop (nhds (G.maxConstraintViolation pSample xHat θ₂)) := by
  have h := (G.tendsto_smoothConstraintPenalty_atTop pSample xHat θ₂ hM hGH hβ).div_const β
  rwa [mul_div_cancel_left₀ _ hβ.ne'] at h

/-- When `maxConstraintViolation` vanishes, `smoothConstraintPenalty` converges to $0$ as
$\gamma \to +\infty$ for every $\beta > 0$. -/
theorem tendsto_smoothConstraintPenalty_atTop_of_eq_zero {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) {β : ℝ} (θ₂ : Θ₂)
    (hM : 0 < M) (hGH : 0 < nG + nH) (hβ : 0 < β)
    (hZero : G.maxConstraintViolation pSample xHat θ₂ = 0) :
    Filter.Tendsto (fun γ ↦ G.smoothConstraintPenalty pSample xHat β γ θ₂)
      Filter.atTop (nhds 0) := by
  simpa [hZero] using G.tendsto_smoothConstraintPenalty_atTop pSample xHat θ₂ hM hGH hβ

/-- Whenever $\beta > 0$, $\beta \neq 1$, and `maxConstraintViolation` is strictly positive,
`smoothConstraintPenalty` does not converge to the unweighted `maxConstraintViolation`. -/
theorem not_tendsto_smoothConstraintPenalty_unweighted_of_pos {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) {β : ℝ} (θ₂ : Θ₂)
    (hM : 0 < M) (hGH : 0 < nG + nH) (hβ : 0 < β) (hβ1 : β ≠ 1)
    (hPos : 0 < G.maxConstraintViolation pSample xHat θ₂) :
    ¬ Filter.Tendsto (fun γ ↦ G.smoothConstraintPenalty pSample xHat β γ θ₂)
        Filter.atTop (nhds (G.maxConstraintViolation pSample xHat θ₂)) := by
  intro hUnw
  have hW := G.tendsto_smoothConstraintPenalty_atTop pSample xHat θ₂ hM hGH hβ
  have hEq := tendsto_nhds_unique hW hUnw
  have hSub : (β - 1) * G.maxConstraintViolation pSample xHat θ₂ = 0 := by linarith
  rcases mul_eq_zero.mp hSub with h1 | h2
  · exact hβ1 (sub_eq_zero.mp h1)
  · exact hPos.ne' h2

end ParametricGNEP

/-! ### Concrete Counterexample for Unweighted Penalty Limit -/

section PenaltyCounterexample

/-- Concrete single-agent parametric GNEP on $\mathbb{R}^1$ with parameter domain
$\mathcal{P} = [-1, 1]$, quadratic cost $J_0(x, p) = \frac{1}{2} x_0^2$, and linear inequality
constraint $x_0 - p_0 \le 0$. -/
noncomputable def penaltyWeightExampleGame : ParametricGNEP 1 (fun _ ↦ 1) 1 1 0 where
  cost _ x _ := (1 / 2 : ℝ) * (x 0 0) ^ 2
  ineqConstr x p := WithLp.toLp 2 (fun _ ↦ x 0 0 - p 0)
  eqConstr _ _ := 0
  paramSet := {p | -1 ≤ p 0 ∧ p 0 ≤ 1}

/-- Sampled parameter family of size $M = 1$ at $p_0 = 0 \in [-1, 1]$. -/
def penaltyWeightSampleParam : Fin 1 → ParamSpace 1 := fun _ ↦ 0

/-- Continuous linear surrogate decision mapping $\hat{x}(p, \theta_2) = \theta_2$. -/
def penaltyWeightSurrogateMap :
    ParamSpace 1 → EuclideanSpace ℝ (Fin 1) → JointSpace (fun _ : Fin 1 ↦ 1) :=
  fun _ θ₂ ↦ WithLp.toLp 2 (fun _ ↦ θ₂)

/-- Trainable parameter vector $\theta_2 = 1 \in \mathbb{R}^1$ producing $\hat{x}(0, 1) = 1$. -/
def penaltyWeightParamVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- At $p = 0 \in \mathcal{P}$, `penaltyWeightExampleGame` admits $x^\star = 0$ as a genuine GNE. -/
theorem penaltyWeightExampleGame_zero_mem_and_isGNE :
    (0 : ParamSpace 1) ∈ penaltyWeightExampleGame.paramSet ∧
      penaltyWeightExampleGame.IsGNE 0 0 := by
  refine ⟨by simp [penaltyWeightExampleGame], ?_⟩
  rw [ParametricGNEP.isGNE_iff]
  have hFeas : (0 : JointSpace (fun _ : Fin 1 ↦ 1)) ∈ penaltyWeightExampleGame.feasibleSet 0 := by
    rw [ParametricGNEP.mem_feasibleSet_iff]
    exact ⟨fun _ ↦ by simp [penaltyWeightExampleGame], fun t ↦ Fin.elim0 t⟩
  refine ⟨hFeas, fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0, ParametricGNEP.isBestResponse_iff]
  refine ⟨penaltyWeightExampleGame.mem_agentFeasibleSet_self hFeas 0, fun yi _ ↦ ?_⟩
  rw [combineProfile_self_opponentProfile]
  change (1 / 2 : ℝ) * ((0 : JointSpace (fun _ : Fin 1 ↦ 1)) 0 0) ^ 2 ≤
    (1 / 2 : ℝ) * (combineProfile yi _ 0 0) ^ 2
  have h0 : ((0 : JointSpace (fun _ : Fin 1 ↦ 1)) 0 0) = 0 := rfl
  rw [h0]
  nlinarith [sq_nonneg (combineProfile yi (opponentProfile 0 0) 0 0)]

/-- Concrete counterexample showing that for $\beta = 100 > 0$ on `penaltyWeightExampleGame`,
`maxConstraintViolation` equals $1$, `smoothConstraintPenalty` equals $100$ for every $\gamma > 0$,
and `smoothConstraintPenalty` does not converge to `maxConstraintViolation` as $\gamma \to +\infty$.
-/
theorem not_tendsto_smoothConstraintPenalty_unweighted :
    penaltyWeightExampleGame.maxConstraintViolation penaltyWeightSampleParam
        penaltyWeightSurrogateMap penaltyWeightParamVec = 1 ∧
      (∀ γ : ℝ, 0 < γ →
        penaltyWeightExampleGame.smoothConstraintPenalty penaltyWeightSampleParam
          penaltyWeightSurrogateMap 100 γ penaltyWeightParamVec = 100) ∧
      ¬ Filter.Tendsto
          (fun γ ↦ penaltyWeightExampleGame.smoothConstraintPenalty penaltyWeightSampleParam
            penaltyWeightSurrogateMap 100 γ penaltyWeightParamVec)
          Filter.atTop
          (nhds (penaltyWeightExampleGame.maxConstraintViolation penaltyWeightSampleParam
            penaltyWeightSurrogateMap penaltyWeightParamVec)) := by
  have hViol : penaltyWeightExampleGame.maxConstraintViolation penaltyWeightSampleParam
      penaltyWeightSurrogateMap penaltyWeightParamVec = 1 := by
    rw [ParametricGNEP.maxConstraintViolation_def]
    have hUniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
    have hEmpty0 : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
    rw [hUniv1, Finset.fold_singleton, Finset.fold_singleton, hEmpty0, Finset.fold_empty]
    simp [penaltyWeightExampleGame, penaltyWeightSampleParam, penaltyWeightSurrogateMap,
      penaltyWeightParamVec]
  have hPen : ∀ γ : ℝ, 0 < γ →
      penaltyWeightExampleGame.smoothConstraintPenalty penaltyWeightSampleParam
        penaltyWeightSurrogateMap 100 γ penaltyWeightParamVec = 100 := by
    intro γ hγ
    rw [ParametricGNEP.smoothConstraintPenalty_def]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    have hMax : max (penaltyWeightExampleGame.ineqConstr
        (penaltyWeightSurrogateMap (penaltyWeightSampleParam 0) penaltyWeightParamVec)
        (penaltyWeightSampleParam 0) 0) 0 = 1 := by
      simp [penaltyWeightExampleGame, penaltyWeightSampleParam, penaltyWeightSurrogateMap,
        penaltyWeightParamVec]
    rw [hMax, mul_one, Real.log_exp]
    field_simp [hγ.ne']
  exact ⟨hViol, hPen,
    penaltyWeightExampleGame.not_tendsto_smoothConstraintPenalty_unweighted_of_pos
      penaltyWeightSampleParam penaltyWeightSurrogateMap penaltyWeightParamVec
      Nat.one_pos Nat.one_pos (by norm_num) (by norm_num) (by linarith)⟩

end PenaltyCounterexample

/-! ### Unconstrained GNE Learning Objective, NI Losses, and Post-Training Projection -/

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- Unconstrained GNE learning objective
$\ell^{\,c}_{\beta, \gamma}(\theta_2) + r_2(\theta_2) +
\frac{1}{M} \sum_{k=1}^M \ell_{\mathrm{NI}}(\hat{\nu}(p_k, \theta_2))$. -/
noncomputable def gneLearningObjective {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (jHat : ∀ i, OpponentSpace n i → ParamSpace nP → ℝ)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n)
    (β γ : ℝ) (r2 : Θ₂ → ℝ) (niLoss : EuclideanSpace ℝ (Fin N) → ℝ) (θ₂ : Θ₂) : ℝ :=
  G.smoothConstraintPenalty pSample xHat β γ θ₂ + r2 θ₂ +
    (1 / (M : ℝ)) * ∑ k : Fin M, niLoss (G.approxNITerm jHat xHat (pSample k) θ₂)

/-- Definitional unfolding of `gneLearningObjective`. -/
theorem gneLearningObjective_def {M : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP N n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (jHat : ∀ i, OpponentSpace n i → ParamSpace nP → ℝ)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n)
    (β γ : ℝ) (r2 : Θ₂ → ℝ) (niLoss : EuclideanSpace ℝ (Fin N) → ℝ) (θ₂ : Θ₂) :
    G.gneLearningObjective pSample jHat xHat β γ r2 niLoss θ₂ =
      G.smoothConstraintPenalty pSample xHat β γ θ₂ + r2 θ₂ +
        (1 / (M : ℝ)) * ∑ k : Fin M, niLoss (G.approxNITerm jHat xHat (pSample k) θ₂) := rfl

/-- Post-training Euclidean projection predicate: `xProj` minimizes $\|x - z\|^2$ over $X(p)$. -/
def IsProjectedPrediction (G : ParametricGNEP N n nP nG nH) (p : ParamSpace nP)
    (z xProj : JointSpace n) : Prop :=
  xProj ∈ G.feasibleSet p ∧ ∀ x ∈ G.feasibleSet p, ‖xProj - z‖ ^ 2 ≤ ‖x - z‖ ^ 2

/-- Definitional unfolding of `IsProjectedPrediction`. -/
theorem isProjectedPrediction_def (G : ParametricGNEP N n nP nG nH) (p : ParamSpace nP)
    (z xProj : JointSpace n) :
    G.IsProjectedPrediction p z xProj =
      (xProj ∈ G.feasibleSet p ∧ ∀ x ∈ G.feasibleSet p, ‖xProj - z‖ ^ 2 ≤ ‖x - z‖ ^ 2) := rfl

@[simp, grind =]
theorem isProjectedPrediction_iff (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    {z xProj : JointSpace n} :
    G.IsProjectedPrediction p z xProj ↔
      xProj ∈ G.feasibleSet p ∧ ∀ x ∈ G.feasibleSet p, ‖xProj - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := Iff.rfl

/-- Every projected prediction belongs to the shared feasible set `G.feasibleSet p`. -/
theorem IsProjectedPrediction.mem_feasibleSet {G : ParametricGNEP N n nP nG nH}
    {p : ParamSpace nP} {z xProj : JointSpace n} (h : G.IsProjectedPrediction p z xProj) :
    xProj ∈ G.feasibleSet p := h.1

/-- If a prediction $z$ is already feasible at $p$, then $z$ is its own unique projection. -/
theorem isProjectedPrediction_of_mem_feasibleSet_iff (G : ParametricGNEP N n nP nG nH)
    {p : ParamSpace nP} {z xProj : JointSpace n} (hz : z ∈ G.feasibleSet p) :
    G.IsProjectedPrediction p z xProj ↔ xProj = z := by
  rw [isProjectedPrediction_iff]
  constructor
  · rintro ⟨_, hle⟩
    have h0 : ‖xProj - z‖ ^ 2 ≤ 0 := by simpa using hle z hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
  · rintro rfl
    exact ⟨hz, fun _ _ ↦ by simp⟩

end ParametricGNEP

/-- Linear Nikaido–Isoda loss $\ell_{\mathrm{NI}}(\hat{\nu}) = \sum_{i=1}^N \hat{\nu}_i$. -/
def niLossSum {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) : ℝ := ∑ i : Fin N, ν i

theorem niLossSum_def {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) : niLossSum ν = ∑ i : Fin N, ν i := rfl

@[simp, grind =]
theorem niLossSum_zero {N : ℕ} : niLossSum (0 : EuclideanSpace ℝ (Fin N)) = 0 := by simp [niLossSum]

/-- Positive-part Nikaido–Isoda loss
$\ell_{\mathrm{NI}}(\hat{\nu}) = \sum_{i=1}^N \max(\hat{\nu}_i, 0)$. -/
def niLossPosPart {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) : ℝ := ∑ i : Fin N, max (ν i) 0

theorem niLossPosPart_def {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) :
    niLossPosPart ν = ∑ i : Fin N, max (ν i) 0 := rfl

@[simp, grind =]
theorem niLossPosPart_zero {N : ℕ} : niLossPosPart (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [niLossPosPart]

/-- Non-negativity of `niLossPosPart`. -/
theorem niLossPosPart_nonneg {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) : 0 ≤ niLossPosPart ν :=
  Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- `niLossSum` never exceeds `niLossPosPart`. -/
theorem niLossSum_le_niLossPosPart {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) :
    niLossSum ν ≤ niLossPosPart ν :=
  Finset.sum_le_sum fun _ _ ↦ le_max_left _ _

/-- Whenever every coordinate $\nu_i$ is non-negative, `niLossPosPart` equals `niLossSum`. -/
theorem niLossPosPart_eq_niLossSum_of_nonneg {N : ℕ} {ν : EuclideanSpace ℝ (Fin N)}
    (hν : ∀ i, 0 ≤ ν i) : niLossPosPart ν = niLossSum ν :=
  Finset.sum_congr rfl fun i _ ↦ max_eq_left (hν i)

/-- Smooth positive-part Nikaido–Isoda loss
$\ell_{\mathrm{NI}}(\hat{\nu}) = \frac{1}{2} \sum_{i=1}^N (\hat{\nu}_i +
\sqrt{\hat{\nu}_i^2 + \varepsilon})$ with smoothing parameter $\varepsilon$. -/
noncomputable def niLossSoftMax {N : ℕ} (ε : ℝ) (ν : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (ν i + Real.sqrt ((ν i) ^ 2 + ε))

theorem niLossSoftMax_def {N : ℕ} (ε : ℝ) (ν : EuclideanSpace ℝ (Fin N)) :
    niLossSoftMax ε ν = (1 / 2 : ℝ) * ∑ i : Fin N, (ν i + Real.sqrt ((ν i) ^ 2 + ε)) := rfl

private theorem max_zero_eq_half_add_sqrt_sq (a : ℝ) :
    max a 0 = (1 / 2 : ℝ) * (a + Real.sqrt (a ^ 2)) := by
  rw [Real.sqrt_sq_eq_abs]
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, abs_of_nonneg ha]; ring
  · push Not at ha; rw [max_eq_right ha.le, abs_of_neg ha]; ring

@[simp, grind =]
theorem niLossSoftMax_zero_param {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) :
    niLossSoftMax 0 ν = niLossPosPart ν := by
  rw [niLossSoftMax_def, niLossPosPart_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_zero, ← max_zero_eq_half_add_sqrt_sq]

/-- For every $\varepsilon \ge 0$, `niLossPosPart ν ≤ niLossSoftMax ε ν`. -/
theorem niLossPosPart_le_niLossSoftMax {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (ν : EuclideanSpace ℝ (Fin N)) :
    niLossPosPart ν ≤ niLossSoftMax ε ν := by
  rw [niLossPosPart_def, niLossSoftMax_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [max_zero_eq_half_add_sqrt_sq]
  linarith [Real.sqrt_le_sqrt (show (ν i) ^ 2 ≤ (ν i) ^ 2 + ε by linarith)]

/-- For $\varepsilon > 0$ and $N > 0$, `niLossPosPart ν < niLossSoftMax ε ν`. -/
theorem niLossPosPart_lt_niLossSoftMax {N : ℕ} {ε : ℝ} (hN : 0 < N) (hε : 0 < ε)
    (ν : EuclideanSpace ℝ (Fin N)) :
    niLossPosPart ν < niLossSoftMax ε ν := by
  rw [niLossPosPart_def, niLossSoftMax_def, Finset.mul_sum]
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
  rw [max_zero_eq_half_add_sqrt_sq]
  linarith [Real.sqrt_lt_sqrt (sq_nonneg (ν i)) (by linarith : (ν i) ^ 2 < (ν i) ^ 2 + ε)]

/-- Uniform smoothing error bound: for $\varepsilon \ge 0$,
`niLossSoftMax ε ν - niLossPosPart ν ≤ (N : ℝ) * Real.sqrt ε / 2`. -/
theorem niLossSoftMax_sub_niLossPosPart_le {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (ν : EuclideanSpace ℝ (Fin N)) :
    niLossSoftMax ε ν - niLossPosPart ν ≤ (N : ℝ) * Real.sqrt ε / 2 := by
  rw [niLossSoftMax_def, niLossPosPart_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hTerm : ∀ i : Fin N,
      (1 / 2 : ℝ) * (ν i + Real.sqrt ((ν i) ^ 2 + ε)) - max (ν i) 0 ≤ Real.sqrt ε / 2 := by
    intro i
    rw [max_zero_eq_half_add_sqrt_sq]
    have hSub : Real.sqrt ((ν i) ^ 2 + ε) ≤ Real.sqrt ((ν i) ^ 2) + Real.sqrt ε := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
        Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (sq_nonneg _), Real.sq_sqrt hε]
      have hCross : 0 ≤ 2 * Real.sqrt ((ν i) ^ 2) * Real.sqrt ε := by positivity
      linarith
    linarith
  refine (Finset.sum_le_sum fun i _ ↦ hTerm i).trans ?_
  simp [mul_div_assoc]

/-- As $\varepsilon \to 0^+$, `niLossSoftMax ε ν` converges to `niLossPosPart ν`. -/
theorem tendsto_niLossSoftMax_nhdsWithin_zero {N : ℕ} (ν : EuclideanSpace ℝ (Fin N)) :
    Filter.Tendsto (fun ε ↦ niLossSoftMax ε ν) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (niLossPosPart ν)) := by
  have hSqrt : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hUpper : Filter.Tendsto (fun ε : ℝ ↦ niLossPosPart ν + (N : ℝ) * Real.sqrt ε / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (niLossPosPart ν)) := by
    simpa [mul_zero, zero_div, add_zero] using
      tendsto_const_nhds.add ((tendsto_const_nhds.mul hSqrt).div_const (2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact niLossPosPart_le_niLossSoftMax hε.le ν
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    linarith [niLossSoftMax_sub_niLossPosPart_le hε.le ν]

/-- Coordinatewise hyper-box clipping operator on `JointSpace n`, mapping each coordinate $z_{i, r}$
to $\min(\max(z_{i, r}, \mathrm{lo}_{i, r}), \mathrm{hi}_{i, r})$. -/
def boxClip {N : ℕ} {n : Fin N → ℕ} (lo hi z : JointSpace n) : JointSpace n :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun r ↦ min (max (z i r) (lo i r)) (hi i r)

theorem boxClip_def {N : ℕ} {n : Fin N → ℕ} (lo hi z : JointSpace n) :
    boxClip lo hi z =
      WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun r ↦ min (max (z i r) (lo i r)) (hi i r))) := rfl

@[simp, grind =]
theorem boxClip_apply {N : ℕ} {n : Fin N → ℕ} (lo hi z : JointSpace n) (i : Fin N)
    (r : Fin (n i)) :
    boxClip lo hi z i r = min (max (z i r) (lo i r)) (hi i r) := rfl

private theorem coord_clip_variational_nonneg {a b u y : ℝ} (hab : a ≤ b) (hya : a ≤ y)
    (hyb : y ≤ b) :
    0 ≤ (y - min (max u a) b) * (min (max u a) b - u) := by
  by_cases hua : u < a
  · rw [max_eq_right hua.le, min_eq_left hab]; exact mul_nonneg (by linarith) (by linarith)
  · push Not at hua
    by_cases hub : u ≤ b
    · rw [max_eq_left hua, min_eq_left hub, sub_self, mul_zero]
    · push Not at hub
      rw [max_eq_left hua, min_eq_right hub.le]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- Strong Euclidean projection inequality for `boxClip` on the hyper-box
$[\mathrm{lo}, \mathrm{hi}]$. -/
theorem norm_sq_boxClip_sub_add_le {N : ℕ} {n : Fin N → ℕ} {lo hi x : JointSpace n}
    (hBox : ∀ i r, lo i r ≤ hi i r)
    (hx : x ∈ {y : JointSpace n | ∀ i r, lo i r ≤ y i r ∧ y i r ≤ hi i r})
    (z : JointSpace n) :
    ‖boxClip lo hi z - z‖ ^ 2 + ‖x - boxClip lo hi z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, boxClip_apply]
  have hVar := coord_clip_variational_nonneg (hBox i r) (hx i r).1 (hx i r).2 (u := z i r)
  set c := min (max (z i r) (lo i r)) (hi i r)
  have hId : (x i r - z i r) ^ 2 - ((c - z i r) ^ 2 + (x i r - c) ^ 2) =
      2 * ((x i r - c) * (c - z i r)) := by ring
  linarith

/-- Closed-form unique optimality of `boxClip`: whenever $\mathrm{lo}_{i, r} \le \mathrm{hi}_{i, r}$
coordinatewise, `boxClip lo hi z` is the unique minimizer of $\|x - z\|^2$ over the hyper-box
$\{x \mid \forall i, r,\, \mathrm{lo}_{i, r} \le x_{i, r} \le \mathrm{hi}_{i, r}\}$. -/
theorem boxClip_unique_minimizer {N : ℕ} {n : Fin N → ℕ} {lo hi : JointSpace n}
    (hBox : ∀ i r, lo i r ≤ hi i r) (z : JointSpace n) :
    boxClip lo hi z ∈ {x : JointSpace n | ∀ i r, lo i r ≤ x i r ∧ x i r ≤ hi i r} ∧
      (∀ x ∈ {y : JointSpace n | ∀ i r, lo i r ≤ y i r ∧ y i r ≤ hi i r},
        ‖boxClip lo hi z - z‖ ^ 2 ≤ ‖x - z‖ ^ 2) ∧
      (∀ xProj ∈ {y : JointSpace n | ∀ i r, lo i r ≤ y i r ∧ y i r ≤ hi i r},
        (∀ x ∈ {y : JointSpace n | ∀ i r, lo i r ≤ y i r ∧ y i r ≤ hi i r},
          ‖xProj - z‖ ^ 2 ≤ ‖x - z‖ ^ 2) →
        xProj = boxClip lo hi z) := by
  have hMem : boxClip lo hi z ∈ {x : JointSpace n | ∀ i r, lo i r ≤ x i r ∧ x i r ≤ hi i r} :=
    fun i r ↦ ⟨le_min (le_max_right _ _) (hBox i r), min_le_right _ _⟩
  refine ⟨hMem, fun x hx ↦ ?_, fun xProj hxProj hOpt ↦ ?_⟩
  · linarith [norm_sq_boxClip_sub_add_le hBox hx z, sq_nonneg ‖x - boxClip lo hi z‖]
  · have h1 := norm_sq_boxClip_sub_add_le hBox hxProj z
    have h2 := hOpt (boxClip lo hi z) hMem
    have hDiffZero : ‖xProj - boxClip lo hi z‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hDiffZero))

/-- When `G.feasibleSet p` is a nonempty hyper-box $[\mathrm{lo}, \mathrm{hi}]$,
`G.IsProjectedPrediction p z xProj` holds iff `xProj = boxClip lo hi z`. -/
theorem ParametricGNEP.isProjectedPrediction_box_iff {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}
    (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP} {lo hi : JointSpace n}
    (hBox : ∀ i r, lo i r ≤ hi i r)
    (hFeasEq : G.feasibleSet p = {x : JointSpace n | ∀ i r, lo i r ≤ x i r ∧ x i r ≤ hi i r})
    (z xProj : JointSpace n) :
    G.IsProjectedPrediction p z xProj ↔ xProj = boxClip lo hi z := by
  rw [G.isProjectedPrediction_iff, hFeasEq]
  rcases boxClip_unique_minimizer hBox z with ⟨hMem, hMin, hUniq⟩
  exact ⟨fun ⟨hxProj, hOpt⟩ ↦ hUniq xProj hxProj hOpt, fun hEq ↦ hEq ▸ ⟨hMem, hMin⟩⟩

/-! ### Single-Agent Multiparametric Programming and Decoupled Multi-Agent Games -/

namespace ParametricGNEP

private theorem combineProfile_singleAgent {n : Fin 1 → ℕ} (x y : JointSpace n) :
    combineProfile (y 0) (opponentProfile x 0) = y := by
  refine PiLp.ext fun j ↦ ?_
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  exact combineProfile_self _ _

private theorem opponentProfile_singleAgent_eq {n : Fin 1 → ℕ} (x y : JointSpace n) :
    opponentProfile x (0 : Fin 1) = opponentProfile y (0 : Fin 1) := by
  refine PiLp.ext fun j ↦ ?_
  exact False.elim (j.2 (Subsingleton.elim j.1 0))

/-- For a single-agent parametric problem ($N = 1$), $x^\star$ is a GNE at $p$ iff
$x^\star \in X(p)$ and $J_0(x^\star, p) \le J_0(x, p)$ for every $x \in X(p)$. -/
theorem isGNE_singleAgent_iff {n : Fin 1 → ℕ} {nP nG nH : ℕ}
    (G : ParametricGNEP 1 n nP nG nH) {p : ParamSpace nP} {xStar : JointSpace n} :
    G.IsGNE p xStar ↔
      xStar ∈ G.feasibleSet p ∧ ∀ x ∈ G.feasibleSet p, G.cost 0 xStar p ≤ G.cost 0 x p := by
  rw [G.isGNE_iff]
  constructor
  · rintro ⟨hxStar, hBR⟩
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    have hx0 : x 0 ∈ G.agentFeasibleSet 0 (opponentProfile xStar 0) p := by
      rw [G.mem_agentFeasibleSet_iff, combineProfile_singleAgent]; exact hx
    have hle := (hBR 0).cost_le hx0
    rwa [combineProfile_self_opponentProfile, combineProfile_singleAgent] at hle
  · rintro ⟨hxStar, hMin⟩
    refine ⟨hxStar, fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, G.isBestResponse_iff]
    refine ⟨G.mem_agentFeasibleSet_self hxStar 0, fun yi hyi ↦ ?_⟩
    rw [G.mem_agentFeasibleSet_iff] at hyi
    rw [combineProfile_self_opponentProfile]
    exact hMin _ hyi

/-- Equivalence between `G.IsGNE p xStar` for $N = 1$ and constrained global optimality
`IsMinOn (fun x ↦ G.cost 0 x p) (G.feasibleSet p) xStar`. -/
theorem isGNE_singleAgent_iff_isMinOn {n : Fin 1 → ℕ} {nP nG nH : ℕ}
    (G : ParametricGNEP 1 n nP nG nH) {p : ParamSpace nP} {xStar : JointSpace n} :
    G.IsGNE p xStar ↔
      xStar ∈ G.feasibleSet p ∧ IsMinOn (fun x ↦ G.cost 0 x p) (G.feasibleSet p) xStar :=
  G.isGNE_singleAgent_iff

/-- Single-agent Nikaido–Isoda optimality gap
$\nu(p, \theta_2) = J_0(\hat{x}(p, \theta_2), p) - J_0(x^\star(p), p)$. -/
def singleAgentNITerm {n : Fin 1 → ℕ} {nP nG nH : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP 1 n nP nG nH) (xStar : ParamSpace nP → JointSpace n)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) : ℝ :=
  G.cost 0 (xHat p θ₂) p - G.cost 0 (xStar p) p

theorem singleAgentNITerm_def {n : Fin 1 → ℕ} {nP nG nH : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP 1 n nP nG nH) (xStar : ParamSpace nP → JointSpace n)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (p : ParamSpace nP) (θ₂ : Θ₂) :
    G.singleAgentNITerm xStar xHat p θ₂ = G.cost 0 (xHat p θ₂) p - G.cost 0 (xStar p) p := rfl

/-- When $x^\star(p)$ is optimal at $p$, `G.niTerm xHat p θ₂ 0` equals
`G.singleAgentNITerm xStar xHat p θ₂`. -/
theorem niTerm_singleAgent_eq {n : Fin 1 → ℕ} {nP nG nH : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP 1 n nP nG nH) {xStar : ParamSpace nP → JointSpace n}
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) {p : ParamSpace nP} (θ₂ : Θ₂)
    (hxStar : G.IsGNE p (xStar p)) :
    G.niTerm xHat p θ₂ 0 = G.singleAgentNITerm xStar xHat p θ₂ := by
  rw [G.niTerm_apply, G.singleAgentNITerm_def,
    opponentProfile_singleAgent_eq (xHat p θ₂) (xStar p),
    G.valueFunction_eq_of_isBestResponse (hxStar.isBestResponse 0),
    combineProfile_self_opponentProfile]

/-- When $x^\star(p)$ is optimal at $p$, a feasible prediction $\hat{x}(p, \theta_2)$ has zero
`singleAgentNITerm` iff $\hat{x}(p, \theta_2)$ is optimal at $p$. -/
theorem singleAgentNITerm_eq_zero_iff_isGNE {n : Fin 1 → ℕ} {nP nG nH : ℕ} {Θ₂ : Type*}
    (G : ParametricGNEP 1 n nP nG nH) {xStar : ParamSpace nP → JointSpace n}
    {xHat : ParamSpace nP → Θ₂ → JointSpace n} {p : ParamSpace nP} {θ₂ : Θ₂}
    (hxStar : G.IsGNE p (xStar p)) (hFeas : xHat p θ₂ ∈ G.feasibleSet p) :
    G.singleAgentNITerm xStar xHat p θ₂ = 0 ↔ G.IsGNE p (xHat p θ₂) := by
  rw [G.singleAgentNITerm_def, sub_eq_zero, G.isGNE_singleAgent_iff]
  rw [G.isGNE_singleAgent_iff] at hxStar
  exact ⟨fun hEq ↦ ⟨hFeas, fun x hx ↦ hEq ▸ hxStar.2 x hx⟩,
    fun hOpt ↦ le_antisymm (hOpt.2 (xStar p) hxStar.1) (hxStar.2 (xHat p θ₂) hFeas)⟩

/-- Simplified single-agent multiparametric learning objective
$\ell^{\,c}_{\beta, \gamma}(\theta_2) + r_2(\theta_2) +
\frac{1}{M} \sum_{k=1}^M J_0(\hat{x}(p_k, \theta_2), p_k)$. -/
noncomputable def singleAgentLearningObjective {M : ℕ} {n : Fin 1 → ℕ} {nP nG nH : ℕ}
    {Θ₂ : Type*} (G : ParametricGNEP 1 n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (β γ : ℝ) (r2 : Θ₂ → ℝ) (θ₂ : Θ₂) : ℝ :=
  G.smoothConstraintPenalty pSample xHat β γ θ₂ + r2 θ₂ +
    (1 / (M : ℝ)) * ∑ k : Fin M, G.cost 0 (xHat (pSample k) θ₂) (pSample k)

theorem singleAgentLearningObjective_def {M : ℕ} {n : Fin 1 → ℕ} {nP nG nH : ℕ}
    {Θ₂ : Type*} (G : ParametricGNEP 1 n nP nG nH) (pSample : Fin M → ParamSpace nP)
    (xHat : ParamSpace nP → Θ₂ → JointSpace n) (β γ : ℝ) (r2 : Θ₂ → ℝ) (θ₂ : Θ₂) :
    G.singleAgentLearningObjective pSample xHat β γ r2 θ₂ =
      G.smoothConstraintPenalty pSample xHat β γ θ₂ + r2 θ₂ +
        (1 / (M : ℝ)) * ∑ k : Fin M, G.cost 0 (xHat (pSample k) θ₂) (pSample k) := rfl

/-- When $N = 1$ and $x^\star$ is an optimal solution map across the sampled parameters, the full
NI learning objective (with `G.valueFunction` and `niLossSum`) equals
`singleAgentLearningObjective` minus the $\theta_2$-independent optimal cost average. -/
theorem gneLearningObjective_eq_singleAgent_sub_const {M : ℕ} {n : Fin 1 → ℕ} {nP nG nH : ℕ}
    {Θ₂ : Type*} (G : ParametricGNEP 1 n nP nG nH) {pSample : Fin M → ParamSpace nP}
    {xStar : ParamSpace nP → JointSpace n} (xHat : ParamSpace nP → Θ₂ → JointSpace n)
    (β γ : ℝ) (r2 : Θ₂ → ℝ) (θ₂ : Θ₂)
    (hxStar : ∀ k, G.IsGNE (pSample k) (xStar (pSample k))) :
    G.gneLearningObjective pSample G.valueFunction xHat β γ r2 niLossSum θ₂ =
      G.singleAgentLearningObjective pSample xHat β γ r2 θ₂ -
        (1 / (M : ℝ)) * ∑ k : Fin M, G.cost 0 (xStar (pSample k)) (pSample k) := by
  rw [G.gneLearningObjective_def, G.singleAgentLearningObjective_def]
  have hSum : ∑ k : Fin M, niLossSum (G.approxNITerm G.valueFunction xHat (pSample k) θ₂) =
      (∑ k : Fin M, G.cost 0 (xHat (pSample k) θ₂) (pSample k)) -
        ∑ k : Fin M, G.cost 0 (xStar (pSample k)) (pSample k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [approxNITerm_valueFunction, niLossSum_def, Fin.sum_univ_one,
      G.niTerm_singleAgent_eq xHat θ₂ (hxStar k), G.singleAgentNITerm_def]
  rw [hSum]
  ring

/-- Global minimizer equivalence for single-agent multiparametric learning: on any $S \subseteq
\Theta_2$, `gneLearningObjective` (with `G.valueFunction` and `niLossSum`) and
`singleAgentLearningObjective` have identical global minimizers whenever optimal solutions exist at
the sampled parameters. -/
theorem isMinOn_gneLearningObjective_iff_singleAgent {M : ℕ} {n : Fin 1 → ℕ} {nP nG nH : ℕ}
    {Θ₂ : Type*} (G : ParametricGNEP 1 n nP nG nH) {pSample : Fin M → ParamSpace nP}
    {xStar : ParamSpace nP → JointSpace n} (xHat : ParamSpace nP → Θ₂ → JointSpace n)
    (β γ : ℝ) (r2 : Θ₂ → ℝ) (S : Set Θ₂) (θ₂Star : Θ₂)
    (hxStar : ∀ k, G.IsGNE (pSample k) (xStar (pSample k))) :
    IsMinOn (G.gneLearningObjective pSample G.valueFunction xHat β γ r2 niLossSum) S θ₂Star ↔
      IsMinOn (G.singleAgentLearningObjective pSample xHat β γ r2) S θ₂Star := by
  constructor <;> intro hMin θ₂ hθ₂
  · have h := hMin hθ₂
    change G.gneLearningObjective pSample G.valueFunction xHat β γ r2 niLossSum θ₂Star ≤
      G.gneLearningObjective pSample G.valueFunction xHat β γ r2 niLossSum θ₂ at h
    rw [G.gneLearningObjective_eq_singleAgent_sub_const xHat β γ r2 θ₂Star hxStar,
      G.gneLearningObjective_eq_singleAgent_sub_const xHat β γ r2 θ₂ hxStar] at h
    change G.singleAgentLearningObjective pSample xHat β γ r2 θ₂Star ≤
      G.singleAgentLearningObjective pSample xHat β γ r2 θ₂
    linarith
  · have h := hMin hθ₂
    change G.singleAgentLearningObjective pSample xHat β γ r2 θ₂Star ≤
      G.singleAgentLearningObjective pSample xHat β γ r2 θ₂ at h
    change G.gneLearningObjective pSample G.valueFunction xHat β γ r2 niLossSum θ₂Star ≤
      G.gneLearningObjective pSample G.valueFunction xHat β γ r2 niLossSum θ₂
    rw [G.gneLearningObjective_eq_singleAgent_sub_const xHat β γ r2 θ₂Star hxStar,
      G.gneLearningObjective_eq_singleAgent_sub_const xHat β γ r2 θ₂ hxStar]
    linarith

/-- Decoupled $N$-agent game characterization: if each agent's cost depends only on $x_i$ and the
shared feasible set factors as $\prod_{i=1}^N \mathcal{X}_i(p)$, then $x^\star$ is a GNE at $p$ iff
each $x_i^\star$ independently minimizes its local cost over $\mathcal{X}_i(p)$. -/
theorem isGNE_decoupled_iff {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}
    (G : ParametricGNEP N n nP nG nH)
    {costLoc : ∀ i : Fin N, AgentSpace n i → ParamSpace nP → ℝ}
    {feasLoc : ∀ i : Fin N, ParamSpace nP → Set (AgentSpace n i)}
    (hCost : ∀ i x p, G.cost i x p = costLoc i (x i) p)
    (hFeas : ∀ p x, x ∈ G.feasibleSet p ↔ ∀ i, x i ∈ feasLoc i p)
    {p : ParamSpace nP} {xStar : JointSpace n} :
    G.IsGNE p xStar ↔
      ∀ i, xStar i ∈ feasLoc i p ∧
        ∀ yi ∈ feasLoc i p, costLoc i (xStar i) p ≤ costLoc i yi p := by
  rw [G.isGNE_iff, hFeas p xStar]
  constructor
  · rintro ⟨hxStar, hBR⟩ i
    refine ⟨hxStar i, fun yi hyi ↦ ?_⟩
    have hyiMem : yi ∈ G.agentFeasibleSet i (opponentProfile xStar i) p := by
      rw [G.mem_agentFeasibleSet_iff, hFeas]
      intro j
      by_cases hj : j = i
      · subst hj; rwa [combineProfile_self]
      · rw [combineProfile_of_ne _ _ hj, opponentProfile_apply]; exact hxStar j
    have hle := (hBR i).cost_le hyiMem
    rwa [combineProfile_self_opponentProfile, hCost, hCost, combineProfile_self] at hle
  · intro hOpt
    refine ⟨fun i ↦ (hOpt i).1, fun i ↦ ?_⟩
    rw [G.isBestResponse_iff]
    have hxFeas : xStar ∈ G.feasibleSet p := (hFeas p xStar).mpr fun j ↦ (hOpt j).1
    refine ⟨G.mem_agentFeasibleSet_self hxFeas i, fun yi hyi ↦ ?_⟩
    rw [G.mem_agentFeasibleSet_iff, hFeas] at hyi
    rw [combineProfile_self_opponentProfile, hCost, hCost, combineProfile_self]
    exact (hOpt i).2 yi (by simpa using hyi i)

end ParametricGNEP

/-! ### Training Sample Sanity Check -/

section SampleInstantiation

/-- Continuum family of training samples for the coupled two-player benchmark
`coupledQuadraticBenchmark` along its parametric equilibrium $x^\star(p) = (p, p)$. -/
noncomputable def coupledQuadraticSample (p : ParamSpace 1) :
    TrainingSample (fun _ : Fin 2 ↦ 1) 1 where
  decision := coupledQuadraticEquilibrium p
  param := p
  bestValue :=
    WithLp.toLp 2 fun i ↦ coupledQuadraticBenchmark.cost i (coupledQuadraticEquilibrium p) p

/-- For every parameter $p \in [-1/2, 1/2]$ in `coupledQuadraticBenchmark.paramSet`,
`coupledQuadraticSample p` satisfies `IsWellPosedSample`. -/
theorem coupledQuadraticSample_isWellPosedSample {p : ParamSpace 1}
    (hp : p ∈ coupledQuadraticBenchmark.paramSet) :
    coupledQuadraticBenchmark.IsWellPosedSample (coupledQuadraticSample p) := by
  have hGNE := coupledQuadraticBenchmark_isParametricGNE p hp
  refine coupledQuadraticBenchmark.isWellPosedSample_of_feasible_of_isBestResponse
    hGNE.mem_feasibleSet (fun i ↦ hGNE.isBestResponse i) (fun i ↦ ?_)
  dsimp only [coupledQuadraticSample]
  rw [combineProfile_self_opponentProfile]

/-- Any sample family drawn from `coupledQuadraticBenchmark.paramSet` forms a consistent
multi-agent training dataset `IsConsistentSampleFamily`. -/
theorem coupledQuadraticSample_isConsistentSampleFamily {M : ℕ} {pSample : Fin M → ParamSpace 1}
    (hp : ∀ k, pSample k ∈ coupledQuadraticBenchmark.paramSet) :
    coupledQuadraticBenchmark.IsConsistentSampleFamily
      (fun k ↦ coupledQuadraticSample (pSample k)) :=
  fun k ↦ coupledQuadraticSample_isWellPosedSample (hp k)

/-- Infeasible decision sample $x_k = (2, 2) \notin [-1, 1]^2$ at $p_k = 0$ with junk value vector
$\bar{J}_k = 0$ matching `sInf ∅ = 0` on empty unilateral slices of
`coupledQuadraticBenchmark`. -/
def coupledQuadraticEmptySliceSample : TrainingSample (fun _ : Fin 2 ↦ 1) 1 where
  decision := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (2 : ℝ)
  param := 0
  bestValue := 0

/-- Although `coupledQuadraticBenchmark.feasibleSet 0` is nonempty and $\bar{J}_k = 0$ matches the
totalized `sInf ∅ = 0` value on empty slices, `coupledQuadraticEmptySliceSample` is rejected by
`IsWellPosedSample`. -/
theorem not_isWellPosedSample_coupledQuadraticEmptySliceSample :
    coupledQuadraticBenchmark.agentFeasibleSet 0
        (opponentProfile coupledQuadraticEmptySliceSample.decision 0)
        coupledQuadraticEmptySliceSample.param = ∅ ∧
      ¬ coupledQuadraticBenchmark.IsWellPosedSample coupledQuadraticEmptySliceSample := by
  have hEmpty : coupledQuadraticBenchmark.agentFeasibleSet 0
      (opponentProfile coupledQuadraticEmptySliceSample.decision 0)
      coupledQuadraticEmptySliceSample.param = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun xi hxi ↦ ?_
    have h2 : combineProfile xi (opponentProfile coupledQuadraticEmptySliceSample.decision 0) 1 0 -
        1 ≤ 0 := ((coupledQuadraticBenchmark.mem_feasibleSet_iff).mp
      ((coupledQuadraticBenchmark.mem_agentFeasibleSet_iff).mp hxi)).1 2
    rw [combineProfile_of_ne _ _ (by decide), opponentProfile_apply] at h2
    simp [coupledQuadraticEmptySliceSample] at h2
  exact ⟨hEmpty,
    coupledQuadraticBenchmark.not_isWellPosedSample_of_agentFeasibleSet_empty 0 hEmpty⟩

end SampleInstantiation

end Papers.arxiv_2605_28757
