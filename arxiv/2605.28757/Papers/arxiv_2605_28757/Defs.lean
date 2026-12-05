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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparametric Generalized Nash Equilibrium Problems and Nikaido–Isoda Gap Function

This module formalizes under standard Lean axioms the canonical Euclidean decision and parameter
spaces, parametric generalized Nash equilibrium problems (GNEPs) with shared inequality and
equality coupling constraints, unilateral best-response mappings and optimal value functions, and
the Nikaido–Isoda (NI) gap function characterization of generalized Nash equilibria.

## Mathematical overview

An $N$-agent parametric generalized Nash equilibrium problem specifies:
- individual Euclidean decision spaces $\mathbb{R}^{n_i}$ (`AgentSpace n i`), assembled into the
  $L^2$-product joint decision space $\prod_{i=1}^N \mathbb{R}^{n_i} \simeq \mathbb{R}^{n_x}$
  (`JointSpace n`, with $n_x = \sum_{i=1}^N n_i$ witnessed isometrically by
  `flattenJointSpaceEquiv`) and per-agent opponent spaces $\prod_{j \neq i} \mathbb{R}^{n_j}$
  (`OpponentSpace n i`);
- a Euclidean parameter space $\mathbb{R}^{n_p}$ (`ParamSpace nP`) and parameter domain
  $\mathcal{P} \subseteq \mathbb{R}^{n_p}$;
- agent cost functions $J_i : \mathbb{R}^{n_x} \times \mathbb{R}^{n_p} \to \mathbb{R}$ together
  with shared coupling inequality constraints $g(x, p) \le 0$ in $\mathbb{R}^{n_g}$ and equality
  constraints $h(x, p) = 0$ in $\mathbb{R}^{n_h}$ (`ParametricGNEP`).

Given opponent decisions $x_{-i}$ and parameter $p$, agent $i$ minimizes $x_i \mapsto
J_i(x_i, x_{-i}, p)$ over the unilateral slice $\{x_i \mid (x_i, x_{-i}) \in X(p)\}$
(`ParametricGNEP.agentFeasibleSet`), inducing the best-response predicate
`ParametricGNEP.IsBestResponse`, best-response set `ParametricGNEP.bestResponseSet`, and optimal
value function $\bar{J}_i(x_{-i}, p)$ (`ParametricGNEP.valueFunction`). A joint strategy $x^\star$
is a generalized Nash equilibrium at $p$ (`ParametricGNEP.IsGNE`) if $x^\star \in X(p)$ and every
agent's component $x_i^\star$ is a best response to $x_{-i}^\star$.

On the shared feasible set $X(p)$, the Nikaido–Isoda gap function
$\mathrm{NI}(x, p) = \sum_{i=1}^N (J_i(x, p) - \bar{J}_i(x_{-i}, p))$
(`ParametricGNEP.nikaidoIsodaGap`, along with its explicit best-response-selection counterpart
`ParametricGNEP.nikaidoIsodaGapWithBR`) is non-negative and vanishes at $x \in X(p)$ if and only
if $x$ is a generalized Nash equilibrium. Consequently, whenever a GNE exists at $p$, the set of
GNEs at $p$ coincides with the set of global minimizers of $\mathrm{NI}(\cdot, p)$ over $X(p)$.

## Main declarations

- `Papers.arxiv_2605_28757.AgentSpace`, `Papers.arxiv_2605_28757.JointSpace`,
  `Papers.arxiv_2605_28757.OpponentSpace`, `Papers.arxiv_2605_28757.ParamSpace`: canonical
  Euclidean decision and parameter spaces.
- `Papers.arxiv_2605_28757.opponentProfile`, `Papers.arxiv_2605_28757.combineProfile`,
  `Papers.arxiv_2605_28757.updateAgent`, `Papers.arxiv_2605_28757.splitAgentEquiv`,
  `Papers.arxiv_2605_28757.flattenJointSpaceEquiv`: unilateral profile decomposition, updates,
  continuity, inner-product/norm identities, and linear isometric equivalences.
- `Papers.arxiv_2605_28757.ParametricGNEP`: parametric GNEP data with shared inequality and
  equality constraints.
- `Papers.arxiv_2605_28757.ParametricGNEP.feasibleSet`,
  `Papers.arxiv_2605_28757.ParametricGNEP.agentFeasibleSet`,
  `Papers.arxiv_2605_28757.ParametricGNEP.IsBestResponse`,
  `Papers.arxiv_2605_28757.ParametricGNEP.bestResponseSet`,
  `Papers.arxiv_2605_28757.ParametricGNEP.valueFunction`,
  `Papers.arxiv_2605_28757.ParametricGNEP.IsGNE`,
  `Papers.arxiv_2605_28757.ParametricGNEP.IsParametricGNE`: feasible sets, best responses,
  guarded `sInf` value-function API, and GNE predicates.
- `Papers.arxiv_2605_28757.ParametricGNEP.agentNIGap`,
  `Papers.arxiv_2605_28757.ParametricGNEP.nikaidoIsodaGap`,
  `Papers.arxiv_2605_28757.ParametricGNEP.nikaidoIsodaGapWithBR`,
  `Papers.arxiv_2605_28757.ParametricGNEP.nikaidoIsodaGap_nonneg`,
  `Papers.arxiv_2605_28757.ParametricGNEP.isGNE_iff_feasible_and_nikaidoIsodaGap_eq_zero`,
  `Papers.arxiv_2605_28757.ParametricGNEP.isMinOn_nikaidoIsodaGap_iff_isGNE`: Nikaido–Isoda gap
  non-negativity, zero-gap characterization, and constrained minimization characterization of GNEs.
- `Papers.arxiv_2605_28757.coupledQuadraticBenchmark`: concrete two-player coupled parametric
  GNEP sanity check verifying parametric GNE optimality and positive NI gap off equilibrium.

## Source correspondence

Anchored to `main.tex` (arXiv:2605.28757):
- Section 1.1 ("Notation", lines 158–160) & Section 2 (`\label{sec:problem_formulation}`, lines
  161–168): `AgentSpace`, `JointSpace`, `OpponentSpace`, `ParamSpace`, `opponentProfile`,
  `combineProfile`, `updateAgent`, `splitAgentEquiv`, `flattenJointSpaceEquiv`,
  `finrank_jointSpace`, `ParametricGNEP`.
- `\label{eq:GNEP-parametric}`,
  `\label{eq:GNE}` (lines 169–194): `ParametricGNEP.feasibleSet`,
  `ParametricGNEP.agentFeasibleSet`, `ParametricGNEP.IsBestResponse`,
  `ParametricGNEP.bestResponseSet`, `ParametricGNEP.valueFunction`,
  `ParametricGNEP.valueFunction_eq_of_isBestResponse`, `ParametricGNEP.IsGNE`,
  `ParametricGNEP.IsParametricGNE`, `ParametricGNEP.isGNE_of_fixedPoint_bestResponse`.
- Section 3 opening (`\label{sec:learning_problem}`, lines 204–212 & 244–248):
  `ParametricGNEP.agentNIGap`,
  `ParametricGNEP.nikaidoIsodaGap`, `ParametricGNEP.nikaidoIsodaGapWithBR`,
  `ParametricGNEP.nikaidoIsodaGap_nonneg`, `ParametricGNEP.nikaidoIsodaGapWithBR_nonneg`,
  `ParametricGNEP.isGNE_iff_feasible_and_nikaidoIsodaGap_eq_zero`,
  `ParametricGNEP.isGNE_iff_feasible_and_nikaidoIsodaGapWithBR_eq_zero`,
  `ParametricGNEP.isMinOn_nikaidoIsodaGap_iff_isGNE`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28757

/-! ### Canonical Euclidean Decision and Parameter Spaces -/

section Spaces

/-- Decision space $\mathbb{R}^{n_i}$ of agent $i$, equipped with the Euclidean $L^2$ norm and
inner product. -/
abbrev AgentSpace {N : ℕ} (n : Fin N → ℕ) (i : Fin N) : Type :=
  EuclideanSpace ℝ (Fin (n i))

/-- Joint decision space $\prod_{i} \mathbb{R}^{n_i}$ collecting all $N$ agents' decision vectors,
equipped with the Euclidean $L^2$ product structure. -/
abbrev JointSpace {N : ℕ} (n : Fin N → ℕ) : Type :=
  PiLp 2 (fun i : Fin N ↦ AgentSpace n i)

/-- Opponent decision space $\prod_{j \neq i} \mathbb{R}^{n_j}$ collecting the decision variables
of all agents other than agent $i$, equipped with the Euclidean $L^2$ product structure. -/
abbrev OpponentSpace {N : ℕ} (n : Fin N → ℕ) (i : Fin N) : Type :=
  PiLp 2 (fun j : {j : Fin N // j ≠ i} ↦ AgentSpace n j.1)

/-- Parameter space $\mathbb{R}^{n_p}$ equipped with the Euclidean $L^2$ norm and inner product. -/
abbrev ParamSpace (nP : ℕ) : Type :=
  EuclideanSpace ℝ (Fin nP)

/-- Extracts the opponent decision profile $x_{-i} = (x_j)_{j \neq i}$ of agent $i$ from a joint
decision profile $x$. -/
def opponentProfile {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N) : OpponentSpace n i :=
  WithLp.toLp 2 (fun j : {j : Fin N // j ≠ i} ↦ x j.1)

/-- Definitional unfolding of `opponentProfile`. -/
theorem opponentProfile_def {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N) :
    opponentProfile x i = WithLp.toLp 2 (fun j : {j : Fin N // j ≠ i} ↦ x j.1) :=
  rfl

/-- Coordinate evaluation of `opponentProfile` at an opponent index $j \neq i$. -/
@[simp, grind =]
theorem opponentProfile_apply {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (j : {j : Fin N // j ≠ i}) :
    opponentProfile x i j = x j.1 :=
  rfl

/-- Assembles agent $i$'s decision vector $x_i$ and opponent profile $x_{-i}$ into a joint decision
profile $(x_i, x_{-i}) \in \prod_j \mathbb{R}^{n_j}$. -/
def combineProfile {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi : AgentSpace n i) (xOpp : OpponentSpace n i) : JointSpace n :=
  WithLp.toLp 2 (fun j ↦ if h : j = i then h ▸ xi else xOpp ⟨j, h⟩)

/-- Definitional unfolding of `combineProfile`. -/
theorem combineProfile_def {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi : AgentSpace n i) (xOpp : OpponentSpace n i) :
    combineProfile xi xOpp = WithLp.toLp 2 (fun j ↦ if h : j = i then h ▸ xi else xOpp ⟨j, h⟩) :=
  rfl

/-- Evaluating `combineProfile xi xOpp` at agent $i$ recovers $x_i$. -/
@[simp, grind =]
theorem combineProfile_self {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi : AgentSpace n i) (xOpp : OpponentSpace n i) :
    combineProfile xi xOpp i = xi := by
  simp [combineProfile]

/-- Evaluating `combineProfile xi xOpp` at any agent $j \neq i$ recovers $x_{-i, j}$. -/
@[simp, grind =]
theorem combineProfile_of_ne {N : ℕ} {n : Fin N → ℕ} {i j : Fin N}
    (xi : AgentSpace n i) (xOpp : OpponentSpace n i) (hj : j ≠ i) :
    combineProfile xi xOpp j = xOpp ⟨j, hj⟩ := by
  simp [combineProfile, hj]

/-- Unilaterally replaces agent $i$'s component in a joint profile $x$ with $x_i$. -/
def updateAgent {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (xi : AgentSpace n i) : JointSpace n :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp x) i xi)

/-- Definitional unfolding of `updateAgent`. -/
theorem updateAgent_def {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (xi : AgentSpace n i) :
    updateAgent x i xi = WithLp.toLp 2 (Function.update (WithLp.ofLp x) i xi) :=
  rfl

/-- Evaluating `updateAgent x i xi` at agent $i$ yields the updated component $x_i$. -/
@[simp, grind =]
theorem updateAgent_self {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (xi : AgentSpace n i) :
    updateAgent x i xi i = xi := by
  simp [updateAgent]

/-- Evaluating `updateAgent x i xi` at any other agent $j \neq i$ preserves $x_j$. -/
@[simp, grind =]
theorem updateAgent_of_ne {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) {i j : Fin N}
    (xi : AgentSpace n i) (hj : j ≠ i) :
    updateAgent x i xi j = x j := by
  simp [updateAgent, hj]

/-- Assembling $x_i$ with `opponentProfile x i` coincides with unilaterally updating agent $i$'s
component in $x$. -/
theorem combineProfile_eq_updateAgent {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (xi : AgentSpace n i) :
    combineProfile xi (opponentProfile x i) = updateAgent x i xi := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Recombining agent $i$'s own component $x_i$ with its opponent profile $x_{-i}$ reconstructs
$x$. -/
@[simp, grind =]
theorem combineProfile_self_opponentProfile {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n)
    (i : Fin N) :
    combineProfile (x i) (opponentProfile x i) = x := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Extracting agent $i$'s opponent profile after `combineProfile xi xOpp` recovers `xOpp`. -/
@[simp, grind =]
theorem opponentProfile_combineProfile {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi : AgentSpace n i) (xOpp : OpponentSpace n i) :
    opponentProfile (combineProfile xi xOpp) i = xOpp := by
  ext j
  simp [j.2]

/-- Unilaterally updating agent $i$ leaves agent $i$'s opponent profile unchanged. -/
@[simp, grind =]
theorem opponentProfile_updateAgent_self {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (xi : AgentSpace n i) :
    opponentProfile (updateAgent x i xi) i = opponentProfile x i := by
  ext j
  simp [j.2]

/-- Updating agent $i$'s decision to its existing component $x_i$ leaves $x$ unchanged. -/
@[simp, grind =]
theorem updateAgent_eq_self {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N) :
    updateAgent x i (x i) = x := by
  rw [← combineProfile_eq_updateAgent, combineProfile_self_opponentProfile]

/-- Consecutive unilateral updates to the same agent $i$ collapse to the second update. -/
@[simp, grind =]
theorem updateAgent_updateAgent {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (xi yi : AgentSpace n i) :
    updateAgent (updateAgent x i xi) i yi = updateAgent x i yi := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

@[simp, grind =]
theorem opponentProfile_zero {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    opponentProfile (0 : JointSpace n) i = 0 := by
  ext j
  simp

@[simp, grind =]
theorem opponentProfile_add {N : ℕ} {n : Fin N → ℕ} (x y : JointSpace n) (i : Fin N) :
    opponentProfile (x + y) i = opponentProfile x i + opponentProfile y i := by
  ext j
  simp

@[simp, grind =]
theorem opponentProfile_sub {N : ℕ} {n : Fin N → ℕ} (x y : JointSpace n) (i : Fin N) :
    opponentProfile (x - y) i = opponentProfile x i - opponentProfile y i := by
  ext j
  simp

@[simp, grind =]
theorem opponentProfile_neg {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N) :
    opponentProfile (-x) i = -opponentProfile x i := by
  ext j
  simp

@[simp, grind =]
theorem opponentProfile_smul {N : ℕ} {n : Fin N → ℕ} (c : ℝ) (x : JointSpace n) (i : Fin N) :
    opponentProfile (c • x) i = c • opponentProfile x i := by
  ext j
  simp

@[simp, grind =]
theorem combineProfile_zero_zero {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    combineProfile (0 : AgentSpace n i) (0 : OpponentSpace n i) = 0 := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Assembling unilateral and opponent profiles commutes with coordinatewise addition. -/
theorem combineProfile_add {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi yi : AgentSpace n i) (xOpp yOpp : OpponentSpace n i) :
    combineProfile (xi + yi) (xOpp + yOpp) =
      combineProfile xi xOpp + combineProfile yi yOpp := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Assembling unilateral and opponent profiles commutes with coordinatewise subtraction. -/
theorem combineProfile_sub {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi yi : AgentSpace n i) (xOpp yOpp : OpponentSpace n i) :
    combineProfile (xi - yi) (xOpp - yOpp) =
      combineProfile xi xOpp - combineProfile yi yOpp := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Assembling unilateral and opponent profiles commutes with real scalar multiplication. -/
theorem combineProfile_smul {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (c : ℝ) (xi : AgentSpace n i) (xOpp : OpponentSpace n i) :
    combineProfile (c • xi) (c • xOpp) = c • combineProfile xi xOpp := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- Squared Euclidean norm on `JointSpace n` decomposes as the sum of squared agent norms. -/
theorem norm_sq_eq_sum {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) :
    ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ x

/-- Squared Euclidean norm on `OpponentSpace n i` equals the sum of squared norms over
$j \neq i$. -/
theorem norm_sq_opponentProfile {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N) :
    ‖opponentProfile x i‖ ^ 2 = ∑ j : {j : Fin N // j ≠ i}, ‖x j.1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Orthogonal decomposition of the squared norm of a joint profile into agent $i$ and its
opponents. -/
theorem norm_sq_eq_add_norm_sq_opponentProfile {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n)
    (i : Fin N) :
    ‖x‖ ^ 2 = ‖x i‖ ^ 2 + ‖opponentProfile x i‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_opponentProfile, Fintype.sum_eq_add_sum_subtype_ne _ i]

/-- Squared Euclidean norm of `combineProfile xi xOpp` equals `‖xi‖ ^ 2 + ‖xOpp‖ ^ 2`. -/
theorem norm_sq_combineProfile {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi : AgentSpace n i) (xOpp : OpponentSpace n i) :
    ‖combineProfile xi xOpp‖ ^ 2 = ‖xi‖ ^ 2 + ‖xOpp‖ ^ 2 := by
  rw [norm_sq_eq_add_norm_sq_opponentProfile (combineProfile xi xOpp) i, combineProfile_self,
    opponentProfile_combineProfile]

/-- Each agent's Euclidean norm is bounded above by the joint Euclidean norm. -/
theorem norm_agent_le_norm {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N) :
    ‖x i‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_add_norm_sq_opponentProfile x i]
  linarith [sq_nonneg ‖opponentProfile x i‖]

/-- The opponent profile's Euclidean norm is bounded above by the joint Euclidean norm. -/
theorem norm_opponentProfile_le {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N) :
    ‖opponentProfile x i‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_add_norm_sq_opponentProfile x i]
  linarith [sq_nonneg ‖x i‖]

/-- Squared norm of a unilateral deviation equals the squared norm in agent $i$'s space. -/
theorem norm_sq_updateAgent_sub_self {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (yi : AgentSpace n i) :
    ‖updateAgent x i yi - x‖ ^ 2 = ‖yi - x i‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

/-- Norm of a unilateral deviation equals the norm of the deviation in agent $i$'s space. -/
@[simp, grind =]
theorem norm_updateAgent_sub_self {N : ℕ} {n : Fin N → ℕ} (x : JointSpace n) (i : Fin N)
    (yi : AgentSpace n i) :
    ‖updateAgent x i yi - x‖ = ‖yi - x i‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_updateAgent_sub_self]

/-- Inner product on `JointSpace n` decomposes as the sum of agent inner products. -/
theorem inner_eq_sum {N : ℕ} {n : Fin N → ℕ} (x y : JointSpace n) :
    inner ℝ x y = ∑ i, inner ℝ (x i) (y i) :=
  PiLp.inner_apply x y

/-- Inner product of two combined profiles splits across agent $i$ and `OpponentSpace n i`. -/
theorem inner_combineProfile {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi yi : AgentSpace n i) (xOpp yOpp : OpponentSpace n i) :
    inner ℝ (combineProfile xi xOpp) (combineProfile yi yOpp) =
      inner ℝ xi yi + inner ℝ xOpp yOpp := by
  rw [inner_eq_sum (combineProfile xi xOpp) (combineProfile yi yOpp),
    Fintype.sum_eq_add_sum_subtype_ne _ i, PiLp.inner_apply xOpp yOpp, combineProfile_self,
    combineProfile_self]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [combineProfile_of_ne _ _ j.2, combineProfile_of_ne _ _ j.2]

/-- Inner product of any joint vector $u$ against a unilateral deviation `updateAgent x i yi - x`
isolates agent $i$'s component. -/
@[simp, grind =]
theorem inner_updateAgent_sub_self {N : ℕ} {n : Fin N → ℕ} (u x : JointSpace n) (i : Fin N)
    (yi : AgentSpace n i) :
    inner ℝ u (updateAgent x i yi - x) = inner ℝ (u i) (yi - x i) := by
  rw [inner_eq_sum, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

/-- Inner product of any joint vector $u$ against `x - updateAgent x i yi` isolates agent $i$'s
component. -/
theorem inner_sub_updateAgent_self {N : ℕ} {n : Fin N → ℕ} (u x : JointSpace n) (i : Fin N)
    (yi : AgentSpace n i) :
    inner ℝ u (x - updateAgent x i yi) = inner ℝ (u i) (x i - yi) := by
  rw [inner_eq_sum, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

/-- Continuity of `opponentProfile` in the joint decision vector. -/
theorem continuous_opponentProfile {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    Continuous (fun x : JointSpace n ↦ opponentProfile x i) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  exact PiLp.continuous_apply 2 _ j.1

/-- Composition helper for continuity of `opponentProfile`. -/
theorem continuous_opponentProfile_comp {X : Type*} [TopologicalSpace X] {N : ℕ} {n : Fin N → ℕ}
    {f : X → JointSpace n} (hf : Continuous f) (i : Fin N) :
    Continuous (fun z ↦ opponentProfile (f z) i) :=
  (continuous_opponentProfile i).comp hf

/-- Joint continuity of `combineProfile` on `AgentSpace n i × OpponentSpace n i`. -/
theorem continuous_combineProfile {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    Continuous (fun p : AgentSpace n i × OpponentSpace n i ↦ combineProfile p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj
    simpa [combineProfile] using continuous_fst
  · simp only [hj, ↓reduceDIte]
    exact (PiLp.continuous_apply 2 (fun k : {k : Fin N // k ≠ i} ↦ AgentSpace n k.1)
      ⟨j, hj⟩).comp continuous_snd

/-- Two-argument composition helper for continuity of `combineProfile`. -/
theorem continuous_combineProfile_comp {X : Type*} [TopologicalSpace X] {N : ℕ} {n : Fin N → ℕ}
    {i : Fin N} {f : X → AgentSpace n i} {g : X → OpponentSpace n i}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ combineProfile (f z) (g z)) :=
  (continuous_combineProfile i).comp (hf.prodMk hg)

/-- Continuity of `combineProfile` in agent $i$'s decision for a fixed opponent profile. -/
theorem continuous_combineProfile_left {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xOpp : OpponentSpace n i) :
    Continuous (fun xi : AgentSpace n i ↦ combineProfile xi xOpp) :=
  continuous_combineProfile_comp continuous_id continuous_const

/-- Continuity of `combineProfile` in the opponent profile for a fixed agent decision. -/
theorem continuous_combineProfile_right {N : ℕ} {n : Fin N → ℕ} {i : Fin N}
    (xi : AgentSpace n i) :
    Continuous (fun xOpp : OpponentSpace n i ↦ combineProfile xi xOpp) :=
  continuous_combineProfile_comp continuous_const continuous_id

/-- Joint continuity of `updateAgent` on `JointSpace n × AgentSpace n i`. -/
theorem continuous_updateAgent {N : ℕ} {n : Fin N → ℕ} (i : Fin N) :
    Continuous (fun p : JointSpace n × AgentSpace n i ↦ updateAgent p.1 i p.2) := by
  have hEq : (fun p : JointSpace n × AgentSpace n i ↦ updateAgent p.1 i p.2) =
      fun p ↦ combineProfile p.2 (opponentProfile p.1 i) := by
    ext p j
    rw [combineProfile_eq_updateAgent]
  rw [hEq]
  exact continuous_combineProfile_comp continuous_snd
    (continuous_opponentProfile_comp continuous_fst i)

/-- Two-argument composition helper for continuity of `updateAgent`. -/
theorem continuous_updateAgent_comp {X : Type*} [TopologicalSpace X] {N : ℕ} {n : Fin N → ℕ}
    {i : Fin N} {f : X → JointSpace n} {g : X → AgentSpace n i}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z ↦ updateAgent (f z) i (g z)) :=
  (continuous_updateAgent i).comp (hf.prodMk hg)

/-- Linear isometric equivalence splitting `JointSpace n` into agent $i$'s space and its opponent
space equipped with the $L^2$ product norm. -/
noncomputable def splitAgentEquiv {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    JointSpace n ≃ₗᵢ[ℝ] WithLp 2 (AgentSpace n i × OpponentSpace n i) where
  toFun x := WithLp.toLp 2 (x i, opponentProfile x i)
  invFun p := combineProfile p.fst p.snd
  left_inv x := combineProfile_self_opponentProfile x i
  right_inv p :=
    WithLp.ofLp_injective 2 <|
      Prod.ext (combineProfile_self _ _) (opponentProfile_combineProfile _ _)
  map_add' x y :=
    WithLp.ofLp_injective 2 <| Prod.ext rfl (opponentProfile_add x y i)
  map_smul' c x :=
    WithLp.ofLp_injective 2 <| Prod.ext rfl (opponentProfile_smul c x i)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_sq_eq_add_norm_sq_opponentProfile x i]
    rfl

@[simp, grind =]
theorem splitAgentEquiv_apply {N : ℕ} (n : Fin N → ℕ) (i : Fin N) (x : JointSpace n) :
    splitAgentEquiv n i x = WithLp.toLp 2 (x i, opponentProfile x i) :=
  rfl

@[simp, grind =]
theorem splitAgentEquiv_symm_apply {N : ℕ} (n : Fin N → ℕ) (i : Fin N)
    (p : WithLp 2 (AgentSpace n i × OpponentSpace n i)) :
    (splitAgentEquiv n i).symm p = combineProfile p.fst p.snd :=
  rfl

/-- Linear isometric equivalence flattening the block-structured joint decision space
`JointSpace n` onto the flat Euclidean space $\mathbb{R}^{\sum_i n_i}$. -/
noncomputable def flattenJointSpaceEquiv {N : ℕ} (n : Fin N → ℕ) :
    JointSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (∑ i, n i)) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (i : Fin N) (_ : Fin (n i)) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSigmaFinEquiv)

/-- The real vector space dimension of `JointSpace n` equals the total decision dimension
$n_x = \sum_{i=1}^N n_i$. -/
theorem finrank_jointSpace {N : ℕ} (n : Fin N → ℕ) :
    Module.finrank ℝ (JointSpace n) = ∑ i, n i := by
  rw [(flattenJointSpaceEquiv n).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

end Spaces

/-! ### Parametric Generalized Nash Equilibrium Problem -/

/-- Data of an $N$-agent parametric generalized Nash equilibrium problem with agent dimensions `n`,
parameter dimension `nP`, shared inequality constraint dimension `nG`, and shared equality
constraint dimension `nH`. -/
@[ext]
structure ParametricGNEP (N : ℕ) (n : Fin N → ℕ) (nP nG nH : ℕ) where
  /-- Individual cost function $J_i(x, p)$ of each agent $i \in \{0, \dots, N - 1\}$. -/
  cost : Fin N → JointSpace n → ParamSpace nP → ℝ
  /-- Shared inequality constraint map $g(x, p) \in \mathbb{R}^{n_g}$ imposing $g_j(x, p) \le 0$. -/
  ineqConstr : JointSpace n → ParamSpace nP → EuclideanSpace ℝ (Fin nG)
  /-- Shared equality constraint map $h(x, p) \in \mathbb{R}^{n_h}$ imposing $h_t(x, p) = 0$. -/
  eqConstr : JointSpace n → ParamSpace nP → EuclideanSpace ℝ (Fin nH)
  /-- Admissible parameter domain $\mathcal{P} \subseteq \mathbb{R}^{n_p}$. -/
  paramSet : Set (ParamSpace nP)

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- Shared feasible joint decision set
$X(p) = \{x \in \mathbb{R}^{n_x} \mid g(x, p) \le 0 \text{ and } h(x, p) = 0\}$ at parameter $p$. -/
def feasibleSet (G : ParametricGNEP N n nP nG nH) (p : ParamSpace nP) : Set (JointSpace n) :=
  {x | (∀ j, G.ineqConstr x p j ≤ 0) ∧ (∀ t, G.eqConstr x p t = 0)}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def (G : ParametricGNEP N n nP nG nH) (p : ParamSpace nP) :
    G.feasibleSet p = {x | (∀ j, G.ineqConstr x p j ≤ 0) ∧ (∀ t, G.eqConstr x p t = 0)} :=
  rfl

/-- Membership characterization for the shared feasible set `G.feasibleSet p`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    {x : JointSpace n} :
    x ∈ G.feasibleSet p ↔ (∀ j, G.ineqConstr x p j ≤ 0) ∧ (∀ t, G.eqConstr x p t = 0) :=
  Iff.rfl

/-- Unilateral feasible decision slice $\{x_i \in \mathbb{R}^{n_i} \mid (x_i, x_{-i}) \in X(p)\}$
available to agent $i$ given opponent profile $x_{-i}$ and parameter $p$. -/
def agentFeasibleSet (G : ParametricGNEP N n nP nG nH) (i : Fin N) (xOpp : OpponentSpace n i)
    (p : ParamSpace nP) : Set (AgentSpace n i) :=
  {xi | combineProfile xi xOpp ∈ G.feasibleSet p}

/-- Definitional unfolding of `agentFeasibleSet`. -/
theorem agentFeasibleSet_def (G : ParametricGNEP N n nP nG nH) (i : Fin N)
    (xOpp : OpponentSpace n i) (p : ParamSpace nP) :
    G.agentFeasibleSet i xOpp p = {xi | combineProfile xi xOpp ∈ G.feasibleSet p} :=
  rfl

/-- Membership characterization for `G.agentFeasibleSet i xOpp p`. -/
@[simp, grind =]
theorem mem_agentFeasibleSet_iff (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xi : AgentSpace n i} :
    xi ∈ G.agentFeasibleSet i xOpp p ↔ combineProfile xi xOpp ∈ G.feasibleSet p :=
  Iff.rfl

/-- If a joint profile $x$ belongs to `G.feasibleSet p`, then each agent's component $x_i$ belongs
to its unilateral feasible slice at `(opponentProfile x i, p)`. -/
theorem mem_agentFeasibleSet_self (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    {x : JointSpace n} (hx : x ∈ G.feasibleSet p) (i : Fin N) :
    x i ∈ G.agentFeasibleSet i (opponentProfile x i) p := by
  rw [mem_agentFeasibleSet_iff, combineProfile_self_opponentProfile]
  exact hx

/-- Membership in `G.agentFeasibleSet i (opponentProfile x i) p` is equivalent to joint feasibility
of `updateAgent x i yi`. -/
theorem mem_agentFeasibleSet_opponentProfile_iff (G : ParametricGNEP N n nP nG nH)
    {p : ParamSpace nP} {x : JointSpace n} {i : Fin N} {yi : AgentSpace n i} :
    yi ∈ G.agentFeasibleSet i (opponentProfile x i) p ↔ updateAgent x i yi ∈ G.feasibleSet p := by
  rw [mem_agentFeasibleSet_iff, combineProfile_eq_updateAgent]

/-- Decision $x_i$ is a best response of agent $i$ to opponent profile $x_{-i}$ at parameter $p$ if
$x_i$ is unilaterally feasible and minimizes $y_i \mapsto J_i(y_i, x_{-i}, p)$ over agent $i$'s
unilateral feasible slice. -/
def IsBestResponse (G : ParametricGNEP N n nP nG nH) (i : Fin N) (xOpp : OpponentSpace n i)
    (p : ParamSpace nP) (xi : AgentSpace n i) : Prop :=
  xi ∈ G.agentFeasibleSet i xOpp p ∧
    ∀ yi ∈ G.agentFeasibleSet i xOpp p,
      G.cost i (combineProfile xi xOpp) p ≤ G.cost i (combineProfile yi xOpp) p

/-- Definitional unfolding of `IsBestResponse`. -/
theorem isBestResponse_def (G : ParametricGNEP N n nP nG nH) (i : Fin N)
    (xOpp : OpponentSpace n i) (p : ParamSpace nP) (xi : AgentSpace n i) :
    G.IsBestResponse i xOpp p xi =
      (xi ∈ G.agentFeasibleSet i xOpp p ∧
        ∀ yi ∈ G.agentFeasibleSet i xOpp p,
          G.cost i (combineProfile xi xOpp) p ≤ G.cost i (combineProfile yi xOpp) p) :=
  rfl

/-- Logical characterization of `IsBestResponse`. -/
@[simp, grind =]
theorem isBestResponse_iff (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xi : AgentSpace n i} :
    G.IsBestResponse i xOpp p xi ↔
      xi ∈ G.agentFeasibleSet i xOpp p ∧
        ∀ yi ∈ G.agentFeasibleSet i xOpp p,
          G.cost i (combineProfile xi xOpp) p ≤ G.cost i (combineProfile yi xOpp) p :=
  Iff.rfl

/-- A best response belongs to the agent's unilateral feasible set. -/
theorem IsBestResponse.mem_agentFeasibleSet {G : ParametricGNEP N n nP nG nH} {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xi : AgentSpace n i}
    (h : G.IsBestResponse i xOpp p xi) :
    xi ∈ G.agentFeasibleSet i xOpp p :=
  h.1

/-- Combining a best response with the opponent profile yields a jointly feasible profile. -/
theorem IsBestResponse.mem_feasibleSet {G : ParametricGNEP N n nP nG nH} {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xi : AgentSpace n i}
    (h : G.IsBestResponse i xOpp p xi) :
    combineProfile xi xOpp ∈ G.feasibleSet p :=
  h.1

/-- Cost optimality inequality of a best response against any feasible unilateral alternative. -/
theorem IsBestResponse.cost_le {G : ParametricGNEP N n nP nG nH} {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xi yi : AgentSpace n i}
    (h : G.IsBestResponse i xOpp p xi) (hyi : yi ∈ G.agentFeasibleSet i xOpp p) :
    G.cost i (combineProfile xi xOpp) p ≤ G.cost i (combineProfile yi xOpp) p :=
  h.2 yi hyi

/-- Equivalence between `IsBestResponse` and constrained minimization `IsMinOn` on
`G.agentFeasibleSet i xOpp p`. -/
theorem isBestResponse_iff_isMinOn (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xi : AgentSpace n i} :
    G.IsBestResponse i xOpp p xi ↔
      xi ∈ G.agentFeasibleSet i xOpp p ∧
        IsMinOn (fun yi ↦ G.cost i (combineProfile yi xOpp) p)
          (G.agentFeasibleSet i xOpp p) xi :=
  Iff.rfl

/-- Set of all best responses of agent $i$ to opponent profile $x_{-i}$ at parameter $p$. -/
def bestResponseSet (G : ParametricGNEP N n nP nG nH) (i : Fin N) (xOpp : OpponentSpace n i)
    (p : ParamSpace nP) : Set (AgentSpace n i) :=
  {xi | G.IsBestResponse i xOpp p xi}

/-- Definitional unfolding of `bestResponseSet`. -/
theorem bestResponseSet_def (G : ParametricGNEP N n nP nG nH) (i : Fin N)
    (xOpp : OpponentSpace n i) (p : ParamSpace nP) :
    G.bestResponseSet i xOpp p = {xi | G.IsBestResponse i xOpp p xi} :=
  rfl

/-- Membership characterization for `G.bestResponseSet i xOpp p`. -/
@[simp, grind =]
theorem mem_bestResponseSet_iff (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xi : AgentSpace n i} :
    xi ∈ G.bestResponseSet i xOpp p ↔ G.IsBestResponse i xOpp p xi :=
  Iff.rfl

/-- Optimal value function $\bar{J}_i(x_{-i}, p) = \inf \{J_i(x_i, x_{-i}, p) \mid (x_i, x_{-i})
\in X(p)\}$ of agent $i$'s best-response optimization problem. -/
noncomputable def valueFunction (G : ParametricGNEP N n nP nG nH) (i : Fin N)
    (xOpp : OpponentSpace n i) (p : ParamSpace nP) : ℝ :=
  sInf ((fun xi ↦ G.cost i (combineProfile xi xOpp) p) '' G.agentFeasibleSet i xOpp p)

/-- Definitional unfolding of `valueFunction`. -/
theorem valueFunction_def (G : ParametricGNEP N n nP nG nH) (i : Fin N)
    (xOpp : OpponentSpace n i) (p : ParamSpace nP) :
    G.valueFunction i xOpp p =
      sInf ((fun xi ↦ G.cost i (combineProfile xi xOpp) p) '' G.agentFeasibleSet i xOpp p) :=
  rfl

/-- If agent $i$ admits a best response $\bar{x}_i$, the unilateral cost image is nonempty. -/
theorem nonempty_cost_image_of_isBestResponse (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xBar : AgentSpace n i}
    (h : G.IsBestResponse i xOpp p xBar) :
    ((fun xi ↦ G.cost i (combineProfile xi xOpp) p) '' G.agentFeasibleSet i xOpp p).Nonempty :=
  ⟨G.cost i (combineProfile xBar xOpp) p, xBar, h.1, rfl⟩

/-- If agent $i$ admits a best response $\bar{x}_i$, the unilateral cost image is bounded below by
$J_i(\bar{x}_i, x_{-i}, p)$. -/
theorem bddBelow_cost_image_of_isBestResponse (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xBar : AgentSpace n i}
    (h : G.IsBestResponse i xOpp p xBar) :
    BddBelow ((fun xi ↦ G.cost i (combineProfile xi xOpp) p) '' G.agentFeasibleSet i xOpp p) := by
  refine ⟨G.cost i (combineProfile xBar xOpp) p, ?_⟩
  rintro _ ⟨yi, hyi, rfl⟩
  exact h.2 yi hyi

/-- When the unilateral cost image is bounded below, `valueFunction` is bounded above by the cost
at any unilaterally feasible action $y_i$. -/
theorem valueFunction_le_of_mem_agentFeasibleSet (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {yi : AgentSpace n i}
    (hbdd :
      BddBelow ((fun xi ↦ G.cost i (combineProfile xi xOpp) p) '' G.agentFeasibleSet i xOpp p))
    (hyi : yi ∈ G.agentFeasibleSet i xOpp p) :
    G.valueFunction i xOpp p ≤ G.cost i (combineProfile yi xOpp) p :=
  csInf_le hbdd ⟨yi, hyi, rfl⟩

/-- At any jointly feasible profile $x$ with bounded-below unilateral cost slice, agent $i$'s
optimal value function does not exceed agent $i$'s realized cost $J_i(x, p)$. -/
theorem valueFunction_opponentProfile_le_self (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {p : ParamSpace nP} {x : JointSpace n} (hx : x ∈ G.feasibleSet p)
    (hbdd : BddBelow ((fun xi ↦ G.cost i (combineProfile xi (opponentProfile x i)) p) ''
      G.agentFeasibleSet i (opponentProfile x i) p)) :
    G.valueFunction i (opponentProfile x i) p ≤ G.cost i x p := by
  simpa only [combineProfile_self_opponentProfile] using
    G.valueFunction_le_of_mem_agentFeasibleSet hbdd (G.mem_agentFeasibleSet_self hx i)

/-- At any best response $\bar{x}_i$, the optimal value function equals the attained cost
$\bar{J}_i(x_{-i}, p) = J_i(\bar{x}_i, x_{-i}, p)$. -/
theorem valueFunction_eq_of_isBestResponse (G : ParametricGNEP N n nP nG nH) {i : Fin N}
    {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xBar : AgentSpace n i}
    (h : G.IsBestResponse i xOpp p xBar) :
    G.valueFunction i xOpp p = G.cost i (combineProfile xBar xOpp) p := by
  refine le_antisymm
    (G.valueFunction_le_of_mem_agentFeasibleSet (G.bddBelow_cost_image_of_isBestResponse h) h.1) ?_
  refine le_csInf (G.nonempty_cost_image_of_isBestResponse h) ?_
  rintro _ ⟨yi, hyi, rfl⟩
  exact h.2 yi hyi

/-- Under boundedness below of the unilateral cost slice, an action $x_i$ is a best response if and
only if it is unilaterally feasible and attains `G.valueFunction i xOpp p`. -/
theorem isBestResponse_iff_mem_and_cost_eq_valueFunction (G : ParametricGNEP N n nP nG nH)
    {i : Fin N} {xOpp : OpponentSpace n i} {p : ParamSpace nP} {xi : AgentSpace n i}
    (hbdd :
      BddBelow ((fun yi ↦ G.cost i (combineProfile yi xOpp) p) '' G.agentFeasibleSet i xOpp p)) :
    G.IsBestResponse i xOpp p xi ↔
      xi ∈ G.agentFeasibleSet i xOpp p ∧
        G.cost i (combineProfile xi xOpp) p = G.valueFunction i xOpp p := by
  constructor
  · intro h
    exact ⟨h.1, (G.valueFunction_eq_of_isBestResponse h).symm⟩
  · rintro ⟨hxi, heq⟩
    refine ⟨hxi, fun yi hyi ↦ ?_⟩
    rw [heq]
    exact G.valueFunction_le_of_mem_agentFeasibleSet hbdd hyi

/-- Joint strategy $x^\star$ is a generalized Nash equilibrium (GNE) of `G` at parameter $p$ if
$x^\star$ satisfies the shared constraints and each agent $i$'s component $x_i^\star$ is a best
response to $x_{-i}^\star$ at $p$. -/
def IsGNE (G : ParametricGNEP N n nP nG nH) (p : ParamSpace nP) (xStar : JointSpace n) : Prop :=
  xStar ∈ G.feasibleSet p ∧ ∀ i, G.IsBestResponse i (opponentProfile xStar i) p (xStar i)

/-- Definitional unfolding of `IsGNE`. -/
theorem isGNE_def (G : ParametricGNEP N n nP nG nH) (p : ParamSpace nP) (xStar : JointSpace n) :
    G.IsGNE p xStar =
      (xStar ∈ G.feasibleSet p ∧ ∀ i, G.IsBestResponse i (opponentProfile xStar i) p (xStar i)) :=
  rfl

/-- Logical characterization of `IsGNE`. -/
@[simp, grind =]
theorem isGNE_iff (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP} {xStar : JointSpace n} :
    G.IsGNE p xStar ↔
      xStar ∈ G.feasibleSet p ∧ ∀ i, G.IsBestResponse i (opponentProfile xStar i) p (xStar i) :=
  Iff.rfl

/-- Every generalized Nash equilibrium belongs to the shared feasible set. -/
theorem IsGNE.mem_feasibleSet {G : ParametricGNEP N n nP nG nH} {p : ParamSpace nP}
    {xStar : JointSpace n} (h : G.IsGNE p xStar) :
    xStar ∈ G.feasibleSet p :=
  h.1

/-- Every agent's component of a generalized Nash equilibrium is a best response to the remaining
agents. -/
theorem IsGNE.isBestResponse {G : ParametricGNEP N n nP nG nH} {p : ParamSpace nP}
    {xStar : JointSpace n} (h : G.IsGNE p xStar) (i : Fin N) :
    G.IsBestResponse i (opponentProfile xStar i) p (xStar i) :=
  h.2 i

/-- Characterization of `IsGNE` directly in terms of unilateral deviations via `updateAgent`. -/
theorem isGNE_iff_forall_updateAgent_le (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    {xStar : JointSpace n} :
    G.IsGNE p xStar ↔
      xStar ∈ G.feasibleSet p ∧
        ∀ (i : Fin N) (yi : AgentSpace n i),
          updateAgent xStar i yi ∈ G.feasibleSet p →
            G.cost i xStar p ≤ G.cost i (updateAgent xStar i yi) p := by
  constructor
  · rintro ⟨hx, hBR⟩
    refine ⟨hx, fun i yi hyi ↦ ?_⟩
    have hyi' : yi ∈ G.agentFeasibleSet i (opponentProfile xStar i) p :=
      (G.mem_agentFeasibleSet_opponentProfile_iff).mpr hyi
    have hle := (hBR i).2 yi hyi'
    rwa [combineProfile_self_opponentProfile, combineProfile_eq_updateAgent] at hle
  · rintro ⟨hx, hle⟩
    refine ⟨hx, fun i ↦ ⟨G.mem_agentFeasibleSet_self hx i, fun yi hyi ↦ ?_⟩⟩
    have hyi' : updateAgent xStar i yi ∈ G.feasibleSet p :=
      (G.mem_agentFeasibleSet_opponentProfile_iff).mp hyi
    rw [combineProfile_self_opponentProfile, combineProfile_eq_updateAgent]
    exact hle i yi hyi'

/-- Fixed-point best-response criterion for `IsGNE` on an arbitrary number of agents $N$: if
$x^\star \in X(p)$ satisfies $x_i^\star = \bar{x}_i(x_{-i}^\star, p)$ for a best-response selection
$\bar{x}$, then $x^\star$ is a GNE. -/
theorem isGNE_of_feasible_of_fixedPoint_bestResponse (G : ParametricGNEP N n nP nG nH)
    {p : ParamSpace nP} {xStar : JointSpace n}
    {xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i}
    (hx : xStar ∈ G.feasibleSet p)
    (hBR : ∀ i, G.IsBestResponse i (opponentProfile xStar i) p (xBar i (opponentProfile xStar i) p))
    (hFP : ∀ i, xStar i = xBar i (opponentProfile xStar i) p) :
    G.IsGNE p xStar := by
  refine ⟨hx, fun i ↦ ?_⟩
  rw [hFP i]
  exact hBR i

/-- Fixed-point best-response criterion for `IsGNE` when $N > 0$: joint feasibility of $x^\star$
follows automatically from the best-response feasibility of the first agent. -/
theorem isGNE_of_fixedPoint_bestResponse (G : ParametricGNEP N n nP nG nH) (hN : 0 < N)
    {p : ParamSpace nP} {xStar : JointSpace n}
    {xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i}
    (hBR : ∀ i, G.IsBestResponse i (opponentProfile xStar i) p (xBar i (opponentProfile xStar i) p))
    (hFP : ∀ i, xStar i = xBar i (opponentProfile xStar i) p) :
    G.IsGNE p xStar := by
  let i₀ : Fin N := ⟨0, hN⟩
  have hx : xStar ∈ G.feasibleSet p := by
    have h0 := (hBR i₀).mem_feasibleSet
    rwa [← hFP i₀, combineProfile_self_opponentProfile] at h0
  exact G.isGNE_of_feasible_of_fixedPoint_bestResponse hx hBR hFP

/-- For $N > 0$ agents, $x^\star$ is a GNE at $p$ if and only if $x_i^\star$ belongs to
`G.bestResponseSet i (opponentProfile xStar i) p` for every agent $i$. -/
theorem isGNE_iff_forall_mem_bestResponseSet (G : ParametricGNEP N n nP nG nH) (hN : 0 < N)
    {p : ParamSpace nP} {xStar : JointSpace n} :
    G.IsGNE p xStar ↔ ∀ i, xStar i ∈ G.bestResponseSet i (opponentProfile xStar i) p := by
  constructor
  · intro h i
    exact h.2 i
  · intro h
    let i₀ : Fin N := ⟨0, hN⟩
    have hx : xStar ∈ G.feasibleSet p := by
      have h0 := (h i₀).mem_feasibleSet
      rwa [combineProfile_self_opponentProfile] at h0
    exact ⟨hx, h⟩

/-- A mapping $x^\star : \mathbb{R}^{n_p} \to \mathbb{R}^{n_x}$ is a parametric generalized Nash
equilibrium solution mapping on $\mathcal{P}$ if $x^\star(p)$ is a GNE at every $p \in \mathcal{P}$.
-/
def IsParametricGNE (G : ParametricGNEP N n nP nG nH)
    (xStar : ParamSpace nP → JointSpace n) : Prop :=
  ∀ p ∈ G.paramSet, G.IsGNE p (xStar p)

/-- Definitional unfolding of `IsParametricGNE`. -/
theorem isParametricGNE_def (G : ParametricGNEP N n nP nG nH)
    (xStar : ParamSpace nP → JointSpace n) :
    G.IsParametricGNE xStar = ∀ p ∈ G.paramSet, G.IsGNE p (xStar p) :=
  rfl

/-- Logical characterization of `IsParametricGNE`. -/
@[simp, grind =]
theorem isParametricGNE_iff (G : ParametricGNEP N n nP nG nH)
    {xStar : ParamSpace nP → JointSpace n} :
    G.IsParametricGNE xStar ↔ ∀ p ∈ G.paramSet, G.IsGNE p (xStar p) :=
  Iff.rfl

/-! ### Nikaido–Isoda Gap Function and GNE Characterizations -/

/-- Individual Nikaido–Isoda optimality gap $\nu_i(x, p) = J_i(x, p) - \bar{J}_i(x_{-i}, p)$ of
agent $i$ at joint profile $x$ and parameter $p$. -/
noncomputable def agentNIGap (G : ParametricGNEP N n nP nG nH) (i : Fin N) (x : JointSpace n)
    (p : ParamSpace nP) : ℝ :=
  G.cost i x p - G.valueFunction i (opponentProfile x i) p

/-- Definitional unfolding of `agentNIGap`. -/
theorem agentNIGap_def (G : ParametricGNEP N n nP nG nH) (i : Fin N) (x : JointSpace n)
    (p : ParamSpace nP) :
    G.agentNIGap i x p = G.cost i x p - G.valueFunction i (opponentProfile x i) p :=
  rfl

/-- Non-negativity of agent $i$'s individual NI gap at any jointly feasible profile with
bounded-below unilateral cost slice. -/
theorem agentNIGap_nonneg (G : ParametricGNEP N n nP nG nH) {i : Fin N} {x : JointSpace n}
    {p : ParamSpace nP} (hx : x ∈ G.feasibleSet p)
    (hbdd : BddBelow ((fun yi ↦ G.cost i (combineProfile yi (opponentProfile x i)) p) ''
      G.agentFeasibleSet i (opponentProfile x i) p)) :
    0 ≤ G.agentNIGap i x p :=
  sub_nonneg.mpr (G.valueFunction_opponentProfile_le_self hx hbdd)

/-- Nikaido–Isoda (NI) gap function
$\mathrm{NI}(x, p) = \sum_{i=1}^N (J_i(x, p) - \bar{J}_i(x_{-i}, p))$ defined via each agent's
optimal value function. -/
noncomputable def nikaidoIsodaGap (G : ParametricGNEP N n nP nG nH) (x : JointSpace n)
    (p : ParamSpace nP) : ℝ :=
  ∑ i, (G.cost i x p - G.valueFunction i (opponentProfile x i) p)

/-- Definitional unfolding of `nikaidoIsodaGap`. -/
theorem nikaidoIsodaGap_def (G : ParametricGNEP N n nP nG nH) (x : JointSpace n)
    (p : ParamSpace nP) :
    G.nikaidoIsodaGap x p = ∑ i, (G.cost i x p - G.valueFunction i (opponentProfile x i) p) :=
  rfl

/-- Decomposition of `nikaidoIsodaGap` as the sum of individual `agentNIGap` terms. -/
theorem nikaidoIsodaGap_eq_sum_agentNIGap (G : ParametricGNEP N n nP nG nH) (x : JointSpace n)
    (p : ParamSpace nP) :
    G.nikaidoIsodaGap x p = ∑ i, G.agentNIGap i x p :=
  rfl

/-- Explicit best-response-selection form
$\sum_{i=1}^N (J_i(x, p) - J_i(\bar{x}_i(x_{-i}, p), x_{-i}, p))$ of the Nikaido–Isoda gap
function. -/
def nikaidoIsodaGapWithBR (G : ParametricGNEP N n nP nG nH)
    (xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i)
    (x : JointSpace n) (p : ParamSpace nP) : ℝ :=
  ∑ i, (G.cost i x p -
    G.cost i (combineProfile (xBar i (opponentProfile x i) p) (opponentProfile x i)) p)

/-- Definitional unfolding of `nikaidoIsodaGapWithBR`. -/
theorem nikaidoIsodaGapWithBR_def (G : ParametricGNEP N n nP nG nH)
    (xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i)
    (x : JointSpace n) (p : ParamSpace nP) :
    G.nikaidoIsodaGapWithBR xBar x p =
      ∑ i, (G.cost i x p -
        G.cost i (combineProfile (xBar i (opponentProfile x i) p) (opponentProfile x i)) p) :=
  rfl

/-- Whenever `xBar` selects a best response for every agent at `(opponentProfile x i, p)`,
`nikaidoIsodaGapWithBR` coincides with `nikaidoIsodaGap`. -/
theorem nikaidoIsodaGapWithBR_eq_nikaidoIsodaGap (G : ParametricGNEP N n nP nG nH)
    {xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i}
    {x : JointSpace n} {p : ParamSpace nP}
    (hBR : ∀ i, G.IsBestResponse i (opponentProfile x i) p (xBar i (opponentProfile x i) p)) :
    G.nikaidoIsodaGapWithBR xBar x p = G.nikaidoIsodaGap x p := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.valueFunction_eq_of_isBestResponse (hBR i)]

/-- Non-negativity of `nikaidoIsodaGap` on the shared feasible set whenever each agent's unilateral
cost slice at `(opponentProfile x i, p)` is bounded below. -/
theorem nikaidoIsodaGap_nonneg (G : ParametricGNEP N n nP nG nH) {x : JointSpace n}
    {p : ParamSpace nP} (hx : x ∈ G.feasibleSet p)
    (hbdd : ∀ i, BddBelow ((fun yi ↦ G.cost i (combineProfile yi (opponentProfile x i)) p) ''
      G.agentFeasibleSet i (opponentProfile x i) p)) :
    0 ≤ G.nikaidoIsodaGap x p :=
  Finset.sum_nonneg fun i _ ↦ G.agentNIGap_nonneg hx (hbdd i)

/-- Non-negativity of `nikaidoIsodaGapWithBR` on the shared feasible set whenever `xBar` is a
best-response selection along `x`. -/
theorem nikaidoIsodaGapWithBR_nonneg (G : ParametricGNEP N n nP nG nH)
    {xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i}
    {x : JointSpace n} {p : ParamSpace nP} (hx : x ∈ G.feasibleSet p)
    (hBR : ∀ i, G.IsBestResponse i (opponentProfile x i) p (xBar i (opponentProfile x i) p)) :
    0 ≤ G.nikaidoIsodaGapWithBR xBar x p := by
  rw [G.nikaidoIsodaGapWithBR_eq_nikaidoIsodaGap hBR]
  exact G.nikaidoIsodaGap_nonneg hx fun i ↦ G.bddBelow_cost_image_of_isBestResponse (hBR i)

/-- At any generalized Nash equilibrium, `nikaidoIsodaGap` vanishes unconditionally. -/
theorem IsGNE.nikaidoIsodaGap_eq_zero {G : ParametricGNEP N n nP nG nH} {p : ParamSpace nP}
    {x : JointSpace n} (h : G.IsGNE p x) :
    G.nikaidoIsodaGap x p = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [G.valueFunction_eq_of_isBestResponse (h.2 i), combineProfile_self_opponentProfile, sub_self]

/-- At any generalized Nash equilibrium, `nikaidoIsodaGapWithBR` vanishes for every best-response
selection `xBar`. -/
theorem IsGNE.nikaidoIsodaGapWithBR_eq_zero {G : ParametricGNEP N n nP nG nH} {p : ParamSpace nP}
    {x : JointSpace n} (h : G.IsGNE p x)
    {xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i}
    (hBR : ∀ i, G.IsBestResponse i (opponentProfile x i) p (xBar i (opponentProfile x i) p)) :
    G.nikaidoIsodaGapWithBR xBar x p = 0 := by
  rw [G.nikaidoIsodaGapWithBR_eq_nikaidoIsodaGap hBR, h.nikaidoIsodaGap_eq_zero]

/-- Any jointly feasible profile with bounded-below unilateral cost slices and zero NI gap is a
generalized Nash equilibrium. -/
theorem isGNE_of_feasible_of_nikaidoIsodaGap_eq_zero (G : ParametricGNEP N n nP nG nH)
    {p : ParamSpace nP} {x : JointSpace n} (hx : x ∈ G.feasibleSet p)
    (hbdd : ∀ i, BddBelow ((fun yi ↦ G.cost i (combineProfile yi (opponentProfile x i)) p) ''
      G.agentFeasibleSet i (opponentProfile x i) p))
    (hgap : G.nikaidoIsodaGap x p = 0) :
    G.IsGNE p x := by
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      G.cost i x p - G.valueFunction i (opponentProfile x i) p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ G.agentNIGap_nonneg hx (hbdd i)).mp hgap
  refine ⟨hx, fun i ↦ (G.isBestResponse_iff_mem_and_cost_eq_valueFunction (hbdd i)).mpr ?_⟩
  refine ⟨G.mem_agentFeasibleSet_self hx i, ?_⟩
  rw [combineProfile_self_opponentProfile]
  exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))

/-- Exact Nikaido–Isoda zero-gap characterization of generalized Nash equilibria: when unilateral
cost slices at `(opponentProfile x i, p)` are bounded below for feasible $x$, $x$ is a GNE at $p$
if and only if $x \in X(p)$ and $\mathrm{NI}(x, p) = 0$. -/
theorem isGNE_iff_feasible_and_nikaidoIsodaGap_eq_zero (G : ParametricGNEP N n nP nG nH)
    {p : ParamSpace nP} {x : JointSpace n}
    (hbdd : x ∈ G.feasibleSet p →
      ∀ i, BddBelow ((fun yi ↦ G.cost i (combineProfile yi (opponentProfile x i)) p) ''
        G.agentFeasibleSet i (opponentProfile x i) p)) :
    G.IsGNE p x ↔ x ∈ G.feasibleSet p ∧ G.nikaidoIsodaGap x p = 0 := by
  constructor
  · intro h
    exact ⟨h.1, h.nikaidoIsodaGap_eq_zero⟩
  · rintro ⟨hx, hgap⟩
    exact G.isGNE_of_feasible_of_nikaidoIsodaGap_eq_zero hx (hbdd hx) hgap

/-- Exact zero-gap characterization of generalized Nash equilibria in terms of the explicit
best-response-selection NI function `nikaidoIsodaGapWithBR`. -/
theorem isGNE_iff_feasible_and_nikaidoIsodaGapWithBR_eq_zero (G : ParametricGNEP N n nP nG nH)
    {xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i}
    {p : ParamSpace nP} {x : JointSpace n}
    (hBR : ∀ i, G.IsBestResponse i (opponentProfile x i) p (xBar i (opponentProfile x i) p)) :
    G.IsGNE p x ↔ x ∈ G.feasibleSet p ∧ G.nikaidoIsodaGapWithBR xBar x p = 0 := by
  rw [G.nikaidoIsodaGapWithBR_eq_nikaidoIsodaGap hBR]
  exact G.isGNE_iff_feasible_and_nikaidoIsodaGap_eq_zero fun _ i ↦
    G.bddBelow_cost_image_of_isBestResponse (hBR i)

/-- Every generalized Nash equilibrium minimizes `nikaidoIsodaGap` over `G.feasibleSet p` whenever
unilateral cost slices are bounded below across `G.feasibleSet p`. -/
theorem IsGNE.isMinOn_nikaidoIsodaGap {G : ParametricGNEP N n nP nG nH} {p : ParamSpace nP}
    {xStar : JointSpace n} (h : G.IsGNE p xStar)
    (hbdd : ∀ x ∈ G.feasibleSet p,
      ∀ i, BddBelow ((fun yi ↦ G.cost i (combineProfile yi (opponentProfile x i)) p) ''
        G.agentFeasibleSet i (opponentProfile x i) p)) :
    IsMinOn (fun x ↦ G.nikaidoIsodaGap x p) (G.feasibleSet p) xStar := by
  intro x hx
  change G.nikaidoIsodaGap xStar p ≤ G.nikaidoIsodaGap x p
  rw [h.nikaidoIsodaGap_eq_zero]
  exact G.nikaidoIsodaGap_nonneg hx (hbdd x hx)

/-- Constrained minimization characterization of GNEs via `nikaidoIsodaGap`: when at least one GNE
exists at $p$ and unilateral cost slices are bounded below across `G.feasibleSet p`, the constrained
minimizers of `nikaidoIsodaGap · p` on `G.feasibleSet p` are precisely the GNEs at $p$. -/
theorem isMinOn_nikaidoIsodaGap_iff_isGNE (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    {xStar : JointSpace n} (hExists : ∃ x0, G.IsGNE p x0)
    (hbdd : ∀ x ∈ G.feasibleSet p,
      ∀ i, BddBelow ((fun yi ↦ G.cost i (combineProfile yi (opponentProfile x i)) p) ''
        G.agentFeasibleSet i (opponentProfile x i) p)) :
    xStar ∈ G.feasibleSet p ∧
      IsMinOn (fun x ↦ G.nikaidoIsodaGap x p) (G.feasibleSet p) xStar ↔
        G.IsGNE p xStar := by
  constructor
  · rintro ⟨hxStar, hMin⟩
    rcases hExists with ⟨x0, hx0⟩
    have hle : G.nikaidoIsodaGap xStar p ≤ 0 := by
      have h0 : G.nikaidoIsodaGap xStar p ≤ G.nikaidoIsodaGap x0 p := hMin hx0.1
      rwa [hx0.nikaidoIsodaGap_eq_zero] at h0
    have hge : 0 ≤ G.nikaidoIsodaGap xStar p :=
      G.nikaidoIsodaGap_nonneg hxStar (hbdd xStar hxStar)
    exact G.isGNE_of_feasible_of_nikaidoIsodaGap_eq_zero hxStar (hbdd xStar hxStar)
      (le_antisymm hle hge)
  · intro hGNE
    exact ⟨hGNE.1, hGNE.isMinOn_nikaidoIsodaGap hbdd⟩

/-- Constrained minimization characterization of GNEs via `nikaidoIsodaGapWithBR`. -/
theorem isMinOn_nikaidoIsodaGapWithBR_iff_isGNE (G : ParametricGNEP N n nP nG nH)
    {xBar : ∀ i, OpponentSpace n i → ParamSpace nP → AgentSpace n i}
    {p : ParamSpace nP} {xStar : JointSpace n} (hExists : ∃ x0, G.IsGNE p x0)
    (hBR : ∀ x ∈ G.feasibleSet p,
      ∀ i, G.IsBestResponse i (opponentProfile x i) p (xBar i (opponentProfile x i) p)) :
    xStar ∈ G.feasibleSet p ∧
      IsMinOn (fun x ↦ G.nikaidoIsodaGapWithBR xBar x p) (G.feasibleSet p) xStar ↔
        G.IsGNE p xStar := by
  have hEqOn : ∀ x ∈ G.feasibleSet p,
      G.nikaidoIsodaGapWithBR xBar x p = G.nikaidoIsodaGap x p :=
    fun x hx ↦ G.nikaidoIsodaGapWithBR_eq_nikaidoIsodaGap (hBR x hx)
  constructor
  · rintro ⟨hxStar, hMin⟩
    have hMin' : IsMinOn (fun x ↦ G.nikaidoIsodaGap x p) (G.feasibleSet p) xStar := by
      intro x hx
      change G.nikaidoIsodaGap xStar p ≤ G.nikaidoIsodaGap x p
      rw [← hEqOn xStar hxStar, ← hEqOn x hx]
      exact hMin hx
    exact (G.isMinOn_nikaidoIsodaGap_iff_isGNE hExists fun x hx i ↦
      G.bddBelow_cost_image_of_isBestResponse (hBR x hx i)).mp ⟨hxStar, hMin'⟩
  · intro hGNE
    have hMin' := (G.isMinOn_nikaidoIsodaGap_iff_isGNE hExists fun x hx i ↦
      G.bddBelow_cost_image_of_isBestResponse (hBR x hx i)).mpr hGNE
    refine ⟨hMin'.1, fun x hx ↦ ?_⟩
    change G.nikaidoIsodaGapWithBR xBar xStar p ≤ G.nikaidoIsodaGapWithBR xBar x p
    rw [hEqOn xStar hMin'.1, hEqOn x hx]
    exact hMin'.2 hx

end ParametricGNEP

/-! ### Concrete Two-Player Coupled Parametric GNEP Sanity Check -/

section Benchmark

/-- Concrete two-player coupled parametric GNEP on $[-1, 1]^2$ with parameter
$p \in [-1/2, 1/2] \subset \mathbb{R}^1$, individual quadratic tracking costs
$J_i(x, p) = \frac{1}{2}(x_i - p)^2$, box constraints $-1 \le x_i \le 1$, and active shared
coupling constraint $x_0 + x_1 \le 2 p$. -/
noncomputable def coupledQuadraticBenchmark : ParametricGNEP 2 (fun _ ↦ 1) 1 5 0 where
  cost i x p := (1 / 2 : ℝ) * (x i 0 - p 0) ^ 2
  ineqConstr x p :=
    WithLp.toLp 2 ![x 0 0 - 1, -1 - x 0 0, x 1 0 - 1, -1 - x 1 0, x 0 0 + x 1 0 - 2 * p 0]
  eqConstr _ _ := 0
  paramSet := {p | -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2}

/-- Parametric equilibrium selection $x^\star(p) = (p, p)$ for `coupledQuadraticBenchmark`. -/
def coupledQuadraticEquilibrium (p : ParamSpace 1) : JointSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ p 0))

/-- Non-equilibrium feasible joint profile $(-1/2, -1/2)$ for `coupledQuadraticBenchmark` at
$p = 0$. -/
noncomputable def coupledQuadraticSuboptimal : JointSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ)))

private theorem coupledQuadratic_cost_nonneg (i : Fin 2)
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    0 ≤ coupledQuadraticBenchmark.cost i x p := by
  change 0 ≤ (1 / 2 : ℝ) * (x i 0 - p 0) ^ 2
  positivity

/-- The diagonal mapping $x^\star(p) = (p, p)$ is a genuine parametric GNE of
`coupledQuadraticBenchmark` across the entire continuum parameter box $[-1/2, 1/2]$. -/
theorem coupledQuadraticBenchmark_isParametricGNE :
    coupledQuadraticBenchmark.IsParametricGNE coupledQuadraticEquilibrium := by
  intro p hp
  rcases hp with ⟨hpLo, hpHi⟩
  have hFeas : coupledQuadraticEquilibrium p ∈ coupledQuadraticBenchmark.feasibleSet p := by
    rw [ParametricGNEP.mem_feasibleSet_iff]
    refine ⟨fun j ↦ ?_, fun t ↦ Fin.elim0 t⟩
    fin_cases j <;>
      simp [coupledQuadraticBenchmark, coupledQuadraticEquilibrium, PiLp.toLp_apply] <;>
      linarith
  refine ⟨hFeas, fun i ↦ ⟨coupledQuadraticBenchmark.mem_agentFeasibleSet_self hFeas i, ?_⟩⟩
  intro yi _
  have h0 : coupledQuadraticBenchmark.cost i
      (combineProfile (coupledQuadraticEquilibrium p i)
        (opponentProfile (coupledQuadraticEquilibrium p) i)) p = 0 := by
    rw [combineProfile_self_opponentProfile]
    simp [coupledQuadraticBenchmark, coupledQuadraticEquilibrium]
  rw [h0]
  exact coupledQuadratic_cost_nonneg i _ p

/-- At every parameter $p \in [-1/2, 1/2]$, the Nikaido–Isoda gap of `coupledQuadraticEquilibrium`
equals zero. -/
theorem coupledQuadraticBenchmark_nikaidoIsodaGap_eq_zero {p : ParamSpace 1}
    (hp : p ∈ coupledQuadraticBenchmark.paramSet) :
    coupledQuadraticBenchmark.nikaidoIsodaGap (coupledQuadraticEquilibrium p) p = 0 :=
  (coupledQuadraticBenchmark_isParametricGNE p hp).nikaidoIsodaGap_eq_zero

/-- At $p = 0$, the feasible off-equilibrium profile $(-1/2, -1/2)$ has strictly positive
Nikaido–Isoda gap equal to $1/4 > 0$. -/
theorem coupledQuadraticBenchmark_suboptimal_nikaidoIsodaGap_pos :
    coupledQuadraticBenchmark.nikaidoIsodaGap coupledQuadraticSuboptimal 0 = 1 / 4 ∧
      0 < coupledQuadraticBenchmark.nikaidoIsodaGap coupledQuadraticSuboptimal 0 := by
  have hBR : ∀ i : Fin 2, coupledQuadraticBenchmark.IsBestResponse i
      (opponentProfile coupledQuadraticSuboptimal i) 0 0 := by
    intro i
    refine ⟨?_, fun yi _ ↦ ?_⟩
    · rw [ParametricGNEP.mem_agentFeasibleSet_iff, ParametricGNEP.mem_feasibleSet_iff]
      refine ⟨fun j ↦ ?_, fun t ↦ Fin.elim0 t⟩
      fin_cases i <;> fin_cases j <;>
        simp [coupledQuadraticBenchmark, coupledQuadraticSuboptimal, combineProfile,
          PiLp.toLp_apply] <;>
        norm_num
    · have h0 : coupledQuadraticBenchmark.cost i
          (combineProfile (0 : AgentSpace (fun _ : Fin 2 ↦ 1) i)
            (opponentProfile coupledQuadraticSuboptimal i)) 0 = 0 := by
        simp [coupledQuadraticBenchmark]
      rw [h0]
      exact coupledQuadratic_cost_nonneg i _ 0
  have hGap : coupledQuadraticBenchmark.nikaidoIsodaGap coupledQuadraticSuboptimal 0 = 1 / 4 := by
    rw [ParametricGNEP.nikaidoIsodaGap_def, Fin.sum_univ_two]
    rw [coupledQuadraticBenchmark.valueFunction_eq_of_isBestResponse (hBR 0),
      coupledQuadraticBenchmark.valueFunction_eq_of_isBestResponse (hBR 1)]
    simp [coupledQuadraticBenchmark, coupledQuadraticSuboptimal]
    norm_num
  exact ⟨hGap, by linarith⟩

/-- The feasible profile `coupledQuadraticSuboptimal` is not a GNE at $p = 0$. -/
theorem coupledQuadraticBenchmark_not_isGNE_suboptimal :
    ¬ coupledQuadraticBenchmark.IsGNE 0 coupledQuadraticSuboptimal := by
  intro hGNE
  have hZero := hGNE.nikaidoIsodaGap_eq_zero
  linarith [coupledQuadraticBenchmark_suboptimal_nikaidoIsodaGap_pos.1]

end Benchmark

end Papers.arxiv_2605_28757
