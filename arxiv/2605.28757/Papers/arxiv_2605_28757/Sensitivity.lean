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

public import PaperLib.Optimization.GameTheory.ConcaveGame
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2605_28757.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured Multiparametric GNEPs, Strong Variational Stability, and Equilibrium Continuity

This module formalizes under standard Lean axioms the structural convexity and sensitivity theory
for multiparametric generalized Nash equilibrium problems (mpGNEPs):

1. **Jointly convex parametric value functions**: under joint convexity of $J_i$ and $g$ in $(x, p)$
   and joint affinity of $h$, the optimal value function $(x_{-i}, p) \mapsto \bar{J}_i(x_{-i}, p)$
   is convex on convex domains with nonempty feasible slices and bounded-below cost images, and
   continuous on open convex domains.
2. **Jointly convex GNEPs, pseudo-gradients, and variational GNEs**: for `IsJointlyConvexGNEP`,
   stacking partial Riesz gradients defines `pseudoGradient`; Stampacchia VI solutions define
   variational GNEs (`IsVGNE`), every v-GNE is a GNE (`IsVGNE.isGNE`), and `feasibleProj` defines
   the Euclidean metric projection $\Pi_{X(p)}$.
3. **Strong variational stability and uniqueness**: `IsStronglyVariationallyStableAt` relaxes strong
   operator monotonicity while ensuring uniqueness of the v-GNE (`IsUniformlySVSGNEP`).
4. **Robinson–Slater error bound and local Lipschitz projections**: proving
   `slater_convex_error_bound` and local equilibrium boundedness
   (`exists_ball_norm_vGNE_le_of_strVS`), we establish local Lipschitz projection residuals
   (`isLocallyLipschitzFeasibleProj_of_slater`) and projection continuity
   (`isContinuousParametricProj_of_slater`) under Slater's condition.
5. **Continuity of parametric v-GNE solution maps**: combining uniform SVS, local Lipschitz
   projection residuals, and parametric projection continuity yields continuity of $p \mapsto
   x^\star(p)$ (`continuousOn_vGNE_of_assumptions`, `exists_continuousOn_vGNE_of_assumptions`),
   instantiated on a coupled non-monotone GNEP (`nonMonotoneCoupledSVSGNEP`).

## Main declarations

- `convexOn_inf_of_jointConvex`, `ParametricGNEP.convexOn_valueFunction_of_jointConvex`,
  `ParametricGNEP.continuousOn_valueFunction_of_jointConvex`.
- `ParametricGNEP.IsJointlyConvexGNEP`, `ParametricGNEP.pseudoGradient`, `ParametricGNEP.IsVGNE`,
  `ParametricGNEP.IsParametricVGNE`, `ParametricGNEP.IsVGNE.isGNE`, `ParametricGNEP.feasibleProj`.
- `IsStronglyVariationallyStableAt`, `isStronglyVariationallyStableAt_of_stronglyMonotone`,
  `eq_of_isVariationalInequalitySol_of_strVS`, `ParametricGNEP.IsUniformlySVSGNEP`.
- `slater_convex_error_bound`, `ParametricGNEP.IsLocallyLipschitzFeasibleProj`,
  `ParametricGNEP.exists_ball_norm_vGNE_le_of_strVS`,
  `ParametricGNEP.isLocallyLipschitzFeasibleProj_of_slater`,
  `ParametricGNEP.IsContinuousParametricProj`,
  `ParametricGNEP.isContinuousParametricProj_of_slater`,
  `ParametricGNEP.continuousOn_vGNE_of_assumptions`,
  `ParametricGNEP.exists_continuousOn_vGNE_of_assumptions`, `nonMonotoneCoupledSVSGNEP`.

## Source correspondence

Anchored to `main.tex` (arXiv:2605.28757):
- Section 3.3 (`\label{eq:projection}`, lines 320–331) & Section 4.1–4.2 (`\label{sec:structured}`,
  lines 340–362): `ParametricGNEP.feasibleProj`, `convexOn_inf_of_jointConvex`,
  `ParametricGNEP.convexOn_valueFunction_of_jointConvex`, `ParametricGNEP.IsJointlyConvexGNEP`,
  `ParametricGNEP.pseudoGradient`, `ParametricGNEP.IsVGNE`, `ParametricGNEP.IsVGNE.isGNE`.
- `\label{assum:strVS}`, `\label{eq:strVS}` (lines 372–380): `IsStronglyVariationallyStableAt`,
  `isStronglyVariationallyStableAt_of_stronglyMonotone`, `ParametricGNEP.IsUniformlySVSGNEP`.
- `\label{assum:Proj}`, `\label{eq:Lip}` (lines 381–399 & 881–920):
  `ParametricGNEP.IsLocallyLipschitzFeasibleProj`, `slater_convex_error_bound`,
  `ParametricGNEP.isLocallyLipschitzFeasibleProj_of_slater`.
- `\label{assum:Proj1}`, `\label{eq:Vst1}`–`\label{eq:limit}` (lines 402–410 &
  922–960): `ParametricGNEP.IsContinuousParametricProj`,
  `ParametricGNEP.isContinuousParametricProj_of_slater`,
  `ParametricGNEP.continuousOn_vGNE_of_assumptions`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28757

/-! ### Jointly Convex Parametric Perturbation Value Functions -/

section ValueFunctionConvexity

/-- Mangasarian–Rosen perturbation convexity theorem: if $\phi(x, p)$ and each constraint component
$\psi_j(x, p)$ are jointly convex in $(x, p)$, then $p \mapsto \inf \{\phi(x, p) \mid \forall j,\,
\psi_j(x, p) \le 0\}$ is convex on any convex set $S$ where slices are nonempty and bounded below.
-/
theorem convexOn_inf_of_jointConvex {E P : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup P] [Module ℝ P] {m : ℕ} {φ : E × P → ℝ}
    {ψ : E × P → EuclideanSpace ℝ (Fin m)} {S : Set P} (hS : Convex ℝ S)
    (hφ : ConvexOn ℝ Set.univ φ) (hψ : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun xp ↦ ψ xp j))
    (hFeas : ∀ p ∈ S, {x : E | ∀ j, ψ (x, p) j ≤ 0}.Nonempty)
    (hBdd : ∀ p ∈ S, BddBelow ((fun x ↦ φ (x, p)) '' {x : E | ∀ j, ψ (x, p) j ≤ 0})) :
    ConvexOn ℝ S (fun p ↦ sInf ((fun x ↦ φ (x, p)) '' {x : E | ∀ j, ψ (x, p) j ≤ 0})) := by
  refine ⟨hS, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  let f : P → ℝ := fun p ↦ sInf ((fun x ↦ φ (x, p)) '' {x : E | ∀ j, ψ (x, p) j ≤ 0})
  change f (a • p₁ + b • p₂) ≤ a * f p₁ + b * f p₂
  have hp : a • p₁ + b • p₂ ∈ S := hS hp₁ hp₂ ha hb hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hlt₁⟩ :=
    exists_lt_of_csInf_lt ((hFeas p₁ hp₁).image _) (lt_add_of_pos_right (f p₁) hε)
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hlt₂⟩ :=
    exists_lt_of_csInf_lt ((hFeas p₂ hp₂).image _) (lt_add_of_pos_right (f p₂) hε)
  have hx_feas : ∀ j : Fin m, ψ (a • x₁ + b • x₂, a • p₁ + b • p₂) j ≤ 0 := fun j ↦ by
    have hc := (hψ j).2 (Set.mem_univ (x₁, p₁)) (Set.mem_univ (x₂, p₂)) ha hb hab
    change ψ (a • x₁ + b • x₂, a • p₁ + b • p₂) j ≤ a * ψ (x₁, p₁) j + b * ψ (x₂, p₂) j at hc
    nlinarith [hx₁ j, hx₂ j]
  have hle_inf := csInf_le (hBdd _ hp) ⟨a • x₁ + b • x₂, hx_feas, rfl⟩
  have hcφ : φ (a • x₁ + b • x₂, a • p₁ + b • p₂) ≤ a * φ (x₁, p₁) + b * φ (x₂, p₂) :=
    hφ.2 (Set.mem_univ (x₁, p₁)) (Set.mem_univ (x₂, p₂)) ha hb hab
  nlinarith

/-- Finite-dimensional continuity of the parametric infimum value function on open convex sets under
joint convexity of objective and constraints. -/
theorem continuousOn_inf_of_jointConvex {E P : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {m : ℕ}
    {φ : E × P → ℝ} {ψ : E × P → EuclideanSpace ℝ (Fin m)} {S : Set P}
    (hOpen : IsOpen S) (hS : Convex ℝ S) (hφ : ConvexOn ℝ Set.univ φ)
    (hψ : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun xp ↦ ψ xp j))
    (hFeas : ∀ p ∈ S, {x : E | ∀ j, ψ (x, p) j ≤ 0}.Nonempty)
    (hBdd : ∀ p ∈ S, BddBelow ((fun x ↦ φ (x, p)) '' {x : E | ∀ j, ψ (x, p) j ≤ 0})) :
    ContinuousOn (fun p ↦ sInf ((fun x ↦ φ (x, p)) '' {x : E | ∀ j, ψ (x, p) j ≤ 0})) S :=
  (convexOn_inf_of_jointConvex hS hφ hψ hFeas hBdd).continuousOn hOpen

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- Joint convexity of agent $i$'s optimal value function $(x_{-i}, p) \mapsto
\bar{J}_i(x_{-i}, p)$ on a convex subset $S$ when $J_i$ and each $g_j$ are jointly convex in
$(x, p)$, each $h_t$ is jointly affine in $(x, p)$, and unilateral feasible slices on $S$ are
nonempty with bounded-below cost images. -/
theorem convexOn_valueFunction_of_jointConvex (G : ParametricGNEP N n nP nG nH) (i : Fin N)
    {S : Set (OpponentSpace n i × ParamSpace nP)} (hS : Convex ℝ S)
    (hCost : ConvexOn ℝ Set.univ (fun xp : JointSpace n × ParamSpace nP ↦ G.cost i xp.1 xp.2))
    (hIneq : ∀ j : Fin nG,
      ConvexOn ℝ Set.univ (fun xp : JointSpace n × ParamSpace nP ↦ G.ineqConstr xp.1 xp.2 j))
    (hEq : ∀ t : Fin nH, ∃ (L : (JointSpace n × ParamSpace nP) →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ x p, G.eqConstr x p t = L (x, p) + c)
    (hFeas : ∀ w ∈ S, (G.agentFeasibleSet i w.1 w.2).Nonempty)
    (hBdd : ∀ w ∈ S, BddBelow
      ((fun xi ↦ G.cost i (combineProfile xi w.1) w.2) '' G.agentFeasibleSet i w.1 w.2)) :
    ConvexOn ℝ S (fun w ↦ G.valueFunction i w.1 w.2) := by
  refine ⟨hS, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  change G.valueFunction i (a • w₁ + b • w₂).1 (a • w₁ + b • w₂).2 ≤
    a * G.valueFunction i w₁.1 w₁.2 + b * G.valueFunction i w₂.1 w₂.2
  have hw : a • w₁ + b • w₂ ∈ S := hS hw₁ hw₂ ha hb hab
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h₁ : G.valueFunction i w₁.1 w₁.2 < G.valueFunction i w₁.1 w₁.2 + ε :=
    lt_add_of_pos_right _ hε
  have h₂ : G.valueFunction i w₂.1 w₂.2 < G.valueFunction i w₂.1 w₂.2 + ε :=
    lt_add_of_pos_right _ hε
  rw [G.valueFunction_def i w₁.1 w₁.2] at h₁; rw [G.valueFunction_def i w₂.1 w₂.2] at h₂
  obtain ⟨_, ⟨xi₁, hxi₁, rfl⟩, hlt₁⟩ := exists_lt_of_csInf_lt ((hFeas w₁ hw₁).image _) h₁
  obtain ⟨_, ⟨xi₂, hxi₂, rfl⟩, hlt₂⟩ := exists_lt_of_csInf_lt ((hFeas w₂ hw₂).image _) h₂
  let xi : AgentSpace n i := a • xi₁ + b • xi₂
  have hcomb : combineProfile xi (a • w₁ + b • w₂).1 =
      a • combineProfile xi₁ w₁.1 + b • combineProfile xi₂ w₂.1 := by
    change combineProfile (a • xi₁ + b • xi₂) (a • w₁.1 + b • w₂.1) = _
    rw [combineProfile_add, combineProfile_smul, combineProfile_smul]
  have hxi_feas : xi ∈ G.agentFeasibleSet i (a • w₁ + b • w₂).1 (a • w₁ + b • w₂).2 := by
    rw [G.mem_agentFeasibleSet_iff, G.mem_feasibleSet_iff, hcomb]
    have hf₁ := (G.mem_feasibleSet_iff).mp ((G.mem_agentFeasibleSet_iff).mp hxi₁)
    have hf₂ := (G.mem_feasibleSet_iff).mp ((G.mem_agentFeasibleSet_iff).mp hxi₂)
    refine ⟨fun j ↦ ?_, fun t ↦ ?_⟩
    · have hc := (hIneq j).2 (Set.mem_univ (combineProfile xi₁ w₁.1, w₁.2))
        (Set.mem_univ (combineProfile xi₂ w₂.1, w₂.2)) ha hb hab
      change G.ineqConstr (a • combineProfile xi₁ w₁.1 + b • combineProfile xi₂ w₂.1)
        (a • w₁.2 + b • w₂.2) j ≤ a * G.ineqConstr (combineProfile xi₁ w₁.1) w₁.2 j +
          b * G.ineqConstr (combineProfile xi₂ w₂.1) w₂.2 j at hc
      change G.ineqConstr (a • combineProfile xi₁ w₁.1 + b • combineProfile xi₂ w₂.1)
        (a • w₁.2 + b • w₂.2) j ≤ 0
      nlinarith [hf₁.1 j, hf₂.1 j]
    · obtain ⟨L, c, hLc⟩ := hEq t
      change G.eqConstr (a • combineProfile xi₁ w₁.1 + b • combineProfile xi₂ w₂.1)
        (a • w₁.2 + b • w₂.2) t = 0
      have he₁ : L (combineProfile xi₁ w₁.1, w₁.2) = -c := by
        have h0 := hf₁.2 t; rw [hLc] at h0; linarith
      have he₂ : L (combineProfile xi₂ w₂.1, w₂.2) = -c := by
        have h0 := hf₂.2 t; rw [hLc] at h0; linarith
      have hL_lin : L (a • combineProfile xi₁ w₁.1 + b • combineProfile xi₂ w₂.1,
          a • w₁.2 + b • w₂.2) =
          a * L (combineProfile xi₁ w₁.1, w₁.2) + b * L (combineProfile xi₂ w₂.1, w₂.2) := by
        change L (a • (combineProfile xi₁ w₁.1, w₁.2) + b • (combineProfile xi₂ w₂.1, w₂.2)) = _
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hLc, hL_lin, he₁, he₂]
      calc a * -c + b * -c + c = (1 - (a + b)) * c := by ring
        _ = 0 := by rw [hab]; ring
  have hval_le := G.valueFunction_le_of_mem_agentFeasibleSet (hBdd _ hw) hxi_feas
  have hcost_le : G.cost i (combineProfile xi (a • w₁ + b • w₂).1) (a • w₁ + b • w₂).2 ≤
      a * G.cost i (combineProfile xi₁ w₁.1) w₁.2 +
        b * G.cost i (combineProfile xi₂ w₂.1) w₂.2 := by
    rw [hcomb]; exact hCost.2 (Set.mem_univ (combineProfile xi₁ w₁.1, w₁.2))
      (Set.mem_univ (combineProfile xi₂ w₂.1, w₂.2)) ha hb hab
  rw [← G.valueFunction_def i w₁.1 w₁.2] at hlt₁; rw [← G.valueFunction_def i w₂.1 w₂.2] at hlt₂
  nlinarith

/-- Continuity of agent $i$'s optimal value function on open convex subsets $S$ under joint
convexity of $J_i$ and $g_j$ and joint affinity of $h_t$. -/
theorem continuousOn_valueFunction_of_jointConvex (G : ParametricGNEP N n nP nG nH) (i : Fin N)
    {S : Set (OpponentSpace n i × ParamSpace nP)} (hOpen : IsOpen S) (hS : Convex ℝ S)
    (hCost : ConvexOn ℝ Set.univ (fun xp : JointSpace n × ParamSpace nP ↦ G.cost i xp.1 xp.2))
    (hIneq : ∀ j : Fin nG,
      ConvexOn ℝ Set.univ (fun xp : JointSpace n × ParamSpace nP ↦ G.ineqConstr xp.1 xp.2 j))
    (hEq : ∀ t : Fin nH, ∃ (L : (JointSpace n × ParamSpace nP) →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ x p, G.eqConstr x p t = L (x, p) + c)
    (hFeas : ∀ w ∈ S, (G.agentFeasibleSet i w.1 w.2).Nonempty)
    (hBdd : ∀ w ∈ S, BddBelow
      ((fun xi ↦ G.cost i (combineProfile xi w.1) w.2) '' G.agentFeasibleSet i w.1 w.2)) :
    ContinuousOn (fun w ↦ G.valueFunction i w.1 w.2) S :=
  (G.convexOn_valueFunction_of_jointConvex i hS hCost hIneq hEq hFeas hBdd).continuousOn hOpen

end ParametricGNEP
end ValueFunctionConvexity

/-! ### Jointly Convex GNEPs, Pseudo-Gradients, Variational GNEs, and Feasible Projections -/

section JointlyConvexAndVGNE

private theorem gradient_neg_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {x : F} (hf : DifferentiableAt ℝ f x) :
    gradient (fun y ↦ -f y) x = -gradient f x := by
  have hfd : HasFDerivAt (fun y ↦ -f y) (InnerProductSpace.toDual ℝ F (-gradient f x)) x := by
    rw [map_neg, toDual_gradient]; exact hf.hasFDerivAt.neg
  have hg : HasGradientAt (fun y ↦ -f y) (-gradient f x) x := hasGradientAt_iff_hasFDerivAt.mpr hfd
  exact hg.differentiableAt.hasGradientAt.unique hg

private theorem hilbertProjection_congr_set {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K₁ K₂ : Set E} (hK : K₁ = K₂)
    (hne₁ : K₁.Nonempty) (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁)
    (hne₂ : K₂.Nonempty) (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂) (z : E) :
    GameTheory.hilbertProjection K₁ hne₁ hcomp₁ hconv₁ z =
      GameTheory.hilbertProjection K₂ hne₂ hcomp₂ hconv₂ z := by subst hK; rfl

private theorem norm_sub_hilbertProjection_le_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (y : E) {z : E} (hz : z ∈ K) :
    ‖y - GameTheory.hilbertProjection K hne hcomp hconv y‖ ≤ ‖y - z‖ := by
  set p := GameTheory.hilbertProjection K hne hcomp hconv y
  have hle : inner ℝ (y - p) (z - p) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv y hz
  have hsq : ‖y - p‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    rw [show y - z = (y - p) - (z - p) by abel, norm_sub_sq_real (y - p) (z - p)]
    nlinarith [sq_nonneg ‖z - p‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- A parametric GNEP is jointly convex across $\mathcal{P}$ if every $X(p)$ ($p \in \mathcal{P}$)
is closed and convex, and each unilateral cost $x_i \mapsto J_i(x_i, x_{-i}, p)$ is convex and
differentiable on $\mathbb{R}^{n_i}$. -/
def IsJointlyConvexGNEP (G : ParametricGNEP N n nP nG nH) : Prop :=
  (∀ p ∈ G.paramSet, IsClosed (G.feasibleSet p) ∧ Convex ℝ (G.feasibleSet p)) ∧
    ∀ p ∈ G.paramSet, ∀ (i : Fin N) (xOpp : OpponentSpace n i),
      ConvexOn ℝ Set.univ (fun xi ↦ G.cost i (combineProfile xi xOpp) p) ∧
        Differentiable ℝ (fun xi ↦ G.cost i (combineProfile xi xOpp) p)

/-- Definitional unfolding of `IsJointlyConvexGNEP`. -/
theorem isJointlyConvexGNEP_def (G : ParametricGNEP N n nP nG nH) :
    G.IsJointlyConvexGNEP =
      ((∀ p ∈ G.paramSet, IsClosed (G.feasibleSet p) ∧ Convex ℝ (G.feasibleSet p)) ∧
        ∀ p ∈ G.paramSet, ∀ (i : Fin N) (xOpp : OpponentSpace n i),
          ConvexOn ℝ Set.univ (fun xi ↦ G.cost i (combineProfile xi xOpp) p) ∧
            Differentiable ℝ (fun xi ↦ G.cost i (combineProfile xi xOpp) p)) := rfl

/-- Logical characterization of `IsJointlyConvexGNEP`. -/
@[simp, grind =]
theorem isJointlyConvexGNEP_iff (G : ParametricGNEP N n nP nG nH) :
    G.IsJointlyConvexGNEP ↔
      (∀ p ∈ G.paramSet, IsClosed (G.feasibleSet p) ∧ Convex ℝ (G.feasibleSet p)) ∧
        ∀ p ∈ G.paramSet, ∀ (i : Fin N) (xOpp : OpponentSpace n i),
          ConvexOn ℝ Set.univ (fun xi ↦ G.cost i (combineProfile xi xOpp) p) ∧
            Differentiable ℝ (fun xi ↦ G.cost i (combineProfile xi xOpp) p) := Iff.rfl

/-- Convexity of every unilateral slice `G.agentFeasibleSet i xOpp p` for a jointly convex GNEP. -/
theorem IsJointlyConvexGNEP.convex_agentFeasibleSet {G : ParametricGNEP N n nP nG nH}
    (h : G.IsJointlyConvexGNEP) {p : ParamSpace nP} (hp : p ∈ G.paramSet)
    (i : Fin N) (xOpp : OpponentSpace n i) : Convex ℝ (G.agentFeasibleSet i xOpp p) := by
  intro xi₁ h₁ xi₂ h₂ a b ha hb hab
  rw [G.mem_agentFeasibleSet_iff] at h₁ h₂ ⊢
  have hcomb : combineProfile (a • xi₁ + b • xi₂) xOpp =
      a • combineProfile xi₁ xOpp + b • combineProfile xi₂ xOpp := by
    have hxOpp : xOpp = a • xOpp + b • xOpp := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hxOpp]
    rw [combineProfile_add, combineProfile_smul, combineProfile_smul]
  rw [hcomb]; exact (h.1 p hp).2 h₁ h₂ ha hb hab

/-- Whenever each $x \mapsto g_j(x, p)$ is convex and each $x \mapsto h_t(x, p)$ is affine on
$\mathbb{R}^{n_x}$, the shared feasible set $X(p)$ is closed and convex. -/
theorem isClosed_and_convex_feasibleSet_of_convex_affine (G : ParametricGNEP N n nP nG nH)
    {p : ParamSpace nP} (hIneq : ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ G.ineqConstr x p j))
    (hEq : ∀ t : Fin nH, ∃ (L : JointSpace n →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, G.eqConstr x p t = L x + c) :
    IsClosed (G.feasibleSet p) ∧ Convex ℝ (G.feasibleSet p) := by
  refine ⟨?_, ?_⟩
  · have hset : G.feasibleSet p =
        (⋂ j : Fin nG, {x | G.ineqConstr x p j ≤ 0}) ∩
          (⋂ t : Fin nH, {x | G.eqConstr x p t = 0}) := by
      ext x
      simp only [G.mem_feasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) (isClosed_iInter fun t ↦ ?_)
    · exact isClosed_le (continuousOn_univ.mp ((hIneq j).continuousOn isOpen_univ)) continuous_const
    · obtain ⟨L, c, hLc⟩ := hEq t; simp_rw [hLc]
      exact isClosed_eq (L.continuous_of_finiteDimensional.add continuous_const) continuous_const
  · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    rw [G.mem_feasibleSet_iff] at hx₁ hx₂ ⊢
    refine ⟨fun j ↦ ?_, fun t ↦ ?_⟩
    · have hc := (hIneq j).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
      dsimp only [smul_eq_mul] at hc; nlinarith [hx₁.1 j, hx₂.1 j]
    · obtain ⟨L, c, hLc⟩ := hEq t
      have he₁ : L x₁ = -c := by have h0 := hx₁.2 t; rw [hLc] at h0; linarith
      have he₂ : L x₂ = -c := by have h0 := hx₂.2 t; rw [hLc] at h0; linarith
      rw [hLc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he₁, he₂]
      calc a * -c + b * -c + c = (1 - (a + b)) * c := by ring
        _ = 0 := by rw [hab]; ring

/-- Pseudo-gradient operator $F(x, p) = (\nabla_{x_i} J_i(x_i, x_{-i}, p))_{i=1}^N$ of `G`. -/
noncomputable def pseudoGradient (G : ParametricGNEP N n nP nG nH)
    (x : JointSpace n) (p : ParamSpace nP) : JointSpace n :=
  WithLp.toLp 2 (fun i ↦
    gradient (fun xi ↦ G.cost i (combineProfile xi (opponentProfile x i)) p) (x i))

/-- Definitional unfolding of `pseudoGradient`. -/
theorem pseudoGradient_def (G : ParametricGNEP N n nP nG nH)
    (x : JointSpace n) (p : ParamSpace nP) :
    G.pseudoGradient x p = WithLp.toLp 2 (fun i ↦
      gradient (fun xi ↦ G.cost i (combineProfile xi (opponentProfile x i)) p) (x i)) := rfl

/-- Agent-$i$ block of `G.pseudoGradient x p`. -/
@[simp, grind =]
theorem pseudoGradient_apply (G : ParametricGNEP N n nP nG nH)
    (x : JointSpace n) (p : ParamSpace nP) (i : Fin N) :
    G.pseudoGradient x p i =
      gradient (fun xi ↦ G.cost i (combineProfile xi (opponentProfile x i)) p) (x i) := rfl

/-- Inner product expansion of `G.pseudoGradient x p` against a joint vector $z$. -/
theorem inner_pseudoGradient_eq_sum (G : ParametricGNEP N n nP nG nH)
    (x z : JointSpace n) (p : ParamSpace nP) :
    inner ℝ (G.pseudoGradient x p) z =
      ∑ i, inner ℝ
        (gradient (fun xi ↦ G.cost i (combineProfile xi (opponentProfile x i)) p) (x i)) (z i) := by
  rw [inner_eq_sum]; rfl

attribute [irreducible] pseudoGradient

/-- Joint decision $x^\star$ is a variational generalized Nash equilibrium (v-GNE) of `G` at
parameter $p$ if $x^\star$ solves $\mathrm{VI}(X(p), F(\cdot, p))$. -/
def IsVGNE (G : ParametricGNEP N n nP nG nH) (p : ParamSpace nP) (xStar : JointSpace n) : Prop :=
  GameTheory.IsVariationalInequalitySol (G.feasibleSet p) (fun x ↦ G.pseudoGradient x p) xStar

/-- Definitional unfolding of `IsVGNE`. -/
theorem isVGNE_def (G : ParametricGNEP N n nP nG nH) (p : ParamSpace nP) (xStar : JointSpace n) :
    G.IsVGNE p xStar = GameTheory.IsVariationalInequalitySol (G.feasibleSet p)
      (fun x ↦ G.pseudoGradient x p) xStar := rfl

/-- Explicit Stampacchia variational inequality characterization of `IsVGNE`. -/
@[simp, grind =]
theorem isVGNE_iff (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP} {xStar : JointSpace n} :
    G.IsVGNE p xStar ↔ xStar ∈ G.feasibleSet p ∧
      ∀ y ∈ G.feasibleSet p, 0 ≤ inner ℝ (G.pseudoGradient xStar p) (y - xStar) :=
  GameTheory.isVariationalInequalitySol_iff

/-- Parametric variational GNE mapping on `G.paramSet`. -/
def IsParametricVGNE (G : ParametricGNEP N n nP nG nH)
    (xStar : ParamSpace nP → JointSpace n) : Prop := ∀ p ∈ G.paramSet, G.IsVGNE p (xStar p)

/-- Definitional unfolding of `IsParametricVGNE`. -/
theorem isParametricVGNE_def (G : ParametricGNEP N n nP nG nH)
    (xStar : ParamSpace nP → JointSpace n) :
    G.IsParametricVGNE xStar = ∀ p ∈ G.paramSet, G.IsVGNE p (xStar p) := rfl

/-- Logical characterization of `IsParametricVGNE`. -/
@[simp, grind =]
theorem isParametricVGNE_iff (G : ParametricGNEP N n nP nG nH)
    {xStar : ParamSpace nP → JointSpace n} :
    G.IsParametricVGNE xStar ↔ ∀ p ∈ G.paramSet, G.IsVGNE p (xStar p) := Iff.rfl

/-- Every variational GNE of a jointly convex GNEP at $p \in \mathcal{P}$ is a GNE. -/
theorem IsVGNE.isGNE {G : ParametricGNEP N n nP nG nH} {p : ParamSpace nP}
    {xStar : JointSpace n} (hJC : G.IsJointlyConvexGNEP) (hp : p ∈ G.paramSet)
    (hVGNE : G.IsVGNE p xStar) : G.IsGNE p xStar := by
  obtain ⟨hx_feas, hvi_all⟩ := G.isVGNE_iff.mp hVGNE
  rw [G.isGNE_iff]
  refine ⟨hx_feas, fun i ↦ (G.isBestResponse_iff).mpr ?_⟩
  have hx_slice : xStar i ∈ G.agentFeasibleSet i (opponentProfile xStar i) p :=
    G.mem_agentFeasibleSet_self hx_feas i
  refine ⟨hx_slice, fun yi hyi ↦ ?_⟩
  let C : Set (AgentSpace n i) := G.agentFeasibleSet i (opponentProfile xStar i) p
  let f : AgentSpace n i → ℝ :=
    fun xi ↦ G.cost i (combineProfile xi (opponentProfile xStar i)) p
  have hconc : ConcaveOn ℝ C (fun xi ↦ -f xi) :=
    (((hJC.2 p hp i _).1).subset (Set.subset_univ C)
      (hJC.convex_agentFeasibleSet hp i (opponentProfile xStar i))).neg
  have hdiff_f : DifferentiableAt ℝ f (xStar i) := (hJC.2 p hp i _).2 (xStar i)
  have hgrad_le : ∀ zi ∈ C, inner ℝ (gradient (fun xi ↦ -f xi) (xStar i)) (zi - xStar i) ≤ 0 := by
    intro zi hzi
    have hvi := hvi_all _ ((G.mem_agentFeasibleSet_opponentProfile_iff).mp hzi)
    rw [inner_updateAgent_sub_self, G.pseudoGradient_apply] at hvi
    rw [gradient_neg_eq hdiff_f, inner_neg_left]; linarith
  have hmax := (GameTheory.forall_le_iff_inner_gradient_le_zero hconc hx_slice hdiff_f.neg).mpr
    hgrad_le yi hyi
  dsimp only [f] at hmax; linarith

/-- Every parametric variational GNE of a jointly convex GNEP is a parametric GNE. -/
theorem IsParametricVGNE.isParametricGNE {G : ParametricGNEP N n nP nG nH}
    {xStar : ParamSpace nP → JointSpace n} (hJC : G.IsJointlyConvexGNEP)
    (hPV : G.IsParametricVGNE xStar) : G.IsParametricGNE xStar :=
  (G.isParametricGNE_iff).mpr fun p hp ↦ (hPV p hp).isGNE hJC hp

/-- Euclidean metric projection $\Pi_{X(p)}(y)$ onto $X(p)$ whenever $X(p)$ is nonempty, closed,
and convex (returning $y$ outside that domain). -/
noncomputable def feasibleProj (G : ParametricGNEP N n nP nG nH)
    (p : ParamSpace nP) (y : JointSpace n) : JointSpace n := by
  classical
  exact if h : (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧ Convex ℝ (G.feasibleSet p)
    then GameTheory.hilbertProjection (G.feasibleSet p) h.1 h.2.1.isComplete h.2.2 y else y

/-- On any nonempty closed convex `G.feasibleSet p`, `G.feasibleProj p` equals
`GameTheory.hilbertProjection`. -/
theorem feasibleProj_eq_hilbertProjection (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    (hne : (G.feasibleSet p).Nonempty) (hclosed : IsClosed (G.feasibleSet p))
    (hconv : Convex ℝ (G.feasibleSet p)) (y : JointSpace n) :
    G.feasibleProj p y =
      GameTheory.hilbertProjection (G.feasibleSet p) hne hclosed.isComplete hconv y := by
  change (by classical exact if h :
      (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧ Convex ℝ (G.feasibleSet p)
    then GameTheory.hilbertProjection (G.feasibleSet p) h.1 h.2.1.isComplete h.2.2 y else y) = _
  split_ifs with h
  · rfl
  · exact absurd ⟨hne, hclosed, hconv⟩ h

attribute [irreducible] feasibleProj

/-- Membership `G.feasibleProj p y ∈ G.feasibleSet p`. -/
theorem feasibleProj_mem (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    (hne : (G.feasibleSet p).Nonempty) (hclosed : IsClosed (G.feasibleSet p))
    (hconv : Convex ℝ (G.feasibleSet p)) (y : JointSpace n) :
    G.feasibleProj p y ∈ G.feasibleSet p := by
  rw [G.feasibleProj_eq_hilbertProjection hne hclosed hconv]
  exact GameTheory.hilbertProjection_mem (G.feasibleSet p) hne hclosed.isComplete hconv y

/-- Every feasible point $y \in X(p)$ is fixed by `G.feasibleProj p`. -/
theorem feasibleProj_eq_self (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    (hclosed : IsClosed (G.feasibleSet p)) (hconv : Convex ℝ (G.feasibleSet p))
    {y : JointSpace n} (hy : y ∈ G.feasibleSet p) : G.feasibleProj p y = y := by
  rw [G.feasibleProj_eq_hilbertProjection ⟨y, hy⟩ hclosed hconv]
  exact GameTheory.hilbertProjection_eq_self ⟨y, hy⟩ hclosed.isComplete hconv hy

/-- Obtuse-angle variational inequality for `G.feasibleProj p`. -/
theorem inner_feasibleProj_le_zero (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    (hne : (G.feasibleSet p).Nonempty) (hclosed : IsClosed (G.feasibleSet p))
    (hconv : Convex ℝ (G.feasibleSet p)) (y : JointSpace n)
    {z : JointSpace n} (hz : z ∈ G.feasibleSet p) :
    inner ℝ (y - G.feasibleProj p y) (z - G.feasibleProj p y) ≤ 0 := by
  rw [G.feasibleProj_eq_hilbertProjection hne hclosed hconv]
  exact GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv y hz

/-- Distance-minimizing property of `G.feasibleProj p` against any feasible point $z \in X(p)$. -/
theorem norm_sub_feasibleProj_le_of_mem (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP}
    (hclosed : IsClosed (G.feasibleSet p)) (hconv : Convex ℝ (G.feasibleSet p))
    (y : JointSpace n) {z : JointSpace n} (hz : z ∈ G.feasibleSet p) :
    ‖y - G.feasibleProj p y‖ ≤ ‖y - z‖ := by
  rw [G.feasibleProj_eq_hilbertProjection ⟨z, hz⟩ hclosed hconv]
  exact norm_sub_hilbertProjection_le_of_mem ⟨z, hz⟩ hclosed.isComplete hconv y hz

end ParametricGNEP
end JointlyConvexAndVGNE

/-! ### Strong Variational Stability, Monotonicity Implication, and Equilibrium Uniqueness -/

section StrongVariationalStability

/-- An operator $F : E \to E$ is strongly variationally stable (SVS) on $K \subseteq E$ at
$x^\star \in E$ with modulus $\nu > 0$ if $\langle F(x), x - x^\star \rangle \ge
\nu \|x - x^\star\|^2$ for all $x \in K$. -/
def IsStronglyVariationallyStableAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set E) (ν : ℝ) (F : E → E) (xStar : E) : Prop :=
  0 < ν ∧ ∀ x ∈ K, ν * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x) (x - xStar)

/-- Definitional unfolding of `IsStronglyVariationallyStableAt`. -/
theorem isStronglyVariationallyStableAt_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (ν : ℝ) (F : E → E) (xStar : E) :
    IsStronglyVariationallyStableAt K ν F xStar =
      (0 < ν ∧ ∀ x ∈ K, ν * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x) (x - xStar)) := rfl

/-- Logical characterization of `IsStronglyVariationallyStableAt`. -/
@[simp, grind =]
theorem isStronglyVariationallyStableAt_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {ν : ℝ} {F : E → E} {xStar : E} :
    IsStronglyVariationallyStableAt K ν F xStar ↔
      0 < ν ∧ ∀ x ∈ K, ν * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x) (x - xStar) := Iff.rfl

/-- Every $\nu$-strongly monotone operator ($\nu > 0$) on $K$ is strongly variationally stable with
modulus $\nu$ at any solution $x^\star$ of $\mathrm{VI}(K, F)$. -/
theorem isStronglyVariationallyStableAt_of_stronglyMonotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {ν : ℝ} {F : E → E} {xStar : E} (hν : 0 < ν)
    (hMono : GameTheory.IsStronglyMonotoneOperatorOn K ν F)
    (hVI : GameTheory.IsVariationalInequalitySol K F xStar) :
    IsStronglyVariationallyStableAt K ν F xStar := by
  refine ⟨hν, fun x hx ↦ ?_⟩
  have hm := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hMono) x hx xStar hVI.mem
  rw [inner_sub_left] at hm; linarith [hVI.inner_nonneg hx]

/-- Strong variational stability of $F$ at $x^\star \in K$ implies uniqueness of the variational
inequality solution: any solution $y$ of $\mathrm{VI}(K, F)$ equals $x^\star$. -/
theorem eq_of_isVariationalInequalitySol_of_strVS {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {ν : ℝ} {F : E → E} {xStar y : E} (hxStar : xStar ∈ K)
    (hSVS : IsStronglyVariationallyStableAt K ν F xStar)
    (hy : GameTheory.IsVariationalInequalitySol K F y) : y = xStar := by
  have hvi := hy.inner_nonneg hxStar
  rw [show xStar - y = -(y - xStar) by abel, inner_neg_right] at hvi
  have hsq0 : ‖y - xStar‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith [hSVS.2 y hy.mem]) hSVS.1
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - xStar)]))

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- Uniqueness of the variational GNE at parameter $p$ under strong variational stability at a
feasible reference equilibrium $x^\star \in X(p)$. -/
theorem eq_of_isVGNE_of_strVS (G : ParametricGNEP N n nP nG nH) {p : ParamSpace nP} {ν : ℝ}
    {xStar y : JointSpace n} (hxStar : xStar ∈ G.feasibleSet p)
    (hSVS : IsStronglyVariationallyStableAt (G.feasibleSet p) ν (G.pseudoGradient · p) xStar)
    (hy : G.IsVGNE p y) : y = xStar :=
  eq_of_isVariationalInequalitySol_of_strVS hxStar hSVS hy

/-- Uniform strong variational stability structure for a parametric GNEP on $\mathcal{P}$. -/
def IsUniformlySVSGNEP (G : ParametricGNEP N n nP nG nH) (ν : ℝ)
    (xStar : ParamSpace nP → JointSpace n) : Prop :=
  G.IsJointlyConvexGNEP ∧ 0 < ν ∧ G.IsParametricVGNE xStar ∧
    ContinuousOn (fun xp : JointSpace n × ParamSpace nP ↦ G.pseudoGradient xp.1 xp.2)
      (Set.univ ×ˢ G.paramSet) ∧
    ∀ p ∈ G.paramSet,
      IsStronglyVariationallyStableAt (G.feasibleSet p) ν (G.pseudoGradient · p) (xStar p)

/-- Definitional unfolding of `IsUniformlySVSGNEP`. -/
theorem isUniformlySVSGNEP_def (G : ParametricGNEP N n nP nG nH) (ν : ℝ)
    (xStar : ParamSpace nP → JointSpace n) :
    G.IsUniformlySVSGNEP ν xStar =
      (G.IsJointlyConvexGNEP ∧ 0 < ν ∧ G.IsParametricVGNE xStar ∧
        ContinuousOn (fun xp : JointSpace n × ParamSpace nP ↦ G.pseudoGradient xp.1 xp.2)
          (Set.univ ×ˢ G.paramSet) ∧
        ∀ p ∈ G.paramSet,
          IsStronglyVariationallyStableAt (G.feasibleSet p) ν
            (G.pseudoGradient · p) (xStar p)) := rfl

/-- Logical characterization of `IsUniformlySVSGNEP`. -/
@[simp, grind =]
theorem isUniformlySVSGNEP_iff (G : ParametricGNEP N n nP nG nH) {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} :
    G.IsUniformlySVSGNEP ν xStar ↔
      G.IsJointlyConvexGNEP ∧ 0 < ν ∧ G.IsParametricVGNE xStar ∧
        ContinuousOn (fun xp : JointSpace n × ParamSpace nP ↦ G.pseudoGradient xp.1 xp.2)
          (Set.univ ×ˢ G.paramSet) ∧
        ∀ p ∈ G.paramSet,
          IsStronglyVariationallyStableAt (G.feasibleSet p) ν
            (G.pseudoGradient · p) (xStar p) := Iff.rfl

/-- Every uniformly SVS equilibrium mapping is a parametric GNE on `G.paramSet`. -/
theorem IsUniformlySVSGNEP.isParametricGNE {G : ParametricGNEP N n nP nG nH} {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (h : G.IsUniformlySVSGNEP ν xStar) :
    G.IsParametricGNE xStar := h.2.2.1.isParametricGNE h.1

/-- Feasibility `xStar p ∈ G.feasibleSet p` for `p ∈ G.paramSet`. -/
theorem IsUniformlySVSGNEP.mem_feasibleSet {G : ParametricGNEP N n nP nG nH} {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (h : G.IsUniformlySVSGNEP ν xStar)
    {p : ParamSpace nP} (hp : p ∈ G.paramSet) : xStar p ∈ G.feasibleSet p :=
  (G.isVGNE_iff.mp (h.2.2.1 p hp)).1

/-- Pointwise uniqueness of the variational GNE `xStar p` at every `p ∈ G.paramSet`. -/
theorem IsUniformlySVSGNEP.unique_vGNE {G : ParametricGNEP N n nP nG nH} {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (h : G.IsUniformlySVSGNEP ν xStar)
    {p : ParamSpace nP} (hp : p ∈ G.paramSet) {y : JointSpace n} (hy : G.IsVGNE p y) :
    y = xStar p := G.eq_of_isVGNE_of_strVS (h.mem_feasibleSet hp) (h.2.2.2.2 p hp) hy

end ParametricGNEP
end StrongVariationalStability

/-! ### Robinson–Slater Error Bound and Local Lipschitz Projection Residuals -/

section SlaterAndProjectionLipschitz

/-- Closedness of `{x | ∀ j, g x j ≤ 0}` for convex component functions on `JointSpace n`. -/
theorem isClosed_sublevel_of_convex {N : ℕ} {n : Fin N → ℕ} {nG : ℕ}
    {g : JointSpace n → EuclideanSpace ℝ (Fin nG)}
    (hConv : ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ g x j)) :
    IsClosed {x : JointSpace n | ∀ j : Fin nG, g x j ≤ 0} := by
  rw [show {x : JointSpace n | ∀ j : Fin nG, g x j ≤ 0} = ⋂ j, {x | g x j ≤ 0} by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
  exact isClosed_iInter fun j ↦
    isClosed_le (continuousOn_univ.mp ((hConv j).continuousOn isOpen_univ)) continuous_const

/-- Convexity of `{x | ∀ j, g x j ≤ 0}` for convex component functions. -/
theorem convex_sublevel_of_convex {N : ℕ} {n : Fin N → ℕ} {nG : ℕ}
    {g : JointSpace n → EuclideanSpace ℝ (Fin nG)}
    (hConv : ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ g x j)) :
    Convex ℝ {x : JointSpace n | ∀ j : Fin nG, g x j ≤ 0} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab j
  have hc := (hConv j).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  dsimp only [smul_eq_mul] at hc; nlinarith [hx₁ j, hx₂ j]

private theorem exists_feasible_combo_of_slater {N : ℕ} {n : Fin N → ℕ} {nG : ℕ} (hnG : 0 < nG)
    {g : JointSpace n → EuclideanSpace ℝ (Fin nG)}
    (hConv : ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ g x j))
    {xBar : JointSpace n} {σ : ℝ} (hσ : 0 < σ) (hxBar : ∀ j : Fin nG, g xBar j ≤ -σ)
    (x : JointSpace n) :
    ∃ z : JointSpace n, (∀ j : Fin nG, g z j ≤ 0) ∧
      ‖x - z‖ ≤ (‖x - xBar‖ / σ) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hnG⟩⟩) (fun j ↦ max (g x j) 0) := by
  have hFinNe : (Finset.univ : Finset (Fin nG)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hnG⟩⟩
  let v : ℝ := Finset.univ.sup' hFinNe (fun j ↦ max (g x j) 0)
  have hv_nonneg : 0 ≤ v := le_trans (le_max_right _ _)
    (Finset.le_sup' (fun j : Fin nG ↦ max (g x j) 0) (Finset.mem_univ ⟨0, hnG⟩))
  have hvσ_pos : 0 < v + σ := by linarith
  let lam : ℝ := v / (v + σ)
  have hlam_nonneg : 0 ≤ lam := div_nonneg hv_nonneg hvσ_pos.le
  have h1lam_eq : 1 - lam = σ / (v + σ) := by dsimp only [lam]; field_simp [hvσ_pos.ne']; ring
  have h1lam_nonneg : 0 ≤ 1 - lam := h1lam_eq ▸ div_nonneg hσ.le hvσ_pos.le
  refine ⟨(1 - lam) • x + lam • xBar, fun j ↦ ?_, ?_⟩
  · have hc := (hConv j).2 (Set.mem_univ x) (Set.mem_univ xBar)
      h1lam_nonneg hlam_nonneg (sub_add_cancel 1 lam)
    dsimp only [smul_eq_mul] at hc
    have hgx : g x j ≤ v := le_trans (le_max_left (g x j) 0)
      (Finset.le_sup' (fun k : Fin nG ↦ max (g x k) 0) (Finset.mem_univ j))
    have hzero : (1 - lam) * v + lam * (-σ) = 0 := by
      rw [h1lam_eq]; dsimp only [lam]; field_simp [hvσ_pos.ne']; ring
    nlinarith [hxBar j]
  · have hxz : x - ((1 - lam) • x + lam • xBar) = lam • (x - xBar) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    calc ‖x - ((1 - lam) • x + lam • xBar)‖
        = lam * ‖x - xBar‖ := by rw [hxz, norm_smul, Real.norm_of_nonneg hlam_nonneg]
      _ ≤ (v / σ) * ‖x - xBar‖ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hv_nonneg hσ (by linarith)) (norm_nonneg _)
      _ = (‖x - xBar‖ / σ) * v := by ring

/-- **Robinson–Slater convex inequality error bound**: if each $x \mapsto g_j(x)$ is convex on
$\mathbb{R}^{n_x}$ and $\exists \bar{x},\, \forall j,\, g_j(\bar{x}) < 0$, then on every bounded
subset $B \subseteq \mathbb{R}^{n_x}$ there exists $\kappa > 0$ such that
$\|x - \Pi_K(x)\| \le \kappa \sum_{j=1}^{n_g} \max(g_j(x), 0)$ for all $x \in B$. -/
theorem slater_convex_error_bound {N : ℕ} {n : Fin N → ℕ} {nG : ℕ}
    {g : JointSpace n → EuclideanSpace ℝ (Fin nG)}
    (hConv : ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ g x j))
    (hSlater : ∃ xBar : JointSpace n, ∀ j : Fin nG, g xBar j < 0)
    {B : Set (JointSpace n)} (hB : Bornology.IsBounded B) :
    ∃ κ > 0, ∀ x ∈ B,
      ‖x - GameTheory.hilbertProjection {y | ∀ j, g y j ≤ 0}
        ⟨hSlater.choose, fun j ↦ (hSlater.choose_spec j).le⟩
        (isClosed_sublevel_of_convex hConv).isComplete
        (convex_sublevel_of_convex hConv) x‖ ≤ κ * ∑ j : Fin nG, max (g x j) 0 := by
  set K : Set (JointSpace n) := {y | ∀ j, g y j ≤ 0}
  let hne : K.Nonempty := ⟨hSlater.choose, fun j ↦ (hSlater.choose_spec j).le⟩
  let hclosed : IsClosed K := isClosed_sublevel_of_convex hConv
  let hconv : Convex ℝ K := convex_sublevel_of_convex hConv
  rcases Nat.eq_zero_or_pos nG with rfl | hnG
  · refine ⟨1, one_pos, fun x _ ↦ ?_⟩
    rw [GameTheory.hilbertProjection_eq_self hne hclosed.isComplete hconv (fun j ↦ Fin.elim0 j),
      sub_self, norm_zero]; simp
  · have hFinNe : (Finset.univ : Finset (Fin nG)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hnG⟩⟩
    obtain ⟨xBar, hxBar⟩ := hSlater
    let σ : ℝ := Finset.univ.inf' hFinNe (fun j ↦ -g xBar j)
    have hσ_pos : 0 < σ := (Finset.lt_inf'_iff hFinNe).mpr fun j _ ↦ by linarith [hxBar j]
    have hxBar_le : ∀ j : Fin nG, g xBar j ≤ -σ := fun j ↦ by
      linarith [Finset.inf'_le (fun k : Fin nG ↦ -g xBar k) (Finset.mem_univ j)]
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
    let D : ℝ := max C 0 + ‖xBar‖ + 1
    have hD_pos : 0 < D := by linarith [le_max_right C 0, norm_nonneg xBar]
    refine ⟨D / σ, div_pos hD_pos hσ_pos, fun x hxB ↦ ?_⟩
    obtain ⟨z, hzK, hxz⟩ := exists_feasible_combo_of_slater hnG hConv hσ_pos hxBar_le x
    have hD_bound : ‖x - xBar‖ ≤ D := by
      linarith [norm_sub_le x xBar, le_trans (hC x hxB) (le_max_left C 0)]
    have hv_nonneg : 0 ≤ Finset.univ.sup' hFinNe (fun j ↦ max (g x j) 0) :=
      le_trans (le_max_right _ _)
        (Finset.le_sup' (fun j : Fin nG ↦ max (g x j) 0) (Finset.mem_univ ⟨0, hnG⟩))
    have hv_sum : Finset.univ.sup' hFinNe (fun j ↦ max (g x j) 0) ≤ ∑ j, max (g x j) 0 :=
      (Finset.sup'_le_iff hFinNe _).mpr fun j _ ↦
        Finset.single_le_sum (fun k _ ↦ le_max_right (g x k) 0) (Finset.mem_univ j)
    exact le_trans (norm_sub_hilbertProjection_le_of_mem hne hclosed.isComplete hconv x hzK)
      (le_trans hxz (mul_le_mul (div_le_div_of_nonneg_right hD_bound hσ_pos.le) hv_sum hv_nonneg
        (div_pos hD_pos hσ_pos).le))

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- Local Lipschitz projection residual condition across $\mathcal{P}$: every $X(p)$ ($p \in
\mathcal{P}$) is nonempty, closed, and convex, and around each $p \in \mathcal{P}$ there exist
$\delta > 0$ and $c_p > 0$ such that $\|x^\star(q) - \Pi_{X(p)}(x^\star(q))\| \le c_p \|p - q\|$
for all $q \in \mathcal{P} \cap B_\delta(p)$. -/
def IsLocallyLipschitzFeasibleProj (G : ParametricGNEP N n nP nG nH)
    (xStar : ParamSpace nP → JointSpace n) : Prop :=
  (∀ p ∈ G.paramSet, (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧
      Convex ℝ (G.feasibleSet p)) ∧
    ∀ p ∈ G.paramSet, ∃ δ > 0, ∃ cp > 0, ∀ q ∈ G.paramSet ∩ Metric.ball p δ,
      ‖xStar q - G.feasibleProj p (xStar q)‖ ≤ cp * ‖p - q‖

/-- Definitional unfolding of `IsLocallyLipschitzFeasibleProj`. -/
theorem isLocallyLipschitzFeasibleProj_def (G : ParametricGNEP N n nP nG nH)
    (xStar : ParamSpace nP → JointSpace n) :
    G.IsLocallyLipschitzFeasibleProj xStar =
      ((∀ p ∈ G.paramSet, (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧
          Convex ℝ (G.feasibleSet p)) ∧
        ∀ p ∈ G.paramSet, ∃ δ > 0, ∃ cp > 0, ∀ q ∈ G.paramSet ∩ Metric.ball p δ,
          ‖xStar q - G.feasibleProj p (xStar q)‖ ≤ cp * ‖p - q‖) := rfl

/-- Logical characterization of `IsLocallyLipschitzFeasibleProj`. -/
@[simp, grind =]
theorem isLocallyLipschitzFeasibleProj_iff (G : ParametricGNEP N n nP nG nH)
    {xStar : ParamSpace nP → JointSpace n} :
    G.IsLocallyLipschitzFeasibleProj xStar ↔
      (∀ p ∈ G.paramSet, (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧
          Convex ℝ (G.feasibleSet p)) ∧
        ∀ p ∈ G.paramSet, ∃ δ > 0, ∃ cp > 0, ∀ q ∈ G.paramSet ∩ Metric.ball p δ,
          ‖xStar q - G.feasibleProj p (xStar q)‖ ≤ cp * ‖p - q‖ := Iff.rfl

/-- Local boundedness of SVS equilibria around $p \in \mathcal{P}$: if $G$ is uniformly SVS and
admits a locally bounded feasible section $y(q) \in X(q)$ ($\|y(q)\| \le M_y$) on a relative
neighborhood $U_p$ of $p$ in $\mathcal{P}$, then $\|x^\star(q)\|$ is uniformly bounded on
$\mathcal{P} \cap B_{\delta_0}(p)$ for some $\delta_0 > 0$. -/
theorem exists_ball_norm_vGNE_le_of_strVS (G : ParametricGNEP N n nP nG nH) {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (hSVS : G.IsUniformlySVSGNEP ν xStar)
    {p : ParamSpace nP} (hp : p ∈ G.paramSet) {Up : Set (ParamSpace nP)}
    (hUp : Up ∈ nhdsWithin p G.paramSet) {My : ℝ} (hMy : 0 < My)
    {y : ParamSpace nP → JointSpace n} (hy : ∀ q ∈ Up, y q ∈ G.feasibleSet q ∧ ‖y q‖ ≤ My) :
    ∃ δ₀ > 0, ∃ R > 0, ∀ q ∈ G.paramSet ∩ Metric.ball p δ₀, ‖xStar q‖ ≤ R := by
  let By : Set (JointSpace n) := Metric.closedBall 0 My
  have hCompBy : IsCompact By := isCompact_closedBall 0 My
  have hBy_ne : By.Nonempty := ⟨0, Metric.mem_closedBall_self hMy.le⟩
  obtain ⟨z₀, _, hz₀_max⟩ := hCompBy.exists_isMaxOn hBy_ne
    ((hSVS.2.2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ ↦ ⟨Set.mem_univ _, hp⟩)).norm)
  let MF : ℝ := ‖G.pseudoGradient z₀ p‖
  have hMF_nonneg : 0 ≤ MF := norm_nonneg _
  have hPointwise : ∀ z ∈ By, ∃ rz > 0, ∀ z' : JointSpace n, ∀ q ∈ G.paramSet,
      dist (z', q) (z, p) < rz → ‖G.pseudoGradient z' q‖ ≤ MF + 1 := by
    intro z hz
    obtain ⟨rz, hrz_pos, hrz⟩ := Metric.continuousWithinAt_iff.mp
      ((hSVS.2.2.2.1 (z, p) ⟨Set.mem_univ z, hp⟩).norm) 1 one_pos
    refine ⟨rz, hrz_pos, fun z' q hq hdist ↦ ?_⟩
    have hd := hrz ⟨Set.mem_univ z', hq⟩ hdist; rw [Real.dist_eq] at hd; dsimp only at hd
    have hmax_z : ‖G.pseudoGradient z p‖ ≤ MF := hz₀_max hz
    linarith [abs_lt.mp hd]
  choose r hr_pos hr_bound using fun z : ↥By ↦ hPointwise z.1 z.2
  obtain ⟨t, ht_cover⟩ := hCompBy.elim_finite_subcover
    (fun z : ↥By ↦ Metric.ball z.1 (r z)) (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩)
  have ht_ne : t.Nonempty := by
    rcases hBy_ne with ⟨w, hw⟩; obtain ⟨z, hzt, _⟩ := Set.mem_iUnion₂.mp (ht_cover hw)
    exact ⟨z, hzt⟩
  let δ₁ : ℝ := t.inf' ht_ne r
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ hr_pos z
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hUp
  have hν : 0 < ν := hSVS.2.1
  refine ⟨min δ₁ r₀, lt_min hδ₁_pos hr₀_pos, My + (MF + 1) / ν, by positivity,
    fun q ⟨hqP, hqBall⟩ ↦ ?_⟩
  obtain ⟨hyq_feas, hyq_norm⟩ := hy q (hr₀_sub ⟨Metric.mem_ball.mpr
    (lt_of_lt_of_le (Metric.mem_ball.mp hqBall) (min_le_right _ _)), hqP⟩)
  obtain ⟨z, hzt, hyq_ball⟩ := Set.mem_iUnion₂.mp (ht_cover
    (by simpa [By, Metric.mem_closedBall, dist_zero_right] using hyq_norm))
  have hF_le : ‖G.pseudoGradient (y q) q‖ ≤ MF + 1 :=
    hr_bound z (y q) q hqP (max_lt (Metric.mem_ball.mp hyq_ball)
      (lt_of_lt_of_le (lt_of_lt_of_le (Metric.mem_ball.mp hqBall) (min_le_left _ _))
        (Finset.inf'_le r hzt)))
  have hsvs_q := (hSVS.2.2.2.2 q hqP).2 (y q) hyq_feas
  have hcs : inner ℝ (G.pseudoGradient (y q) q) (y q - xStar q) ≤ (MF + 1) * ‖y q - xStar q‖ :=
    le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hF_le (norm_nonneg _))
  have hdiff_le : ‖y q - xStar q‖ ≤ (MF + 1) / ν := by
    rcases eq_or_lt_of_le (norm_nonneg (y q - xStar q)) with h0 | hd_pos
    · rw [← h0]; positivity
    · have hsq : (‖y q - xStar q‖ * ν) * ‖y q - xStar q‖ ≤ (MF + 1) * ‖y q - xStar q‖ := by
        calc (‖y q - xStar q‖ * ν) * ‖y q - xStar q‖ = ν * ‖y q - xStar q‖ ^ 2 := by ring
          _ ≤ (MF + 1) * ‖y q - xStar q‖ := le_trans hsvs_q hcs
      exact (le_div_iff₀ hν).mpr (le_of_mul_le_mul_right hsq hd_pos)
  have htri : ‖xStar q‖ ≤ ‖y q‖ + ‖y q - xStar q‖ := by
    calc ‖xStar q‖ = ‖y q - (y q - xStar q)‖ := by congr 1; abel
      _ ≤ ‖y q‖ + ‖y q - xStar q‖ := norm_sub_le _ _
  linarith

private theorem dist_feasibleProj_le_of_slater_lipschitz (G : ParametricGNEP N n nP nG 0)
    {p : ParamSpace nP} (hp : p ∈ G.paramSet)
    (hConvG : ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ G.ineqConstr x p j))
    (hLip : ∃ L : Fin nG → JointSpace n → ℝ, (∀ j, Continuous (L j)) ∧
      ∀ x, ∀ p ∈ G.paramSet, ∀ q ∈ G.paramSet, ∀ j,
        |G.ineqConstr x p j - G.ineqConstr x q j| ≤ L j x * ‖p - q‖)
    (hSlater : ∃ xBar : JointSpace n, ∀ j : Fin nG, G.ineqConstr xBar p j < 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ cp > 0, ∀ q ∈ G.paramSet, ∀ x ∈ Metric.closedBall (0 : JointSpace n) R,
      x ∈ G.feasibleSet q → ‖x - G.feasibleProj p x‖ ≤ cp * ‖p - q‖ := by
  let Xcomp : Set (JointSpace n) := Metric.closedBall 0 R
  obtain ⟨κ, hκ_pos, hErr⟩ := slater_convex_error_bound hConvG hSlater
    (Metric.isBounded_closedBall (x := (0 : JointSpace n)) (r := R))
  have hFeasSetEq : G.feasibleSet p = {z : JointSpace n | ∀ j, G.ineqConstr z p j ≤ 0} := by
    ext z; simp only [G.mem_feasibleSet_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun _ t ↦ Fin.elim0 t
  have hcc := G.isClosed_and_convex_feasibleSet_of_convex_affine hConvG (fun t ↦ Fin.elim0 t)
  have hne : (G.feasibleSet p).Nonempty :=
    ⟨hSlater.choose, (G.mem_feasibleSet_iff).mpr
      ⟨fun j ↦ (hSlater.choose_spec j).le, fun t ↦ Fin.elim0 t⟩⟩
  obtain ⟨L, hL_cont, hL_lip⟩ := hLip
  have hMaxL : ∀ j : Fin nG, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ x ∈ Xcomp, L j x ≤ Mj := fun j ↦ by
    obtain ⟨x₀, _, hx₀_max⟩ := (isCompact_closedBall (0 : JointSpace n) R).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hR.le⟩ (hL_cont j).continuousOn
    exact ⟨max (L j x₀) 0, le_max_right _ _, fun x hx ↦ le_trans (hx₀_max hx) (le_max_left _ _)⟩
  choose M hM_nonneg hM_bound using hMaxL
  let cp : ℝ := κ * (∑ j : Fin nG, M j) + 1
  have hcp_pos : 0 < cp := by
    have hs : 0 ≤ ∑ j : Fin nG, M j := Finset.sum_nonneg fun j _ ↦ hM_nonneg j
    positivity
  refine ⟨cp, hcp_pos, fun q hqP x hxX hxq ↦ ?_⟩
  rw [G.feasibleProj_eq_hilbertProjection hne hcc.1 hcc.2,
    hilbertProjection_congr_set hFeasSetEq _ _ _
      ⟨hSlater.choose, fun j ↦ (hSlater.choose_spec j).le⟩
      (isClosed_sublevel_of_convex hConvG).isComplete (convex_sublevel_of_convex hConvG) x]
  have hxq_feas : ∀ j : Fin nG, G.ineqConstr x q j ≤ 0 := ((G.mem_feasibleSet_iff).mp hxq).1
  have hSumViol : (∑ j : Fin nG, max (G.ineqConstr x p j) 0) ≤
      (∑ j : Fin nG, M j) * ‖p - q‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ max_le ?_ (mul_nonneg (hM_nonneg j) (norm_nonneg _))
    have habs : G.ineqConstr x p j - G.ineqConstr x q j ≤
        |G.ineqConstr x p j - G.ineqConstr x q j| := le_abs_self _
    have hMj_le := mul_le_mul_of_nonneg_right (hM_bound j x hxX) (norm_nonneg (p - q))
    linarith [hxq_feas j, hL_lip x p hp q hqP j]
  exact le_trans (hErr x hxX) (le_trans (mul_le_mul_of_nonneg_left hSumViol hκ_pos.le)
    (by dsimp only [cp]; nlinarith [norm_nonneg (p - q)]))

/-- Sufficient condition for local Lipschitz feasible-set projection residuals (`nH = 0`): if `G`
is uniformly SVS, admits a locally bounded feasible section around every $p \in \mathcal{P}$, and
has convex inequality constraints $g_j(\cdot, p)$ that are locally Lipschitz in $p$ with continuous
state-dependent moduli $L_j(x)$ and satisfy Slater's strict feasibility condition at each $p \in
\mathcal{P}$, then `G.IsLocallyLipschitzFeasibleProj xStar` holds. -/
theorem isLocallyLipschitzFeasibleProj_of_slater (G : ParametricGNEP N n nP nG 0) {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (hSVS : G.IsUniformlySVSGNEP ν xStar)
    (hBound : ∀ p ∈ G.paramSet, ∃ Up ∈ nhdsWithin p G.paramSet, ∃ My > 0,
      ∃ y : ParamSpace nP → JointSpace n, ∀ q ∈ Up, y q ∈ G.feasibleSet q ∧ ‖y q‖ ≤ My)
    (hConvG : ∀ p ∈ G.paramSet, ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ G.ineqConstr x p j))
    (hLip : ∃ L : Fin nG → JointSpace n → ℝ, (∀ j, Continuous (L j)) ∧
      ∀ x, ∀ p ∈ G.paramSet, ∀ q ∈ G.paramSet, ∀ j,
        |G.ineqConstr x p j - G.ineqConstr x q j| ≤ L j x * ‖p - q‖)
    (hSlater : ∀ p ∈ G.paramSet, ∃ xBar : JointSpace n, ∀ j : Fin nG, G.ineqConstr xBar p j < 0) :
    G.IsLocallyLipschitzFeasibleProj xStar := by
  refine ⟨fun p hp ↦ ⟨⟨xStar p, hSVS.mem_feasibleSet hp⟩, (hSVS.1.1 p hp).1, (hSVS.1.1 p hp).2⟩,
    fun p hp ↦ ?_⟩
  obtain ⟨Up, hUp, My, hMy, y, hy⟩ := hBound p hp
  obtain ⟨δ₀, hδ₀_pos, R, hR_pos, hR_bound⟩ :=
    G.exists_ball_norm_vGNE_le_of_strVS hSVS hp hUp hMy hy
  obtain ⟨cp, hcp_pos, hDist⟩ :=
    G.dist_feasibleProj_le_of_slater_lipschitz hp (hConvG p hp) hLip (hSlater p hp) hR_pos
  refine ⟨δ₀, hδ₀_pos, cp, hcp_pos, fun q hq ↦
    hDist q hq.1 (xStar q) ?_ (hSVS.mem_feasibleSet hq.1)⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hR_bound q hq

private theorem exists_slater_ball_of_lipschitz (G : ParametricGNEP N n nP nG 0)
    {p : ParamSpace nP} (hp : p ∈ G.paramSet)
    (hLip : ∃ L : Fin nG → JointSpace n → ℝ, (∀ j, Continuous (L j)) ∧
      ∀ x, ∀ p ∈ G.paramSet, ∀ q ∈ G.paramSet, ∀ j,
        |G.ineqConstr x p j - G.ineqConstr x q j| ≤ L j x * ‖p - q‖)
    {xBar : JointSpace n} (hxBar : ∀ j : Fin nG, G.ineqConstr xBar p j < 0) (hnG : 0 < nG) :
    ∃ r > 0, ∃ σ > 0, ∀ q ∈ G.paramSet ∩ Metric.ball p r,
      ∀ j : Fin nG, G.ineqConstr xBar q j ≤ -σ := by
  have hFinNe : (Finset.univ : Finset (Fin nG)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hnG⟩⟩
  obtain ⟨L, _, hL_lip⟩ := hLip
  let σ₀ : ℝ := Finset.univ.inf' hFinNe (fun j ↦ -G.ineqConstr xBar p j)
  have hσ₀_pos : 0 < σ₀ := (Finset.lt_inf'_iff hFinNe).mpr fun j _ ↦ by linarith [hxBar j]
  let ML : ℝ := Finset.univ.sup' hFinNe (fun j ↦ max (L j xBar) 0) + 1
  have hML_pos : 0 < ML := by
    have h0 := le_trans (le_max_right _ _)
      (Finset.le_sup' (fun j : Fin nG ↦ max (L j xBar) 0) (Finset.mem_univ ⟨0, hnG⟩))
    linarith
  refine ⟨(σ₀ / 2) / ML, div_pos (half_pos hσ₀_pos) hML_pos, σ₀ / 2, half_pos hσ₀_pos,
    fun q ⟨hqP, hqBall⟩ j ↦ ?_⟩
  have hqp_lt : ‖p - q‖ < (σ₀ / 2) / ML := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hqBall
  have hxBar_le : G.ineqConstr xBar p j ≤ -σ₀ := by
    linarith [Finset.inf'_le (fun k : Fin nG ↦ -G.ineqConstr xBar p k) (Finset.mem_univ j)]
  have hLj_le : L j xBar ≤ ML := by
    have hle := Finset.le_sup' (fun k : Fin nG ↦ max (L k xBar) 0) (Finset.mem_univ j)
    dsimp only [ML]; linarith [le_max_left (L j xBar) 0]
  have habs : G.ineqConstr xBar q j - G.ineqConstr xBar p j ≤
      |G.ineqConstr xBar p j - G.ineqConstr xBar q j| := by rw [abs_sub_comm]; exact le_abs_self _
  have hprod_le : L j xBar * ‖p - q‖ ≤ σ₀ / 2 := by
    calc L j xBar * ‖p - q‖ ≤ ML * ‖p - q‖ := mul_le_mul_of_nonneg_right hLj_le (norm_nonneg _)
      _ ≤ ML * ((σ₀ / 2) / ML) := mul_le_mul_of_nonneg_left hqp_lt.le hML_pos.le
      _ = σ₀ / 2 := by field_simp [hML_pos.ne']
  linarith [hL_lip xBar p hp q hqP j]

/-- Automatic local bounded feasible section under Slater's condition and parametric Lipschitz
inequality constraints (`nH = 0`). -/
theorem exists_bounded_feasible_of_slater_lipschitz (G : ParametricGNEP N n nP nG 0)
    (hLip : ∃ L : Fin nG → JointSpace n → ℝ, (∀ j, Continuous (L j)) ∧
      ∀ x, ∀ p ∈ G.paramSet, ∀ q ∈ G.paramSet, ∀ j,
        |G.ineqConstr x p j - G.ineqConstr x q j| ≤ L j x * ‖p - q‖)
    (hSlater : ∀ p ∈ G.paramSet, ∃ xBar : JointSpace n, ∀ j : Fin nG, G.ineqConstr xBar p j < 0) :
    ∀ p ∈ G.paramSet, ∃ Up ∈ nhdsWithin p G.paramSet, ∃ My > 0,
      ∃ y : ParamSpace nP → JointSpace n, ∀ q ∈ Up, y q ∈ G.feasibleSet q ∧ ‖y q‖ ≤ My := by
  intro p hp; obtain ⟨xBar, hxBar⟩ := hSlater p hp
  rcases Nat.eq_zero_or_pos nG with rfl | hnG
  · exact ⟨G.paramSet, self_mem_nhdsWithin, ‖xBar‖ + 1, by positivity, fun _ ↦ xBar,
      fun _ _ ↦ ⟨(G.mem_feasibleSet_iff).mpr ⟨fun j ↦ Fin.elim0 j, fun t ↦ Fin.elim0 t⟩,
        by linarith⟩⟩
  · obtain ⟨r, hr_pos, σ, hσ_pos, hBall⟩ := G.exists_slater_ball_of_lipschitz hp hLip hxBar hnG
    refine ⟨G.paramSet ∩ Metric.ball p r,
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hr_pos)),
      ‖xBar‖ + 1, by positivity, fun _ ↦ xBar, fun q hq ↦ ⟨?_, by linarith⟩⟩
    exact (G.mem_feasibleSet_iff).mpr
      ⟨fun j ↦ le_trans (hBall q hq j) (by linarith), fun t ↦ Fin.elim0 t⟩

/-- Streamlined corollary of `isLocallyLipschitzFeasibleProj_of_slater` discharging the local
bounded feasible section condition automatically via Slater's condition and Lipschitz constraints.
-/
theorem isLocallyLipschitzFeasibleProj_of_slater_auto (G : ParametricGNEP N n nP nG 0) {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (hSVS : G.IsUniformlySVSGNEP ν xStar)
    (hConvG : ∀ p ∈ G.paramSet, ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ G.ineqConstr x p j))
    (hLip : ∃ L : Fin nG → JointSpace n → ℝ, (∀ j, Continuous (L j)) ∧
      ∀ x, ∀ p ∈ G.paramSet, ∀ q ∈ G.paramSet, ∀ j,
        |G.ineqConstr x p j - G.ineqConstr x q j| ≤ L j x * ‖p - q‖)
    (hSlater : ∀ p ∈ G.paramSet, ∃ xBar : JointSpace n, ∀ j : Fin nG, G.ineqConstr xBar p j < 0) :
    G.IsLocallyLipschitzFeasibleProj xStar :=
  G.isLocallyLipschitzFeasibleProj_of_slater hSVS
    (G.exists_bounded_feasible_of_slater_lipschitz hLip hSlater) hConvG hLip hSlater

end ParametricGNEP
end SlaterAndProjectionLipschitz

/-! ### Parametric Projection Continuity and Continuity of Parametric v-GNE Solutions -/

section ParametricContinuity

private theorem le_div_add_sqrt_of_quad_le {ν d a b : ℝ} (hν : 0 < ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquad : ν * d ^ 2 ≤ a * d + b) : d ≤ a / ν + Real.sqrt (b / ν) := by
  let u : ℝ := a / (2 * ν); let v : ℝ := Real.sqrt (b / ν)
  have hu_nonneg : 0 ≤ u := div_nonneg ha (by positivity)
  have hv_nonneg : 0 ≤ v := Real.sqrt_nonneg _
  have hv_sq : v ^ 2 = b / ν := Real.sq_sqrt (div_nonneg hb hν.le)
  have hd_div : d ^ 2 ≤ (a / ν) * d + b / ν := by
    have h1 := (le_div_iff₀ hν).mpr (show d ^ 2 * ν ≤ a * d + b by linarith)
    rwa [add_div, mul_div_right_comm] at h1
  have h2u : 2 * u = a / ν := by dsimp only [u]; field_simp [hν.ne']
  have hsq_le : (d - u) ^ 2 ≤ (v + u) ^ 2 := by
    calc (d - u) ^ 2 = d ^ 2 - (a / ν) * d + u ^ 2 := by rw [← h2u]; ring
      _ ≤ v ^ 2 + u ^ 2 := by rw [hv_sq]; linarith
      _ ≤ (v + u) ^ 2 := by nlinarith
  have hdu_le : d - u ≤ v + u := by
    by_contra hlt; push Not at hlt; nlinarith [add_nonneg hv_nonneg hu_nonneg]
  linarith

namespace ParametricGNEP

variable {N : ℕ} {n : Fin N → ℕ} {nP nG nH : ℕ}

/-- Parametric projection continuity across $\mathcal{P}$: every $X(p)$ ($p \in \mathcal{P}$) is
nonempty, closed, and convex, and for every fixed $y \in \mathbb{R}^{n_x}$ the mapping
$p \mapsto \Pi_{X(p)}(y)$ is continuous on $\mathcal{P}$. -/
def IsContinuousParametricProj (G : ParametricGNEP N n nP nG nH) : Prop :=
  (∀ p ∈ G.paramSet, (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧
      Convex ℝ (G.feasibleSet p)) ∧
    ∀ y : JointSpace n, ContinuousOn (fun p ↦ G.feasibleProj p y) G.paramSet

/-- Definitional unfolding of `IsContinuousParametricProj`. -/
theorem isContinuousParametricProj_def (G : ParametricGNEP N n nP nG nH) :
    G.IsContinuousParametricProj =
      ((∀ p ∈ G.paramSet, (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧
          Convex ℝ (G.feasibleSet p)) ∧
        ∀ y : JointSpace n, ContinuousOn (fun p ↦ G.feasibleProj p y) G.paramSet) := rfl

/-- Logical characterization of `IsContinuousParametricProj`. -/
@[simp, grind =]
theorem isContinuousParametricProj_iff (G : ParametricGNEP N n nP nG nH) :
    G.IsContinuousParametricProj ↔
      (∀ p ∈ G.paramSet, (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧
          Convex ℝ (G.feasibleSet p)) ∧
        ∀ y : JointSpace n, ContinuousOn (fun p ↦ G.feasibleProj p y) G.paramSet := Iff.rfl

/-- Under convex inequality constraints (`nH = 0`) that are Lipschitz in $p$ with continuous
state-dependent moduli $L_j(x)$ and satisfy Slater's strict feasibility condition on $\mathcal{P}$,
$p \mapsto \Pi_{X(p)}(y)$ is continuous on $\mathcal{P}$ for every $y \in \mathbb{R}^{n_x}$. -/
theorem isContinuousParametricProj_of_slater (G : ParametricGNEP N n nP nG 0)
    (hConvG : ∀ p ∈ G.paramSet, ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ G.ineqConstr x p j))
    (hLip : ∃ L : Fin nG → JointSpace n → ℝ, (∀ j, Continuous (L j)) ∧
      ∀ x, ∀ p ∈ G.paramSet, ∀ q ∈ G.paramSet, ∀ j,
        |G.ineqConstr x p j - G.ineqConstr x q j| ≤ L j x * ‖p - q‖)
    (hSlater : ∀ p ∈ G.paramSet, ∃ xBar : JointSpace n, ∀ j : Fin nG, G.ineqConstr xBar p j < 0) :
    G.IsContinuousParametricProj := by
  have hWP : ∀ p ∈ G.paramSet,
      (G.feasibleSet p).Nonempty ∧ IsClosed (G.feasibleSet p) ∧ Convex ℝ (G.feasibleSet p) := by
    intro p hp
    obtain ⟨xBar, hxBar⟩ := hSlater p hp
    have hcc := G.isClosed_and_convex_feasibleSet_of_convex_affine (hConvG p hp)
      (fun t ↦ Fin.elim0 t)
    exact ⟨⟨xBar, (G.mem_feasibleSet_iff).mpr ⟨fun j ↦ (hxBar j).le, fun t ↦ Fin.elim0 t⟩⟩,
      hcc.1, hcc.2⟩
  refine ⟨hWP, fun y p hp ↦ ?_⟩
  rcases Nat.eq_zero_or_pos nG with rfl | hnG
  · have hEqConst : Set.EqOn (fun _ ↦ y) (fun q ↦ G.feasibleProj q y) G.paramSet := fun q hq ↦
      (G.feasibleProj_eq_self (hWP q hq).2.1 (hWP q hq).2.2
        ((G.mem_feasibleSet_iff).mpr ⟨fun j ↦ Fin.elim0 j, fun t ↦ Fin.elim0 t⟩)).symm
    exact (continuousWithinAt_const : ContinuousWithinAt (fun _ ↦ y) G.paramSet p).congr
      (fun q hq ↦ (hEqConst hq).symm) (hEqConst hp).symm
  · have hFinNe : (Finset.univ : Finset (Fin nG)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hnG⟩⟩
    obtain ⟨xBar, hxBar⟩ := hSlater p hp
    obtain ⟨r₁, hr₁_pos, σ, hσ_pos, hxBar_strict⟩ :=
      G.exists_slater_ball_of_lipschitz hp hLip hxBar hnG
    let zp : JointSpace n := G.feasibleProj p y
    let R : ℝ := max ‖zp‖ (‖y‖ + ‖y - xBar‖) + 1
    have hR_pos : 0 < R := by linarith [norm_nonneg zp, le_max_left ‖zp‖ (‖y‖ + ‖y - xBar‖)]
    obtain ⟨C₁, _, hDistP⟩ :=
      G.dist_feasibleProj_le_of_slater_lipschitz hp (hConvG p hp) hLip (hSlater p hp) hR_pos
    obtain ⟨L, _, hL_lip⟩ := hLip
    let ML_zp : ℝ := Finset.univ.sup' hFinNe (fun j ↦ max (L j zp) 0)
    have hML_zp_nonneg : 0 ≤ ML_zp :=
      le_trans (le_max_right _ _)
        (Finset.le_sup' (fun j : Fin nG ↦ max (L j zp) 0) (Finset.mem_univ ⟨0, hnG⟩))
    let C₂ : ℝ := (‖zp - xBar‖ / σ) * ML_zp
    let C_tot : ℝ := ‖y - zp‖ * C₁ + ‖y - xBar‖ * C₂
    have hQuadBound : ∀ q ∈ G.paramSet ∩ Metric.ball p r₁,
        ‖G.feasibleProj q y - zp‖ ^ 2 ≤ C_tot * ‖p - q‖ := by
      intro q hq
      have hqP : q ∈ G.paramSet := hq.1
      let zq : JointSpace n := G.feasibleProj q y
      have hxBar_q : xBar ∈ G.feasibleSet q :=
        (G.mem_feasibleSet_iff).mpr
          ⟨fun j ↦ le_trans (hxBar_strict q hq j) (by linarith), fun t ↦ Fin.elim0 t⟩
      have hyzq_le : ‖y - zq‖ ≤ ‖y - xBar‖ :=
        G.norm_sub_feasibleProj_le_of_mem (hWP q hqP).2.1 (hWP q hqP).2.2 y hxBar_q
      have hzq_X : zq ∈ Metric.closedBall (0 : JointSpace n) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖zq‖ ≤ ‖y‖ + ‖y - zq‖ := by
          calc ‖zq‖ = ‖y - (y - zq)‖ := by congr 1; abel
            _ ≤ ‖y‖ + ‖y - zq‖ := norm_sub_le _ _
        dsimp only [R]; linarith [le_max_right ‖zp‖ (‖y‖ + ‖y - xBar‖)]
      have hTerm1 : ‖zq - G.feasibleProj p zq‖ ≤ C₁ * ‖p - q‖ :=
        hDistP q hqP zq hzq_X (G.feasibleProj_mem (hWP q hqP).1 (hWP q hqP).2.1 (hWP q hqP).2.2 y)
      have hTerm2 : ‖zp - G.feasibleProj q zp‖ ≤ C₂ * ‖p - q‖ := by
        have hzp_feas : ∀ j : Fin nG, G.ineqConstr zp p j ≤ 0 :=
          ((G.mem_feasibleSet_iff).mp
            (G.feasibleProj_mem (hWP p hp).1 (hWP p hp).2.1 (hWP p hp).2.2 y)).1
        obtain ⟨w, hw_ineq, hzpw⟩ := exists_feasible_combo_of_slater hnG (hConvG q hqP) hσ_pos
          (hxBar_strict q hq) zp
        have hw_feas : w ∈ G.feasibleSet q :=
          (G.mem_feasibleSet_iff).mpr ⟨hw_ineq, fun t ↦ Fin.elim0 t⟩
        have hv_le : Finset.univ.sup' hFinNe (fun j ↦ max (G.ineqConstr zp q j) 0) ≤
            ML_zp * ‖p - q‖ := by
          rw [Finset.sup'_le_iff]
          intro j _
          refine max_le ?_ (mul_nonneg hML_zp_nonneg (norm_nonneg _))
          have habs : G.ineqConstr zp q j - G.ineqConstr zp p j ≤
              |G.ineqConstr zp p j - G.ineqConstr zp q j| := by
            rw [abs_sub_comm]; exact le_abs_self _
          have hL_le : L j zp ≤ ML_zp :=
            le_trans (le_max_left _ _)
              (Finset.le_sup' (fun k : Fin nG ↦ max (L k zp) 0) (Finset.mem_univ j))
          have hm := mul_le_mul_of_nonneg_right hL_le (norm_nonneg (p - q))
          linarith [hzp_feas j, hL_lip zp p hp q hqP j]
        calc ‖zp - G.feasibleProj q zp‖
            ≤ ‖zp - w‖ :=
              G.norm_sub_feasibleProj_le_of_mem (hWP q hqP).2.1 (hWP q hqP).2.2 zp hw_feas
          _ ≤ (‖zp - xBar‖ / σ) *
              Finset.univ.sup' hFinNe (fun j ↦ max (G.ineqConstr zp q j) 0) := hzpw
          _ ≤ (‖zp - xBar‖ / σ) * (ML_zp * ‖p - q‖) :=
              mul_le_mul_of_nonneg_left hv_le (div_nonneg (norm_nonneg _) hσ_pos.le)
          _ = C₂ * ‖p - q‖ := by ring
      have hObtuseP := G.inner_feasibleProj_le_zero (hWP p hp).1 (hWP p hp).2.1 (hWP p hp).2.2 y
        (G.feasibleProj_mem (hWP p hp).1 (hWP p hp).2.1 (hWP p hp).2.2 zq)
      have hObtuseQ := G.inner_feasibleProj_le_zero (hWP q hqP).1 (hWP q hqP).2.1 (hWP q hqP).2.2 y
        (G.feasibleProj_mem (hWP q hqP).1 (hWP q hqP).2.1 (hWP q hqP).2.2 zp)
      have hSplitP : G.feasibleProj p zq - zp = (zq - zp) - (zq - G.feasibleProj p zq) := by abel
      have hSplitQ : G.feasibleProj q zp - zq = (zp - zq) - (zp - G.feasibleProj q zp) := by abel
      change inner ℝ (y - zp) (G.feasibleProj p zq - zp) ≤ 0 at hObtuseP
      change inner ℝ (y - zq) (G.feasibleProj q zp - zq) ≤ 0 at hObtuseQ
      rw [hSplitP, inner_sub_right] at hObtuseP
      rw [hSplitQ, inner_sub_right] at hObtuseQ
      have hCS_P : inner ℝ (y - zp) (zq - G.feasibleProj p zq) ≤
          ‖y - zp‖ * ‖zq - G.feasibleProj p zq‖ := real_inner_le_norm _ _
      have hCS_Q : inner ℝ (y - zq) (zp - G.feasibleProj q zp) ≤
          ‖y - xBar‖ * ‖zp - G.feasibleProj q zp‖ :=
        le_trans (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right hyzq_le (norm_nonneg _))
      have hId : inner ℝ (y - zp) (zq - zp) + inner ℝ (y - zq) (zp - zq) = ‖zq - zp‖ ^ 2 := by
        have hneg : zp - zq = -(zq - zp) := by abel
        rw [hneg, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
        have hsub : (y - zp) - (y - zq) = zq - zp := by abel
        rw [hsub, real_inner_self_eq_norm_sq]
      have hProd1 := mul_le_mul_of_nonneg_left hTerm1 (norm_nonneg (y - zp))
      have hProd2 := mul_le_mul_of_nonneg_left hTerm2 (norm_nonneg (y - xBar))
      dsimp only [C_tot]; linarith
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hNhds : G.paramSet ∩ Metric.ball p r₁ ∈ nhdsWithin p G.paramSet :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hr₁_pos))
    have hUpper : ∀ᶠ q in nhdsWithin p G.paramSet,
        ‖G.feasibleProj q y - zp‖ ≤ Real.sqrt (max C_tot 0 * ‖p - q‖) := by
      filter_upwards [hNhds] with q hq
      rw [← Real.sqrt_sq (norm_nonneg (G.feasibleProj q y - zp))]
      exact Real.sqrt_le_sqrt (le_trans (hQuadBound q hq)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    have hLimUpper : Filter.Tendsto (fun q ↦ Real.sqrt (max C_tot 0 * ‖p - q‖))
        (nhdsWithin p G.paramSet) (nhds 0) := by
      have hpq : Filter.Tendsto (fun q ↦ ‖p - q‖) (nhdsWithin p G.paramSet) (nhds 0) := by
        have hc : Continuous (fun q ↦ ‖p - q‖) := (continuous_const.sub continuous_id).norm
        simpa [sub_self, norm_zero] using (hc.continuousWithinAt (s := G.paramSet) (x := p)).tendsto
      have hmul := hpq.const_mul (max C_tot 0); rw [mul_zero] at hmul
      have h0 := (Real.continuous_sqrt.tendsto 0).comp hmul; rwa [Real.sqrt_zero] at h0
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hUpper hLimUpper

/-- Continuity of the unique parametric v-GNE solution mapping: if `G` satisfies uniform strong
variational stability (`h1`), local Lipschitz projection residuals (`h2`), and parametric
projection continuity (`h3`), then `xStar` is continuous across `G.paramSet`. -/
theorem continuousOn_vGNE_of_assumptions (G : ParametricGNEP N n nP nG nH) {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (h1 : G.IsUniformlySVSGNEP ν xStar)
    (h2 : G.IsLocallyLipschitzFeasibleProj xStar) (h3 : G.IsContinuousParametricProj) :
    ContinuousOn xStar G.paramSet := by
  intro p hp
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hν : 0 < ν := h1.2.1
  let w : ParamSpace nP → JointSpace n := fun q ↦ G.feasibleProj q (xStar p)
  let d : ParamSpace nP → ℝ := fun q ↦ ‖w q - xStar q‖
  let a : ParamSpace nP → ℝ := fun q ↦
    ‖G.pseudoGradient (xStar p) q - G.pseudoGradient (xStar p) p‖ +
      ‖G.pseudoGradient (w q) q - G.pseudoGradient (xStar p) q‖
  let b : ParamSpace nP → ℝ := fun q ↦
    ‖G.pseudoGradient (xStar p) p‖ * (‖G.feasibleProj p (xStar q) - xStar q‖ + ‖w q - xStar p‖)
  have hQuad : ∀ q ∈ G.paramSet, d q ≤ a q / ν + Real.sqrt (b q / ν) := by
    intro q hq
    have hwq_mem := G.feasibleProj_mem ⟨xStar q, h1.mem_feasibleSet hq⟩ (h1.1.1 q hq).1
      (h1.1.1 q hq).2 (xStar p)
    have hwp_mem := G.feasibleProj_mem ⟨xStar p, h1.mem_feasibleSet hp⟩ (h1.1.1 p hp).1
      (h1.1.1 p hp).2 (xStar q)
    have hVst1 := (h1.2.2.2.2 q hq).2 (w q) hwq_mem
    have hvGNE1 := (G.isVGNE_iff.mp (h1.2.2.1 p hp)).2 _ hwp_mem
    have hVecDecomp : G.feasibleProj p (xStar q) - xStar p =
        -(w q - xStar q) + (G.feasibleProj p (xStar q) - xStar q) + (w q - xStar p) := by abel
    rw [hVecDecomp, inner_add_right, inner_add_right, inner_neg_right] at hvGNE1
    have hSum : ν * d q ^ 2 ≤
        inner ℝ (G.pseudoGradient (w q) q - G.pseudoGradient (xStar p) p) (w q - xStar q) +
          inner ℝ (G.pseudoGradient (xStar p) p) (G.feasibleProj p (xStar q) - xStar q) +
          inner ℝ (G.pseudoGradient (xStar p) p) (w q - xStar p) := by
      rw [inner_sub_left]; linarith
    have hF_split : G.pseudoGradient (w q) q - G.pseudoGradient (xStar p) p =
        (G.pseudoGradient (xStar p) q - G.pseudoGradient (xStar p) p) +
          (G.pseudoGradient (w q) q - G.pseudoGradient (xStar p) q) := by abel
    have hCS1 : inner ℝ (G.pseudoGradient (w q) q - G.pseudoGradient (xStar p) p) (w q - xStar q) ≤
        a q * d q := le_trans (real_inner_le_norm _ _)
      (by rw [hF_split]; exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
    have hCS2 : inner ℝ (G.pseudoGradient (xStar p) p) (G.feasibleProj p (xStar q) - xStar q) +
          inner ℝ (G.pseudoGradient (xStar p) p) (w q - xStar p) ≤ b q := by
      dsimp only [b]; linarith [real_inner_le_norm (G.pseudoGradient (xStar p) p)
        (G.feasibleProj p (xStar q) - xStar q),
        real_inner_le_norm (G.pseudoGradient (xStar p) p) (w q - xStar p)]
    exact le_div_add_sqrt_of_quad_le hν (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))) (by linarith)
  have hwp_eq : w p = xStar p :=
    G.feasibleProj_eq_self (h1.1.1 p hp).1 (h1.1.1 p hp).2 (h1.mem_feasibleSet hp)
  have hw_tendsto : Filter.Tendsto w (nhdsWithin p G.paramSet) (nhds (xStar p)) := by
    have hc : Filter.Tendsto w (nhdsWithin p G.paramSet) (nhds (w p)) := h3.2 (xStar p) p hp
    rwa [hwp_eq] at hc
  have hw_sub_zero := tendsto_iff_norm_sub_tendsto_zero.mp hw_tendsto
  have hcwF := (h1.2.2.2.1 (xStar p, p) ⟨Set.mem_univ _, hp⟩).tendsto
  have hF_const_tendsto : Filter.Tendsto (fun q ↦ G.pseudoGradient (xStar p) q)
      (nhdsWithin p G.paramSet) (nhds (G.pseudoGradient (xStar p) p)) :=
    hcwF.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.prodMk_nhds continuousWithinAt_id.tendsto,
        Filter.eventually_of_mem self_mem_nhdsWithin fun _ hq ↦ ⟨Set.mem_univ _, hq⟩⟩
  have hF_w_tendsto : Filter.Tendsto (fun q ↦ G.pseudoGradient (w q) q)
      (nhdsWithin p G.paramSet) (nhds (G.pseudoGradient (xStar p) p)) :=
    hcwF.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨hw_tendsto.prodMk_nhds continuousWithinAt_id.tendsto,
        Filter.eventually_of_mem self_mem_nhdsWithin fun _ hq ↦ ⟨Set.mem_univ _, hq⟩⟩
  have ha_tendsto : Filter.Tendsto a (nhdsWithin p G.paramSet) (nhds 0) := by
    have ht1 := tendsto_iff_norm_sub_tendsto_zero.mp hF_const_tendsto
    have ht2 : Filter.Tendsto (fun q ↦ ‖G.pseudoGradient (w q) q - G.pseudoGradient (xStar p) q‖)
        (nhdsWithin p G.paramSet) (nhds 0) := by
      have hs := (hF_w_tendsto.sub hF_const_tendsto).norm; rwa [sub_self, norm_zero] at hs
    have hsum := ht1.add ht2; rwa [add_zero] at hsum
  have hProj_q_zero : Filter.Tendsto (fun q ↦ ‖G.feasibleProj p (xStar q) - xStar q‖)
      (nhdsWithin p G.paramSet) (nhds 0) := by
    obtain ⟨δ, hδ_pos, cp, _, hLipProj⟩ := h2.2 p hp
    have hUpper : ∀ᶠ q in nhdsWithin p G.paramSet,
        ‖G.feasibleProj p (xStar q) - xStar q‖ ≤ cp * ‖p - q‖ := by
      filter_upwards [Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ_pos))] with q hq
      rw [norm_sub_rev]; exact hLipProj q hq
    have hc : Continuous (fun q ↦ cp * ‖p - q‖) :=
      continuous_const.mul (continuous_const.sub continuous_id).norm
    have hpq : Filter.Tendsto (fun q ↦ cp * ‖p - q‖) (nhdsWithin p G.paramSet) (nhds 0) := by
      simpa [sub_self, norm_zero, mul_zero] using
        (hc.continuousWithinAt (s := G.paramSet) (x := p)).tendsto
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hUpper hpq
  have hb_tendsto : Filter.Tendsto b (nhdsWithin p G.paramSet) (nhds 0) := by
    have hsum := (hProj_q_zero.add hw_sub_zero).const_mul ‖G.pseudoGradient (xStar p) p‖
    rwa [add_zero, mul_zero] at hsum
  have hd_tendsto : Filter.Tendsto d (nhdsWithin p G.paramSet) (nhds 0) := by
    have had := ha_tendsto.div_const ν; rw [zero_div] at had
    have hbd := hb_tendsto.div_const ν; rw [zero_div] at hbd
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hbd; rw [Real.sqrt_zero] at hsq
    have htot := had.add hsq; rw [add_zero] at htot
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem self_mem_nhdsWithin hQuad) htot
  have hTri : ∀ q, ‖xStar q - xStar p‖ ≤ d q + ‖w q - xStar p‖ := fun q ↦ by
    calc ‖xStar q - xStar p‖ = ‖(xStar q - w q) + (w q - xStar p)‖ := by congr 1; abel
      _ ≤ ‖xStar q - w q‖ + ‖w q - xStar p‖ := norm_add_le _ _
      _ = d q + ‖w q - xStar p‖ := by rw [norm_sub_rev (xStar q) (w q)]
  have hSumZero := hd_tendsto.add hw_sub_zero; rw [add_zero] at hSumZero
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall hTri) hSumZero

/-- Existence of a continuous parametric v-GNE (and hence continuous parametric GNE) solution map
under uniform strong variational stability, local Lipschitz projection residuals, and parametric
projection continuity. -/
theorem exists_continuousOn_vGNE_of_assumptions (G : ParametricGNEP N n nP nG nH) {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (h1 : G.IsUniformlySVSGNEP ν xStar)
    (h2 : G.IsLocallyLipschitzFeasibleProj xStar) (h3 : G.IsContinuousParametricProj) :
    ∃ xSol : ParamSpace nP → JointSpace n,
      ContinuousOn xSol G.paramSet ∧ G.IsParametricVGNE xSol ∧ G.IsParametricGNE xSol :=
  ⟨xStar, G.continuousOn_vGNE_of_assumptions h1 h2 h3, h1.2.2.1, h1.isParametricGNE⟩

/-- End-to-end continuity of the parametric v-GNE and GNE selection for inequality-constrained
uniformly SVS games (`nH = 0`) satisfying convex Slater's condition and parametric Lipschitz
inequality constraints. -/
theorem continuousOn_vGNE_of_svs_slater (G : ParametricGNEP N n nP nG 0) {ν : ℝ}
    {xStar : ParamSpace nP → JointSpace n} (hSVS : G.IsUniformlySVSGNEP ν xStar)
    (hConvG : ∀ p ∈ G.paramSet, ∀ j : Fin nG, ConvexOn ℝ Set.univ (fun x ↦ G.ineqConstr x p j))
    (hLip : ∃ L : Fin nG → JointSpace n → ℝ, (∀ j, Continuous (L j)) ∧
      ∀ x, ∀ p ∈ G.paramSet, ∀ q ∈ G.paramSet, ∀ j,
        |G.ineqConstr x p j - G.ineqConstr x q j| ≤ L j x * ‖p - q‖)
    (hSlater : ∀ p ∈ G.paramSet, ∃ xBar : JointSpace n, ∀ j : Fin nG, G.ineqConstr xBar p j < 0) :
    ContinuousOn xStar G.paramSet ∧ G.IsParametricGNE xStar :=
  ⟨G.continuousOn_vGNE_of_assumptions hSVS
      (G.isLocallyLipschitzFeasibleProj_of_slater_auto hSVS hConvG hLip hSlater)
      (G.isContinuousParametricProj_of_slater hConvG hLip hSlater),
    hSVS.isParametricGNE⟩

end ParametricGNEP
end ParametricContinuity

/-! ### Non-Monotone Coupled SVS Parametric GNEP Benchmark -/

section NonMonotoneSVSBenchmark

private theorem convexOn_quad_linear_1d (a b : ℝ) :
    ConvexOn ℝ Set.univ
      (fun xi : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (xi 0 - a) ^ 2 + b * (xi 0 - a)) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  dsimp only [smul_eq_mul]; have hv_eq : v = 1 - u := by linarith
  have hdiff : u * ((1 / 2 : ℝ) * (x 0 - a) ^ 2 + b * (x 0 - a)) +
        v * ((1 / 2 : ℝ) * (y 0 - a) ^ 2 + b * (y 0 - a)) -
      ((1 / 2 : ℝ) * ((u • x + v • y) 0 - a) ^ 2 + b * ((u • x + v • y) 0 - a)) =
      (1 / 2 : ℝ) * u * v * (x 0 - y 0) ^ 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hv_eq]; ring
  linarith [show 0 ≤ (1 / 2 : ℝ) * u * v * (x 0 - y 0) ^ 2 by positivity]

private theorem hasGradientAt_quad_linear_1d (a b : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt
      (fun xi : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (xi 0 - a) ^ 2 + b * (xi 0 - a))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (x 0 - a) + b)) x := by
  let proj₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t - a) ^ 2 + b * (t - a)
  have hφ₀ : HasDerivAt φ ((x 0 - a) + b) (x 0) := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).sub_const a
    convert ((hsub.pow 2).const_mul (1 / 2 : ℝ)).add (hsub.const_mul b) using 1; ring
  have hφ : HasDerivAt φ ((x 0 - a) + b) (proj₀ x) := hφ₀
  rw [hasGradientAt_iff_hasFDerivAt]
  have hDual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (x 0 - a) + b)) =
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((x 0 - a) + b)).comp proj₀ := by
    ext v; simp [proj₀, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hDual]; exact hφ.hasFDerivAt.comp x proj₀.hasFDerivAt

/-- Concrete two-player coupled parametric GNEP on $\mathbb{R}^1 \times \mathbb{R}^1$ with
$\mathcal{P} = [-1/2, 1/2]$, costs $J_0(x, p) = \frac{1}{2}(x_0 - p)^2 + (x_0 - p)(x_1 - p)^2$ and
$J_1(x, p) = \frac{1}{2}(x_1 - p)^2$, bound $x_0 - p \ge -3/4$, and shared coupling inequality
$(x_0 - p) + (x_1 - p) \le 1$. -/
noncomputable def nonMonotoneCoupledSVSGNEP : ParametricGNEP 2 (fun _ ↦ 1) 1 2 0 where
  cost i x p :=
    if i = 0 then (1 / 2 : ℝ) * (x 0 0 - p 0) ^ 2 + (x 0 0 - p 0) * (x 1 0 - p 0) ^ 2
    else (1 / 2 : ℝ) * (x 1 0 - p 0) ^ 2
  ineqConstr x p := WithLp.toLp 2 ![p 0 - x 0 0 - 3 / 4, (x 0 0 - p 0) + (x 1 0 - p 0) - 1]
  eqConstr _ _ := 0
  paramSet := {p | -1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2}

/-- Parametric equilibrium selection $x^\star(p) = (p, p)$ for `nonMonotoneCoupledSVSGNEP`. -/
def nonMonotoneCoupledSVSEq (p : ParamSpace 1) : JointSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ p 0))

private theorem nonMonotoneCoupled_convexOn_ineq (p : ParamSpace 1) (j : Fin 2) :
    ConvexOn ℝ Set.univ (fun x ↦ nonMonotoneCoupledSVSGNEP.ineqConstr x p j) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  fin_cases j <;> simp [nonMonotoneCoupledSVSGNEP, hb_eq] <;> linarith

private theorem nonMonotoneCoupled_slater (p : ParamSpace 1) :
    ∃ xBar : JointSpace (fun _ : Fin 2 ↦ 1),
      ∀ j : Fin 2, nonMonotoneCoupledSVSGNEP.ineqConstr xBar p j < 0 :=
  ⟨nonMonotoneCoupledSVSEq p, fun j ↦ by
    fin_cases j <;> norm_num [nonMonotoneCoupledSVSGNEP, nonMonotoneCoupledSVSEq]⟩

private theorem nonMonotoneCoupled_lip :
    ∃ L : Fin 2 → JointSpace (fun _ : Fin 2 ↦ 1) → ℝ, (∀ j, Continuous (L j)) ∧
      ∀ x, ∀ p ∈ nonMonotoneCoupledSVSGNEP.paramSet, ∀ q ∈ nonMonotoneCoupledSVSGNEP.paramSet,
        ∀ j, |nonMonotoneCoupledSVSGNEP.ineqConstr x p j -
          nonMonotoneCoupledSVSGNEP.ineqConstr x q j| ≤ L j x * ‖p - q‖ := by
  refine ⟨fun _ _ ↦ 2, fun _ ↦ continuous_const, fun x p _ q _ ↦ ?_⟩
  have hpq : |p 0 - q 0| ≤ ‖p - q‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hqp : |q 0 - p 0| ≤ ‖p - q‖ := by rwa [abs_sub_comm]
  rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · have hi : nonMonotoneCoupledSVSGNEP.ineqConstr x p 0 -
        nonMonotoneCoupledSVSGNEP.ineqConstr x q 0 = p 0 - q 0 := by
      simp only [nonMonotoneCoupledSVSGNEP, PiLp.toLp_apply, Fin.isValue, Matrix.cons_val_zero]
      ring
    rw [hi]; linarith [norm_nonneg (p - q)]
  · have hi : nonMonotoneCoupledSVSGNEP.ineqConstr x p 1 -
        nonMonotoneCoupledSVSGNEP.ineqConstr x q 1 = 2 * (q 0 - p 0) := by
      simp only [nonMonotoneCoupledSVSGNEP, PiLp.toLp_apply, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      ring
    rw [hi, abs_mul, abs_of_pos two_pos]; linarith

private theorem nonMonotoneCoupled_pseudoGradient_zero
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    nonMonotoneCoupledSVSGNEP.pseudoGradient x p 0 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (x 0 0 - p 0) + (x 1 0 - p 0) ^ 2) := by
  rw [ParametricGNEP.pseudoGradient_apply]
  have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 0 ↦
      nonMonotoneCoupledSVSGNEP.cost 0 (combineProfile xi (opponentProfile x 0)) p) =
      fun xi ↦ (1 / 2 : ℝ) * (xi 0 - p 0) ^ 2 + (x 1 0 - p 0) ^ 2 * (xi 0 - p 0) := by
    ext xi; have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [nonMonotoneCoupledSVSGNEP, ↓reduceIte, combineProfile_self,
      combineProfile_of_ne _ _ h10, opponentProfile_apply]; ring
  rw [hfn]; have hg := hasGradientAt_quad_linear_1d (p 0) ((x 1 0 - p 0) ^ 2) (x 0)
  exact hg.differentiableAt.hasGradientAt.unique hg

private theorem nonMonotoneCoupled_pseudoGradient_one
    (x : JointSpace (fun _ : Fin 2 ↦ 1)) (p : ParamSpace 1) :
    nonMonotoneCoupledSVSGNEP.pseudoGradient x p 1 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ x 1 0 - p 0) := by
  rw [ParametricGNEP.pseudoGradient_apply]
  have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 1 ↦
      nonMonotoneCoupledSVSGNEP.cost 1 (combineProfile xi (opponentProfile x 1)) p) =
      fun xi ↦ (1 / 2 : ℝ) * (xi 0 - p 0) ^ 2 + 0 * (xi 0 - p 0) := by
    ext xi; have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [nonMonotoneCoupledSVSGNEP, h10, ↓reduceIte, combineProfile_self, zero_mul, add_zero]
  rw [hfn]; have hg := hasGradientAt_quad_linear_1d (p 0) 0 (x 1)
  simpa using hg.differentiableAt.hasGradientAt.unique hg

private def nonMonotoneCoupledGradFormula
    (xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1) : JointSpace (fun _ : Fin 2 ↦ 1) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then WithLp.toLp 2 (fun _ : Fin 1 ↦ (xp.1 0 0 - xp.2 0) + (xp.1 1 0 - xp.2 0) ^ 2)
    else WithLp.toLp 2 (fun _ : Fin 1 ↦ xp.1 1 0 - xp.2 0)

private theorem nonMonotoneCoupled_pseudoGradient_eq :
    (fun xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1 ↦
      nonMonotoneCoupledSVSGNEP.pseudoGradient xp.1 xp.2) = nonMonotoneCoupledGradFormula := by
  ext xp i k; fin_cases i
  · change (nonMonotoneCoupledSVSGNEP.pseudoGradient xp.1 xp.2 0) k = _
    rw [nonMonotoneCoupled_pseudoGradient_zero]; rfl
  · change (nonMonotoneCoupledSVSGNEP.pseudoGradient xp.1 xp.2 1) k = _
    rw [nonMonotoneCoupled_pseudoGradient_one]; rfl

/-- `nonMonotoneCoupledSVSGNEP` is a jointly convex GNEP across $\mathcal{P}$. -/
theorem nonMonotoneCoupledSVSGNEP_isJointlyConvexGNEP :
    nonMonotoneCoupledSVSGNEP.IsJointlyConvexGNEP := by
  refine ⟨fun p _ ↦ nonMonotoneCoupledSVSGNEP.isClosed_and_convex_feasibleSet_of_convex_affine
    (nonMonotoneCoupled_convexOn_ineq p) (fun t ↦ Fin.elim0 t), fun p _ ↦ ?_⟩
  rw [Fin.forall_fin_two]; refine ⟨fun xOpp ↦ ?_, fun xOpp ↦ ?_⟩
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 0 ↦
        nonMonotoneCoupledSVSGNEP.cost 0 (combineProfile xi xOpp) p) =
        fun xi ↦ (1 / 2 : ℝ) * (xi 0 - p 0) ^ 2 +
          (xOpp ⟨1, h10⟩ 0 - p 0) ^ 2 * (xi 0 - p 0) := by
      ext xi; simp only [nonMonotoneCoupledSVSGNEP, ↓reduceIte, combineProfile_self,
        combineProfile_of_ne _ _ h10]; ring
    rw [hfn]; exact ⟨convexOn_quad_linear_1d (p 0) ((xOpp ⟨1, h10⟩ 0 - p 0) ^ 2),
      fun z ↦ (hasGradientAt_quad_linear_1d (p 0)
        ((xOpp ⟨1, h10⟩ 0 - p 0) ^ 2) z).differentiableAt⟩
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hfn : (fun xi : AgentSpace (fun _ : Fin 2 ↦ 1) 1 ↦
        nonMonotoneCoupledSVSGNEP.cost 1 (combineProfile xi xOpp) p) =
        fun xi ↦ (1 / 2 : ℝ) * (xi 0 - p 0) ^ 2 + 0 * (xi 0 - p 0) := by
      ext xi; simp only [nonMonotoneCoupledSVSGNEP, h10, ↓reduceIte, combineProfile_self,
        zero_mul, add_zero]
    rw [hfn]; exact ⟨convexOn_quad_linear_1d (p 0) 0,
      fun z ↦ (hasGradientAt_quad_linear_1d (p 0) 0 z).differentiableAt⟩

/-- `nonMonotoneCoupledSVSGNEP` is uniformly strongly variationally stable with modulus
$\nu = 1/4$ at $x^\star(p) = (p, p)$. -/
theorem nonMonotoneCoupledSVSGNEP_isUniformlySVS :
    nonMonotoneCoupledSVSGNEP.IsUniformlySVSGNEP (1 / 4) nonMonotoneCoupledSVSEq := by
  refine ⟨nonMonotoneCoupledSVSGNEP_isJointlyConvexGNEP, by norm_num, ?_, ?_, ?_⟩
  · intro p _; rw [ParametricGNEP.isVGNE_iff]
    refine ⟨(ParametricGNEP.mem_feasibleSet_iff _).mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num [nonMonotoneCoupledSVSGNEP, nonMonotoneCoupledSVSEq],
        fun t ↦ Fin.elim0 t⟩, fun y _ ↦ ?_⟩
    rw [inner_eq_sum, Fin.sum_univ_two, nonMonotoneCoupled_pseudoGradient_zero,
      nonMonotoneCoupled_pseudoGradient_one]
    simp [nonMonotoneCoupledSVSEq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  · rw [nonMonotoneCoupled_pseudoGradient_eq]
    refine ((PiLp.continuous_toLp 2 (fun i : Fin 2 ↦ AgentSpace (fun _ ↦ 1) i)).comp
      (continuous_pi ?_)).continuousOn
    rw [Fin.forall_fin_two]
    have cx0 : Continuous (fun xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1 ↦ xp.1 0 0) :=
      (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
    have cx1 : Continuous (fun xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1 ↦ xp.1 1 0) :=
      (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)
    have cp0 : Continuous (fun xp : JointSpace (fun _ : Fin 2 ↦ 1) × ParamSpace 1 ↦ xp.2 0) :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    exact ⟨(PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦ (cx0.sub cp0).add ((cx1.sub cp0).pow 2)),
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ cx1.sub cp0)⟩
  · intro p _; refine ⟨by norm_num, fun x hx ↦ ?_⟩
    have hg0 := ((ParametricGNEP.mem_feasibleSet_iff _).mp hx).1 0
    have hu0_lo : -3 / 4 ≤ x 0 0 - p 0 := by
      simp only [nonMonotoneCoupledSVSGNEP, PiLp.toLp_apply, Fin.isValue,
        Matrix.cons_val_zero] at hg0; linarith
    rw [norm_sq_eq_sum, inner_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      nonMonotoneCoupled_pseudoGradient_zero, nonMonotoneCoupled_pseudoGradient_one]
    simp only [PiLp.sub_apply, nonMonotoneCoupledSVSEq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, Fin.isValue, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    nlinarith [sq_nonneg (x 1 0 - p 0), sq_nonneg (x 0 0 - p 0)]

/-- Despite satisfying uniform strong variational stability, the pseudo-gradient of
`nonMonotoneCoupledSVSGNEP` at $p = 0$ is not monotone on `feasibleSet 0` (witnessed by the
feasible profiles $(-1/2, 3/2)$ and $(0, 1)$). -/
theorem nonMonotoneCoupledSVSGNEP_not_monotone :
    ¬ GameTheory.IsMonotoneOperatorOn (nonMonotoneCoupledSVSGNEP.feasibleSet 0)
        (fun x ↦ nonMonotoneCoupledSVSGNEP.pseudoGradient x 0) := by
  intro hMono
  let x : JointSpace (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![-1 / 2], WithLp.toLp 2 ![3 / 2]]
  let y : JointSpace (fun _ : Fin 2 ↦ 1) :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
  have hx : x ∈ nonMonotoneCoupledSVSGNEP.feasibleSet 0 :=
    (ParametricGNEP.mem_feasibleSet_iff _).mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num [x, nonMonotoneCoupledSVSGNEP], fun t ↦ Fin.elim0 t⟩
  have hy : y ∈ nonMonotoneCoupledSVSGNEP.feasibleSet 0 :=
    (ParametricGNEP.mem_feasibleSet_iff _).mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num [y, nonMonotoneCoupledSVSGNEP], fun t ↦ Fin.elim0 t⟩
  have hm := (GameTheory.isMonotoneOperatorOn_iff.mp hMono) x hx y hy
  rw [inner_eq_sum, Fin.sum_univ_two] at hm
  simp only [PiLp.sub_apply, nonMonotoneCoupled_pseudoGradient_zero,
    nonMonotoneCoupled_pseudoGradient_one, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_one, Fin.isValue] at hm
  simp only [x, y, PiLp.toLp_apply, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hm
  norm_num at hm

/-- `nonMonotoneCoupledSVSGNEP` satisfies all three structural sensitivity conditions and admits a
continuous parametric v-GNE and GNE selection across $\mathcal{P} = [-1/2, 1/2]$. -/
theorem nonMonotoneCoupledSVSGNEP_exists_continuousOn_vGNE :
    nonMonotoneCoupledSVSGNEP.IsLocallyLipschitzFeasibleProj nonMonotoneCoupledSVSEq ∧
      nonMonotoneCoupledSVSGNEP.IsContinuousParametricProj ∧
      ∃ xSol : ParamSpace 1 → JointSpace (fun _ : Fin 2 ↦ 1),
        ContinuousOn xSol nonMonotoneCoupledSVSGNEP.paramSet ∧
          nonMonotoneCoupledSVSGNEP.IsParametricVGNE xSol ∧
          nonMonotoneCoupledSVSGNEP.IsParametricGNE xSol := by
  have h1 := nonMonotoneCoupledSVSGNEP_isUniformlySVS
  have h2 := nonMonotoneCoupledSVSGNEP.isLocallyLipschitzFeasibleProj_of_slater_auto h1
    (fun p _ ↦ nonMonotoneCoupled_convexOn_ineq p) nonMonotoneCoupled_lip
    (fun p _ ↦ nonMonotoneCoupled_slater p)
  have h3 := nonMonotoneCoupledSVSGNEP.isContinuousParametricProj_of_slater
    (fun p _ ↦ nonMonotoneCoupled_convexOn_ineq p) nonMonotoneCoupled_lip
    (fun p _ ↦ nonMonotoneCoupled_slater p)
  exact ⟨h2, h3, nonMonotoneCoupledSVSGNEP.exists_continuousOn_vGNE_of_assumptions h1 h2 h3⟩

end NonMonotoneSVSBenchmark
end Papers.arxiv_2605_28757
