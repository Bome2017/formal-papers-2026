module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Cianchi, Reza Rahimi Baghbadorani,
   Anibal Sanjab, Sergio Grammatico, "Learning-Based Stackelberg Equilibrium Seeking with
   Application to Demand-Side Energy Management", arXiv:2605.00588,
   https://arxiv.org/abs/2605.00588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.Normed.Lp.Matrix
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hierarchical Tariff Design and Followers' Variational Generalized Nash Game

This module formalizes Section II of `arXiv:2605.00588` under standard Lean axioms:

1. **Euclidean carriers, isometric stacking, matrix action, and polyhedra**:
   `TariffSpace`, `onesVec`, `AgentSpace`, `JointIdx`, `ProfileSpace`, isometric equivalences
   `stackTimeSlots` and `stackAgents`, per-agent slicing and unilateral updates (`agentSlice`,
   `updateAgent`), continuous linear matrix operators (`eucLin`), finite-inequality polyhedra
   (`polyhedron`, `isConvexPolyhedron_polyhedron`), and Euclidean polyhedral projection
   (`projPolyhedron`) via `GameTheory.hilbertProjection`.
2. **Followers' coupled Nash game and variational equilibria**:
   quadratic-plus-tariff follower cost `followerObj` and gradient `followerGrad`, aggregative
   offtake matrix `stackedOfftakeMatrix`, shared-constraint feasible set `coupledFeasibleSet` and
   slices `followerSlice`, generalized Nash equilibria (`IsFollowerGNE`) bridged to
   `IsGenNashEquilibriumOn`, pseudogradient `followerPseudogradient`, and variational
   equilibria (`IsFollowerVGNE`, `vGNESet`) with strict unilateral optimality.
3. **Parametric follower response and singleton characterization**:
   sensitivity matrix `thetaAMatrix`, repaired shift `thetaBVec` alongside the literal unscaled
   shift `thetaBVecPaper`, affine-projected response `paramResponse`, block-polyhedral coupling
   (`combinedConstraintMatrix`, `combinedConstraintRHS`), singleton `vGNESet` characterization
   (`vGNESet_eq_singleton_projPolyhedron`, `existsUnique_isFollowerVGNE`), and an explicit
   counterexample (`erratum1_lemma1_thetaB_counterexample`) separating `thetaBVecPaper` from
   `vGNESet`.
4. **Stackelberg bilevel formulation, nonsmooth reduction, existence, and Clarke stationarity**:
   leader objective `leaderObj`, nonsmooth reduction `reducedLeaderObj`, equivalence of bilevel and
   reduced equilibria (`IsBilevelStackelbergEq`, `IsStackelbergEq`,
   `isBilevelStackelbergEq_iff_isStackelbergEq`), local Lipschitz continuity on closed balls
   (`lipschitzOnWith_reducedLeaderObj_closedBall`), coercivity and global existence on bounded
   polyhedra (`exists_isStackelbergEq`), and Clarke stationarity (`IsClarkeStationary`,
   `isClarkeStationary_of_isLocalMin_reducedLeaderObj`, `isClarkeStationary_of_isStackelbergEq`).

## Source correspondence

Anchored to `main.tex` (Section II, lines 138–193):
- Notation & Equations (1a)–(1b) (lines 138–152): `TariffSpace`, `onesVec`, `AgentSpace`,
  `ProfileSpace`, `stackTimeSlots`, `stackAgents`, `projPolyhedron`, `followerObj`,
  `stackedOfftakeMatrix`, `coupledFeasibleSet`.
- Definitions 1 & 2 (lines 154–169): `followerSlice`, `IsFollowerGNE`, `followerPseudogradient`,
  `IsFollowerVGNE`, `vGNESet`, `IsFollowerVGNE.isFollowerGNE`.
- Lemma 1 & Equation (2) (lines 170–176): `thetaAMatrix`, `thetaBVec`, `thetaBVecPaper`,
  `paramResponse`, `combinedConstraintMatrix`, `combinedConstraintRHS`,
  `vGNESet_eq_singleton_projPolyhedron`, `existsUnique_isFollowerVGNE`.
- Equations (3a)–(3b) & (4) (lines 177–193): `leaderObj`, `reducedLeaderObj`,
  `IsBilevelStackelbergEq`, `IsStackelbergEq`, `isBilevelStackelbergEq_iff_isStackelbergEq`,
  `IsClarkeStationary`, `exists_isStackelbergEq`, `isClarkeStationary_of_isStackelbergEq`.

## Formalization notes

- In Lemma 1 (`main.tex`, line 175), `Θ_{b_i} = A_i^⊤ Π_i^⊤ p - r_i` omits the factor `1 / 2` on
  `A_i^⊤ Π_i^⊤ p` relative to `∇_{x_i} J_i(x_i; y) = 2 (x_i - r_i) + A_i^⊤ Π_i^⊤ (p + y)`. Since
  `Θ_{A_i} = -(1/2) A_i^⊤ Π_i^⊤`, the identity `F(x; y) = 2 (x - (Θ_A y - Θ_b))` requires
  `Θ_{b_i} = (1/2) A_i^⊤ Π_i^⊤ p - r_i` (`thetaBVec`), as witnessed on a compact nonempty-interior
  Section II instance by `erratum1_lemma1_thetaB_counterexample`. -/

public section

open Filter Set Topology Matrix
open scoped NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2605_00588

/-! ### Part 1: Euclidean Carriers, Stacking, Matrix Action, and Polyhedra -/

/-- Network tariff space $\mathbb{R}^T$ over $T$ daily time slots with Euclidean $\ell^2$ norm. -/
@[nolint defsWithUnderscore] abbrev TariffSpace (T : ℕ) : Type := EuclideanSpace ℝ (Fin T)
/-- All-ones vector $\mathbf{1}_T \in \mathbb{R}^T$ in the Euclidean tariff space. -/
@[nolint defsWithUnderscore]
def onesVec (T : ℕ) : TariffSpace T := WithLp.toLp 2 (fun _ : Fin T ↦ (1 : ℝ))
/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (T : ℕ) : onesVec T = WithLp.toLp 2 (fun _ : Fin T ↦ (1 : ℝ)) := by rfl
/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =] theorem onesVec_apply (T : ℕ) (t : Fin T) : onesVec T t = 1 := by rfl
/-- Underlying function of `onesVec`. -/
@[simp] theorem ofLp_onesVec (T : ℕ) : (onesVec T).ofLp = fun _ : Fin T ↦ (1 : ℝ) := by rfl
/-- Inner product with `onesVec` on the left sums the coordinates of `y`. -/
@[simp] theorem inner_onesVec_left {T : ℕ} (y : TariffSpace T) :
    ⟪onesVec T, y⟫ = ∑ t : Fin T, y t := by simp [PiLp.inner_apply]
/-- Inner product with `onesVec` on the right sums the coordinates of `y`. -/
@[simp] theorem inner_onesVec_right {T : ℕ} (y : TariffSpace T) :
    ⟪y, onesVec T⟫ = ∑ t : Fin T, y t := by rw [real_inner_comm, inner_onesVec_left]
/-- Squared Euclidean norm of `onesVec T` equals `T`. -/
@[simp] theorem norm_onesVec_sq (T : ℕ) : ‖onesVec T‖ ^ 2 = (T : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_onesVec_left]; simp
/-- Euclidean norm of `onesVec T` equals $\sqrt{T}$. -/
theorem norm_onesVec (T : ℕ) : ‖onesVec T‖ = Real.sqrt T := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_onesVec_sq]

/-- Consumption decision space $\mathbb{R}^{m_i T}$ of an agent with $m_i$ assets over $T$ slots. -/
@[nolint defsWithUnderscore]
abbrev AgentSpace (mi T : ℕ) : Type := EuclideanSpace ℝ (Fin mi × Fin T)
/-- Joint index type $\bigsqcup_{i=1}^N (\{1,\dots,m_i\} \times \{1,\dots,T\})$ across agents. -/
@[nolint defsWithUnderscore]
abbrev JointIdx (N : ℕ) (m : Fin N → ℕ) (T : ℕ) : Type := Σ i : Fin N, Fin (m i) × Fin T
/-- Stacked community consumption profile space $\mathbb{R}^d$ with $d = \sum_{i=1}^N m_i T$. -/
@[nolint defsWithUnderscore]
abbrev ProfileSpace (N : ℕ) (m : Fin N → ℕ) (T : ℕ) : Type := EuclideanSpace ℝ (JointIdx N m T)

/-- Linear isometric column-stacking equivalence $\mathrm{col}((x_{i,t})_{t=1,\dots,T})$ identifying
a $T$-tuple of $m_i$-asset slot vectors with `AgentSpace mi T`. -/
@[nolint defsWithUnderscore] def stackTimeSlots (mi T : ℕ) :
    PiLp 2 (fun _ : Fin T ↦ EuclideanSpace ℝ (Fin mi)) ≃ₗᵢ[ℝ] AgentSpace mi T where
  toFun u := WithLp.toLp 2 (fun p : Fin mi × Fin T ↦ u p.2 p.1)
  invFun x := WithLp.toLp 2 (fun t : Fin T ↦ WithLp.toLp 2 (fun a : Fin mi ↦ x (a, t)))
  left_inv := by intro u; ext t a; rfl
  right_inv := by intro x; ext ⟨a, t⟩; rfl
  map_add' := by intro u v; ext ⟨a, t⟩; rfl
  map_smul' := by intro c u; ext ⟨a, t⟩; rfl
  norm_map' := by
    intro u; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [PiLp.norm_sq_eq_of_L2]
    change (∑ p : Fin mi × Fin T, ‖u p.2 p.1‖ ^ 2) = ∑ t : Fin T, ∑ a : Fin mi, ‖u t a‖ ^ 2
    rw [Fintype.sum_prod_type, Finset.sum_comm]
/-- Coordinate evaluation of `stackTimeSlots`. -/
@[simp, grind =] theorem stackTimeSlots_apply {mi T : ℕ}
    (u : PiLp 2 (fun _ : Fin T ↦ EuclideanSpace ℝ (Fin mi))) (p : Fin mi × Fin T) :
    stackTimeSlots mi T u p = u p.2 p.1 := by rfl
/-- Coordinate evaluation of `stackTimeSlots.symm`. -/
@[simp, grind =] theorem stackTimeSlots_symm_apply {mi T : ℕ}
    (x : AgentSpace mi T) (t : Fin T) (a : Fin mi) :
    (stackTimeSlots mi T).symm x t a = x (a, t) := by rfl

/-- Linear isometric column-stacking equivalence $\mathrm{col}((x_i)_{i=1,\dots,N})$ identifying
the $\ell^2$ product of agent spaces with `ProfileSpace N m T`. -/
@[nolint defsWithUnderscore] def stackAgents (N : ℕ) (m : Fin N → ℕ) (T : ℕ) :
    PiLp 2 (fun i : Fin N ↦ AgentSpace (m i) T) ≃ₗᵢ[ℝ] ProfileSpace N m T where
  toFun u := WithLp.toLp 2 (fun idx : JointIdx N m T ↦ u idx.1 idx.2)
  invFun x := WithLp.toLp 2 (fun i : Fin N ↦ WithLp.toLp 2 (fun p ↦ x ⟨i, p⟩))
  left_inv := by intro u; ext i p; rfl
  right_inv := by intro x; ext ⟨i, p⟩; rfl
  map_add' := by intro u v; ext ⟨i, p⟩; rfl
  map_smul' := by intro c u; ext ⟨i, p⟩; rfl
  norm_map' := by
    intro u; refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_sigma (f := fun idx : JointIdx N m T ↦ ‖u idx.1 idx.2‖ ^ 2)

section ProductGameHelpers
variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}
/-- Unilateral replacement of player `i`'s component in a `PiLp 2` product profile. -/
@[nolint defsWithUnderscore] def playerUpdate (u : PiLp 2 E) (i : ι) (vi : E i) : PiLp 2 E :=
  WithLp.toLp 2 (Function.update u.ofLp i vi)
/-- Profile of all players other than `i` in a `PiLp 2` product profile. -/
@[nolint defsWithUnderscore]
def playerExcept (u : PiLp 2 E) (i : ι) : ∀ j : {j : ι // j ≠ i}, E j.1 := fun j ↦ u j.1
@[simp] private lemma playerUpdate_self (u : PiLp 2 E) (i : ι) (vi : E i) :
    playerUpdate u i vi i = vi := by simp [playerUpdate]
@[simp] private lemma playerUpdate_of_ne (u : PiLp 2 E) {i j : ι} (h : j ≠ i) (vi : E i) :
    playerUpdate u i vi j = u j := by simp [playerUpdate, h]
@[simp] private lemma playerUpdate_eq_self (u : PiLp 2 E) (i : ι) :
    playerUpdate u i (u i) = u := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [h]
@[simp] private lemma playerUpdate_idem (u : PiLp 2 E) (i : ι) (vi vi' : E i) :
    playerUpdate (playerUpdate u i vi) i vi' = playerUpdate u i vi' := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [h]
omit [DecidableEq ι] in
@[simp] private lemma playerExcept_apply (u : PiLp 2 E) (i : ι) (j : {j : ι // j ≠ i}) :
    playerExcept u i j = u j.1 := by rfl
private lemma norm_playerUpdate_sub_self [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
    (u : PiLp 2 E) (i : ι) (vi : E i) : ‖playerUpdate u i vi - u‖ = ‖vi - u i‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi
private lemma inner_playerUpdate_sub_self [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (w u : PiLp 2 E) (i : ι) (vi : E i) :
    ⟪w, playerUpdate u i vi - u⟫ = ⟪w i, vi - u i⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- Generalized Nash equilibrium on a `PiLp 2` product space with rival-dependent constraint maps
`K` and player objectives `J`. -/
@[nolint defsWithUnderscore]
def IsGenNashEquilibriumOn (K : ∀ i : ι, (∀ j : {j : ι // j ≠ i}, E j.1) → Set (E i))
    (J : ι → PiLp 2 E → ℝ) (u : PiLp 2 E) : Prop :=
  (∀ i : ι, u i ∈ K i (playerExcept u i)) ∧
    ∀ i : ι, ∀ vi ∈ K i (playerExcept u i), J i u ≤ J i (playerUpdate u i vi)
private lemma isGenNashEquilibriumOn_iff
    {K : ∀ i : ι, (∀ j : {j : ι // j ≠ i}, E j.1) → Set (E i)}
    {J : ι → PiLp 2 E → ℝ} {u : PiLp 2 E} :
    IsGenNashEquilibriumOn K J u ↔ (∀ i : ι, u i ∈ K i (playerExcept u i)) ∧
      ∀ i : ι, ∀ vi ∈ K i (playerExcept u i), J i u ≤ J i (playerUpdate u i vi) := by rfl
end ProductGameHelpers

section ProfileOps
variable {N T : ℕ} {m : Fin N → ℕ}
/-- Coordinate evaluation of `stackAgents`. -/
@[simp, grind =] theorem stackAgents_apply (u : PiLp 2 (fun i : Fin N ↦ AgentSpace (m i) T))
    (idx : JointIdx N m T) : stackAgents N m T u idx = u idx.1 idx.2 := by rfl
/-- Extraction of agent $i$'s vector $x_i \in \mathbb{R}^{m_i T}$ from a joint profile $x$. -/
@[nolint defsWithUnderscore]
def agentSlice (x : ProfileSpace N m T) (i : Fin N) : AgentSpace (m i) T :=
  WithLp.toLp 2 (fun p : Fin (m i) × Fin T ↦ x ⟨i, p⟩)
/-- Definitional unfolding of `agentSlice`. -/
theorem agentSlice_def (x : ProfileSpace N m T) (i : Fin N) :
    agentSlice x i = WithLp.toLp 2 (fun p : Fin (m i) × Fin T ↦ x ⟨i, p⟩) := by rfl
/-- Coordinate evaluation of `agentSlice`. -/
@[simp, grind =] theorem agentSlice_apply (x : ProfileSpace N m T) (i : Fin N)
    (p : Fin (m i) × Fin T) : agentSlice x i p = x ⟨i, p⟩ := by rfl
/-- `stackAgents.symm` evaluates at agent `i` to `agentSlice x i`. -/
@[simp] theorem stackAgents_symm_apply (x : ProfileSpace N m T) (i : Fin N) :
    (stackAgents N m T).symm x i = agentSlice x i := by rfl
/-- Slicing a stacked profile recovers the $i$-th component vector. -/
@[simp] theorem agentSlice_stackAgents (u : PiLp 2 (fun i : Fin N ↦ AgentSpace (m i) T))
    (i : Fin N) : agentSlice (stackAgents N m T u) i = u i := by rfl
/-- Restacking the agent slices of a joint profile `x` recovers `x`. -/
@[simp] theorem stackAgents_agentSlice (x : ProfileSpace N m T) :
    stackAgents N m T (WithLp.toLp 2 (fun i ↦ agentSlice x i)) = x :=
  (stackAgents N m T).apply_symm_apply x
/-- Extensionality of joint profiles via their per-agent slices. -/
theorem ext_agentSlice {x z : ProfileSpace N m T} (h : ∀ i : Fin N, agentSlice x i = agentSlice z i)
    : x = z := by ext ⟨i, p⟩; exact congrFun (congrArg WithLp.ofLp (h i)) p
@[simp] theorem agentSlice_zero (i : Fin N) : agentSlice (0 : ProfileSpace N m T) i = 0 := by rfl
@[simp] theorem agentSlice_add (x z : ProfileSpace N m T) (i : Fin N) :
    agentSlice (x + z) i = agentSlice x i + agentSlice z i := by rfl
@[simp] theorem agentSlice_sub (x z : ProfileSpace N m T) (i : Fin N) :
    agentSlice (x - z) i = agentSlice x i - agentSlice z i := by rfl
@[simp] theorem agentSlice_neg (x : ProfileSpace N m T) (i : Fin N) :
    agentSlice (-x) i = -agentSlice x i := by rfl
@[simp] theorem agentSlice_smul (c : ℝ) (x : ProfileSpace N m T) (i : Fin N) :
    agentSlice (c • x) i = c • agentSlice x i := by rfl
/-- Squared Euclidean norm decomposition $\|x\|^2 = \sum_{i=1}^N \|x_i\|^2$ over agent slices. -/
theorem norm_profileSpace_sq (x : ProfileSpace N m T) :
    ‖x‖ ^ 2 = ∑ i : Fin N, ‖agentSlice x i‖ ^ 2 := by
  rw [← (stackAgents N m T).symm.norm_map x, PiLp.norm_sq_eq_of_L2]; rfl
/-- Inner product decomposition $\langle x, z \rangle = \sum_{i=1}^N \langle x_i, z_i \rangle$. -/
theorem inner_profileSpace (x z : ProfileSpace N m T) :
    ⟪x, z⟫ = ∑ i : Fin N, ⟪agentSlice x i, agentSlice z i⟫ := by
  rw [← (stackAgents N m T).symm.inner_map_map x z, PiLp.inner_apply]; rfl
/-- Unilateral replacement $(x_i', x_{-i}) \in \mathbb{R}^d$ updating agent $i$'s slice by `xi`. -/
@[nolint defsWithUnderscore]
noncomputable def updateAgent (x : ProfileSpace N m T) (i : Fin N) (xi : AgentSpace (m i) T) :
    ProfileSpace N m T :=
  stackAgents N m T (playerUpdate ((stackAgents N m T).symm x) i xi)
/-- Definitional unfolding of `updateAgent` via `stackAgents` and `playerUpdate`. -/
theorem updateAgent_def (x : ProfileSpace N m T) (i : Fin N) (xi : AgentSpace (m i) T) :
    updateAgent x i xi =
      stackAgents N m T (playerUpdate ((stackAgents N m T).symm x) i xi) := by rfl
/-- Applying `stackAgents.symm` to `updateAgent` yields `playerUpdate`. -/
@[simp] theorem stackAgents_symm_updateAgent (x : ProfileSpace N m T) (i : Fin N)
    (xi : AgentSpace (m i) T) : (stackAgents N m T).symm (updateAgent x i xi) =
      playerUpdate ((stackAgents N m T).symm x) i xi :=
  (stackAgents N m T).symm_apply_apply _
/-- Stacking a `playerUpdate` equals `updateAgent` on the stacked profile. -/
theorem stackAgents_playerUpdate (u : PiLp 2 (fun i : Fin N ↦ AgentSpace (m i) T)) (i : Fin N)
    (xi : AgentSpace (m i) T) : stackAgents N m T (playerUpdate u i xi) =
      updateAgent (stackAgents N m T u) i xi := by
  rw [updateAgent_def, LinearIsometryEquiv.symm_apply_apply]
/-- Slicing `updateAgent x i xi` at the updated agent `i` returns `xi`. -/
@[simp, grind =] theorem agentSlice_updateAgent_self (x : ProfileSpace N m T) (i : Fin N)
    (xi : AgentSpace (m i) T) : agentSlice (updateAgent x i xi) i = xi := by
  change (stackAgents N m T).symm (updateAgent x i xi) i = xi; simp
/-- Slicing `updateAgent x i xi` at any rival agent `j ≠ i` returns `agentSlice x j`. -/
@[simp, grind =] theorem agentSlice_updateAgent_of_ne (x : ProfileSpace N m T) {i j : Fin N}
    (h : j ≠ i) (xi : AgentSpace (m i) T) :
    agentSlice (updateAgent x i xi) j = agentSlice x j := by
  change (stackAgents N m T).symm (updateAgent x i xi) j = agentSlice x j; simp [h]
/-- Updating agent `i` with its current slice `agentSlice x i` leaves `x` unchanged. -/
@[simp, grind =] theorem updateAgent_eq_self (x : ProfileSpace N m T) (i : Fin N) :
    updateAgent x i (agentSlice x i) = x := by
  rw [updateAgent_def]
  change stackAgents N m T
    (playerUpdate ((stackAgents N m T).symm x) i ((stackAgents N m T).symm x i)) = x
  rw [playerUpdate_eq_self, LinearIsometryEquiv.apply_symm_apply]
/-- Consecutive updates at the same agent `i` overwrite the earlier strategy. -/
@[simp, grind =] theorem updateAgent_idem (x : ProfileSpace N m T) (i : Fin N)
    (xi xi' : AgentSpace (m i) T) : updateAgent (updateAgent x i xi) i xi' = updateAgent x i xi' :=
  by rw [updateAgent_def, stackAgents_symm_updateAgent, playerUpdate_idem, ← updateAgent_def]
/-- Norm of the unilateral deviation `updateAgent x i xi - x` equals `‖xi - agentSlice x i‖`. -/
@[simp] theorem norm_updateAgent_sub_self (x : ProfileSpace N m T) (i : Fin N)
    (xi : AgentSpace (m i) T) : ‖updateAgent x i xi - x‖ = ‖xi - agentSlice x i‖ := by
  rw [← (stackAgents N m T).symm.norm_map, map_sub, stackAgents_symm_updateAgent,
    norm_playerUpdate_sub_self, stackAgents_symm_apply]
/-- Inner product against `updateAgent x i xi - x` reduces to agent `i`'s slice inner product. -/
@[simp] theorem inner_updateAgent_sub_self (z x : ProfileSpace N m T) (i : Fin N)
    (xi : AgentSpace (m i) T) :
    ⟪z, updateAgent x i xi - x⟫ = ⟪agentSlice z i, xi - agentSlice x i⟫ := by
  rw [← (stackAgents N m T).symm.inner_map_map, map_sub, stackAgents_symm_updateAgent,
    inner_playerUpdate_sub_self, stackAgents_symm_apply, stackAgents_symm_apply]
end ProfileOps

/-- Dimension of the community profile space equals $d = \sum_{i=1}^N m_i T$. -/
theorem finrank_profileSpace (N : ℕ) (m : Fin N → ℕ) (T : ℕ) :
    Module.finrank ℝ (ProfileSpace N m T) = ∑ i : Fin N, m i * T := by
  rw [finrank_euclideanSpace, Fintype.card_sigma]; simp [Fintype.card_prod]

section MatrixAction
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq C]
/-- Continuous linear operator `EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ R` induced by a real
matrix `M : Matrix R C ℝ` via `Matrix.toEuclideanLin`. -/
@[nolint defsWithUnderscore]
noncomputable def eucLin (M : Matrix R C ℝ) : EuclideanSpace ℝ C →L[ℝ] EuclideanSpace ℝ R :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
/-- Definitional unfolding of `eucLin`. -/
theorem eucLin_def (M : Matrix R C ℝ) :
    eucLin M = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) := by rfl
/-- Coordinate representation of `eucLin M x` as matrix-vector multiplication `M *ᵥ x.ofLp`. -/
@[simp] theorem ofLp_eucLin (M : Matrix R C ℝ) (x : EuclideanSpace ℝ C) :
    (eucLin M x).ofLp = M *ᵥ x.ofLp := by rfl
/-- Pointwise coordinate evaluation of `eucLin M x` at row `r`. -/
theorem eucLin_apply (M : Matrix R C ℝ) (x : EuclideanSpace ℝ C) (r : R) :
    eucLin M x r = (M *ᵥ x.ofLp) r := by rfl
@[simp] theorem eucLin_zero : eucLin (0 : Matrix R C ℝ) = 0 := by ext x r; simp [eucLin_apply]
theorem eucLin_add (M N : Matrix R C ℝ) : eucLin (M + N) = eucLin M + eucLin N := by
  ext x r; simp [eucLin_apply, add_mulVec]
theorem eucLin_sub (M N : Matrix R C ℝ) : eucLin (M - N) = eucLin M - eucLin N := by
  ext x r; simp [eucLin_apply, sub_eq_add_neg, add_mulVec, neg_mulVec]
@[simp] theorem eucLin_neg (M : Matrix R C ℝ) : eucLin (-M) = -eucLin M := by
  ext x r; simp [eucLin_apply, neg_mulVec]
theorem eucLin_smul (c : ℝ) (M : Matrix R C ℝ) : eucLin (c • M) = c • eucLin M := by
  ext x r; simp [eucLin_apply, smul_mulVec]
/-- Global Lipschitz continuity of `eucLin M` with constant `‖eucLin M‖₊`. -/
theorem lipschitzWith_eucLin (M : Matrix R C ℝ) : LipschitzWith ‖eucLin M‖₊ (eucLin M) :=
  (eucLin M).lipschitzWith
end MatrixAction

/-- Matrix multiplication corresponds to composition of `eucLin` continuous linear maps. -/
theorem eucLin_mul {R K C : Type*} [Fintype R] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (M : Matrix R K ℝ) (N : Matrix K C ℝ) :
    eucLin (M * N) = (eucLin M).comp (eucLin N) := by ext x r; simp [eucLin_apply, mulVec_mulVec]
/-- Applying `eucLin (M * N)` to a vector applies `eucLin N` followed by `eucLin M`. -/
@[simp] theorem eucLin_mul_apply {R K C : Type*} [Fintype R] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (M : Matrix R K ℝ) (N : Matrix K C ℝ) (x : EuclideanSpace ℝ C) :
    eucLin (M * N) x = eucLin M (eucLin N x) := by rw [eucLin_mul, ContinuousLinearMap.comp_apply]
/-- The identity matrix induces the identity continuous linear operator on `EuclideanSpace ℝ R`. -/
@[simp] theorem eucLin_one {R : Type*} [Fintype R] [DecidableEq R] :
    eucLin (1 : Matrix R R ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ R) := by
  ext x r; simp [eucLin_apply]
/-- Adjoint inner-product law $\langle M x, y \rangle = \langle x, M^\top y \rangle$ for `eucLin`.
-/
theorem inner_eucLin_left {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (M : Matrix R C ℝ) (x : EuclideanSpace ℝ C) (y : EuclideanSpace ℝ R) :
    ⟪eucLin M x, y⟫ = ⟪x, eucLin Mᵀ y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, eucLin_apply, mulVec, dotProduct,
    transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Symmetric adjoint inner-product law $\langle x, M y \rangle = \langle M^\top x, y \rangle$. -/
theorem inner_eucLin_right {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (M : Matrix R C ℝ) (x : EuclideanSpace ℝ R) (y : EuclideanSpace ℝ C) :
    ⟪x, eucLin M y⟫ = ⟪eucLin Mᵀ x, y⟫ :=
  by rw [real_inner_comm, inner_eucLin_left, real_inner_comm]

section Polyhedra
variable {q : ℕ} {ι : Type*} [Fintype ι]
private def rowVec (G : Matrix (Fin q) ι ℝ) (r : Fin q) : EuclideanSpace ℝ ι := WithLp.toLp 2 (G r)
private lemma inner_rowVec_left (G : Matrix (Fin q) ι ℝ) (r : Fin q) (x : EuclideanSpace ℝ ι) :
    ⟪rowVec G r, x⟫ = (G *ᵥ x.ofLp) r := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Convex polyhedron $\{x \in \mathbb{R}^\iota \mid G x \le h\}$ in `EuclideanSpace ℝ ι`. -/
@[nolint defsWithUnderscore]
def polyhedron (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ r : Fin q, (G *ᵥ x.ofLp) r ≤ h r}
/-- Definitional unfolding of `polyhedron`. -/
theorem polyhedron_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) :
    polyhedron G h = {x | ∀ r : Fin q, (G *ᵥ x.ofLp) r ≤ h r} := by rfl
/-- Membership characterization for `polyhedron G h`. -/
@[simp, grind =] theorem mem_polyhedron_iff {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {x : EuclideanSpace ℝ ι} : x ∈ polyhedron G h ↔ ∀ r : Fin q, (G *ᵥ x.ofLp) r ≤ h r := by rfl
/-- Operator characterization of membership in `polyhedron G h` via `eucLin G`. -/
theorem mem_polyhedron_iff_eucLin [DecidableEq ι] {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {x : EuclideanSpace ℝ ι} : x ∈ polyhedron G h ↔ ∀ r : Fin q, eucLin G x r ≤ h r := by rfl
/-- Every matrix-inequality set `polyhedron G h` satisfies `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_polyhedron (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) :
    TauCeti.IsConvexPolyhedron (polyhedron G h) := by
  rw [TauCeti.isConvexPolyhedron_iff]
  refine ⟨q, fun r ↦ (innerSL ℝ (rowVec G r)).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ ι) (h r), ?_⟩
  ext x; simp [inner_rowVec_left]
/-- Every `polyhedron G h` is topologically closed. -/
theorem isClosed_polyhedron (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) : IsClosed (polyhedron G h) :=
  (isConvexPolyhedron_polyhedron G h).isClosed
/-- Every `polyhedron G h` is convex over `ℝ`. -/
theorem convex_polyhedron (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) : Convex ℝ (polyhedron G h) :=
  (isConvexPolyhedron_polyhedron G h).convex

/-- Euclidean metric projection $\mathrm{proj}_C(w)$ onto a nonempty polyhedron $C = \{G x \le h\}$.
-/
@[nolint defsWithUnderscore]
noncomputable def projPolyhedron (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  GameTheory.hilbertProjection (polyhedron G h) hne (isClosed_polyhedron G h).isComplete
    (convex_polyhedron G h) w
/-- Definitional unfolding of `projPolyhedron`. -/
theorem projPolyhedron_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (w : EuclideanSpace ℝ ι) : projPolyhedron G h hne w =
      GameTheory.hilbertProjection (polyhedron G h) hne (isClosed_polyhedron G h).isComplete
        (convex_polyhedron G h) w := by rfl
/-- The polyhedral projection `projPolyhedron G h hne w` lies in `polyhedron G h`. -/
theorem projPolyhedron_mem (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (w : EuclideanSpace ℝ ι) :
    projPolyhedron G h hne w ∈ polyhedron G h :=
  GameTheory.hilbertProjection_mem (polyhedron G h) hne (isClosed_polyhedron G h).isComplete
    (convex_polyhedron G h) w
/-- Obtuse-angle variational inequality for `projPolyhedron`. -/
theorem inner_projPolyhedron_le_zero {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (w : EuclideanSpace ℝ ι) {z : EuclideanSpace ℝ ι}
    (hz : z ∈ polyhedron G h) :
    ⟪w - projPolyhedron G h hne w, z - projPolyhedron G h hne w⟫ ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero hne (isClosed_polyhedron G h).isComplete
    (convex_polyhedron G h) w hz
/-- Variational characterization of `projPolyhedron`. -/
theorem eq_projPolyhedron_iff {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) {w p : EuclideanSpace ℝ ι} :
    p = projPolyhedron G h hne w ↔ p ∈ polyhedron G h ∧ ∀ z ∈ polyhedron G h, ⟪w - p, z - p⟫ ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hne (isClosed_polyhedron G h).isComplete
    (convex_polyhedron G h)
/-- Points already belonging to `polyhedron G h` are fixed by `projPolyhedron`. -/
@[simp] theorem projPolyhedron_eq_self {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) {w : EuclideanSpace ℝ ι} (hw : w ∈ polyhedron G h) :
    projPolyhedron G h hne w = w :=
  GameTheory.hilbertProjection_eq_self hne (isClosed_polyhedron G h).isComplete
    (convex_polyhedron G h) hw
/-- Idempotence of `projPolyhedron`. -/
@[simp] theorem projPolyhedron_idem (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (w : EuclideanSpace ℝ ι) :
    projPolyhedron G h hne (projPolyhedron G h hne w) = projPolyhedron G h hne w :=
  GameTheory.hilbertProjection_idem (polyhedron G h) hne (isClosed_polyhedron G h).isComplete
    (convex_polyhedron G h) w
/-- Firm non-expansiveness of `projPolyhedron`. -/
theorem norm_projPolyhedron_sub_sq_le_inner {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (w₁ w₂ : EuclideanSpace ℝ ι) :
    ‖projPolyhedron G h hne w₁ - projPolyhedron G h hne w₂‖ ^ 2 ≤
      ⟪w₁ - w₂, projPolyhedron G h hne w₁ - projPolyhedron G h hne w₂⟫ :=
  GameTheory.norm_hilbertProjection_sub_sq_le_inner hne (isClosed_polyhedron G h).isComplete
    (convex_polyhedron G h) w₁ w₂
/-- Non-expansiveness (`1`-Lipschitz continuity) of `projPolyhedron`. -/
theorem lipschitzWith_one_projPolyhedron (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) : LipschitzWith 1 (projPolyhedron G h hne) :=
  GameTheory.lipschitzWith_one_hilbertProjection (polyhedron G h) hne
    (isClosed_polyhedron G h).isComplete (convex_polyhedron G h)
/-- Continuity of `projPolyhedron`. -/
theorem continuous_projPolyhedron (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) : Continuous (projPolyhedron G h hne) :=
  GameTheory.continuous_hilbertProjection (polyhedron G h) hne
    (isClosed_polyhedron G h).isComplete (convex_polyhedron G h)
end Polyhedra

/-! ### Part 2: Followers' Coupled Nash Game and Variational Equilibria -/

section SingleFollower
variable {mi T : ℕ}
/-- Individual follower objective
$J_i(x_i; y) = \|x_i - r_i\|^2 + \langle p + y, W_i A_i x_i \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def followerObj (r_i : AgentSpace mi T) (p y : TariffSpace T)
    (W_i : Matrix (Fin T) (Fin T) ℝ) (A_i : Matrix (Fin T) (Fin mi × Fin T) ℝ)
    (x_i : AgentSpace mi T) : ℝ := ‖x_i - r_i‖ ^ 2 + ⟪p + y, eucLin (W_i * A_i) x_i⟫
/-- Definitional unfolding of `followerObj`. -/
theorem followerObj_def (r_i : AgentSpace mi T) (p y : TariffSpace T)
    (W_i : Matrix (Fin T) (Fin T) ℝ) (A_i : Matrix (Fin T) (Fin mi × Fin T) ℝ)
    (x_i : AgentSpace mi T) :
    followerObj r_i p y W_i A_i x_i = ‖x_i - r_i‖ ^ 2 + ⟪p + y, eucLin (W_i * A_i) x_i⟫ := by rfl
/-- Gradient $\nabla_{x_i} J_i(x_i; y) = 2(x_i - r_i) + A_i^\top W_i^\top (p + y)$ in `x_i`. -/
@[nolint defsWithUnderscore]
noncomputable def followerGrad (r_i : AgentSpace mi T) (p y : TariffSpace T)
    (W_i : Matrix (Fin T) (Fin T) ℝ) (A_i : Matrix (Fin T) (Fin mi × Fin T) ℝ)
    (x_i : AgentSpace mi T) : AgentSpace mi T :=
  (2 : ℝ) • (x_i - r_i) + eucLin (A_iᵀ * W_iᵀ) (p + y)
/-- Definitional unfolding of `followerGrad`. -/
theorem followerGrad_def (r_i : AgentSpace mi T) (p y : TariffSpace T)
    (W_i : Matrix (Fin T) (Fin T) ℝ) (A_i : Matrix (Fin T) (Fin mi × Fin T) ℝ)
    (x_i : AgentSpace mi T) :
    followerGrad r_i p y W_i A_i x_i = (2 : ℝ) • (x_i - r_i) + eucLin (A_iᵀ * W_iᵀ) (p + y) :=
  by rfl
/-- Exact second-order Taylor expansion witnessing `2`-strong convexity of `followerObj`. -/
theorem followerObj_sub_eq (r_i : AgentSpace mi T) (p y : TariffSpace T)
    (W_i : Matrix (Fin T) (Fin T) ℝ) (A_i : Matrix (Fin T) (Fin mi × Fin T) ℝ)
    (x_i x_i' : AgentSpace mi T) :
    followerObj r_i p y W_i A_i x_i' - followerObj r_i p y W_i A_i x_i =
      ⟪followerGrad r_i p y W_i A_i x_i, x_i' - x_i⟫ + ‖x_i' - x_i‖ ^ 2 := by
  have hlin : ⟪p + y, eucLin (W_i * A_i) x_i'⟫ - ⟪p + y, eucLin (W_i * A_i) x_i⟫ =
      ⟪eucLin (A_iᵀ * W_iᵀ) (p + y), x_i' - x_i⟫ := by
    rw [← inner_sub_right, ← map_sub, inner_eucLin_right, transpose_mul]
  rw [followerObj_def, followerObj_def, followerGrad_def,
    show x_i' - r_i = (x_i - r_i) + (x_i' - x_i) by abel, norm_add_sq_real]
  rw [inner_add_left (2 • (x_i - r_i)), real_inner_smul_left]
  linarith
/-- Strict Fréchet derivative of `followerObj` at `x_i` is the Riesz dual of `followerGrad`. -/
theorem hasStrictFDerivAt_followerObj (r_i : AgentSpace mi T) (p y : TariffSpace T)
    (W_i : Matrix (Fin T) (Fin T) ℝ) (A_i : Matrix (Fin T) (Fin mi × Fin T) ℝ)
    (x_i : AgentSpace mi T) : HasStrictFDerivAt (followerObj r_i p y W_i A_i)
      (InnerProductSpace.toDual ℝ (AgentSpace mi T) (followerGrad r_i p y W_i A_i x_i)) x_i := by
  have hquad := (hasStrictFDerivAt_norm_sq (x_i - r_i)).comp x_i
    ((hasStrictFDerivAt_id x_i).sub_const r_i)
  let L : AgentSpace mi T →L[ℝ] ℝ := (innerSL ℝ (p + y)).comp (eucLin (W_i * A_i))
  refine (hquad.add (L.hasStrictFDerivAt (x := x_i))).congr_fderiv ?_
  ext d; simp [L, followerGrad_def, inner_eucLin_right]
/-- Hilbert gradient of `followerObj` with respect to `x_i` is `followerGrad`. -/
theorem hasGradientAt_followerObj (r_i : AgentSpace mi T) (p y : TariffSpace T)
    (W_i : Matrix (Fin T) (Fin T) ℝ) (A_i : Matrix (Fin T) (Fin mi × Fin T) ℝ)
    (x_i : AgentSpace mi T) :
    HasGradientAt (followerObj r_i p y W_i A_i) (followerGrad r_i p y W_i A_i x_i) x_i :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (hasStrictFDerivAt_followerObj r_i p y W_i A_i x_i).hasFDerivAt
/-- Evaluating `∇ (followerObj r_i p y W_i A_i)` at `x_i` returns `followerGrad`. -/
@[simp] theorem gradient_followerObj (r_i : AgentSpace mi T) (p y : TariffSpace T)
    (W_i : Matrix (Fin T) (Fin T) ℝ) (A_i : Matrix (Fin T) (Fin mi × Fin T) ℝ)
    (x_i : AgentSpace mi T) :
    ∇ (followerObj r_i p y W_i A_i) x_i = followerGrad r_i p y W_i A_i x_i :=
  (hasGradientAt_followerObj r_i p y W_i A_i x_i).gradient
end SingleFollower

section CoupledGame
variable {N T : ℕ} {m : Fin N → ℕ}
/-- Horizontal block-concatenated offtake matrix $A = [A_1, \dots, A_N]$. -/
@[nolint defsWithUnderscore]
def stackedOfftakeMatrix (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) :
    Matrix (Fin T) (JointIdx N m T) ℝ := fun t idx ↦ A idx.1 t idx.2
/-- Definitional unfolding of `stackedOfftakeMatrix`. -/
theorem stackedOfftakeMatrix_def (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) :
    stackedOfftakeMatrix A = fun t idx ↦ A idx.1 t idx.2 := by rfl
/-- Entrywise evaluation of `stackedOfftakeMatrix`. -/
@[simp, grind =] theorem stackedOfftakeMatrix_apply
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (t : Fin T) (idx : JointIdx N m T) :
    stackedOfftakeMatrix A t idx = A idx.1 t idx.2 := by rfl
/-- Applying `eucLin (stackedOfftakeMatrix A)` sums individual agent offtakes. -/
theorem eucLin_stackedOfftakeMatrix (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (x : ProfileSpace N m T) :
    eucLin (stackedOfftakeMatrix A) x = ∑ i : Fin N, eucLin (A i) (agentSlice x i) := by
  ext t; rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [ofLp_eucLin, mulVec, dotProduct, stackedOfftakeMatrix_apply, agentSlice_def]
  exact Fintype.sum_sigma (f := fun idx : JointIdx N m T ↦ A idx.1 t idx.2 * x idx)
/-- Offtake of `updateAgent x i xi` splits into agent `i`'s offtake plus rival offtakes. -/
theorem eucLin_stackedOfftakeMatrix_updateAgent
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (x : ProfileSpace N m T) (i : Fin N)
    (xi : AgentSpace (m i) T) : eucLin (stackedOfftakeMatrix A) (updateAgent x i xi) =
      eucLin (A i) xi + ∑ j ∈ Finset.univ.erase i, eucLin (A j) (agentSlice x j) := by
  rw [eucLin_stackedOfftakeMatrix, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    agentSlice_updateAgent_self]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
    rw [agentSlice_updateAgent_of_ne x (Finset.ne_of_mem_erase hj) xi]

/-- Coupled community feasible set $\Omega = \{x \in \prod_{i=1}^N \mathcal{X}_i \mid
\sum_{i=1}^N A_i x_i \le b\}$. -/
@[nolint defsWithUnderscore]
def coupledFeasibleSet (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b : TariffSpace T) :
    Set (ProfileSpace N m T) := {x | (∀ i : Fin N, agentSlice x i ∈ localSets i) ∧
      ∀ t : Fin T, (eucLin (stackedOfftakeMatrix A) x) t ≤ b t}
/-- Definitional unfolding of `coupledFeasibleSet`. -/
theorem coupledFeasibleSet_def (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b : TariffSpace T) :
    coupledFeasibleSet localSets A b = {x | (∀ i : Fin N, agentSlice x i ∈ localSets i) ∧
      ∀ t : Fin T, (eucLin (stackedOfftakeMatrix A) x) t ≤ b t} := by rfl
/-- Membership characterization for `coupledFeasibleSet`. -/
@[simp, grind =] theorem mem_coupledFeasibleSet_iff
    {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
    {A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ} {b : TariffSpace T}
    {x : ProfileSpace N m T} : x ∈ coupledFeasibleSet localSets A b ↔
      (∀ i : Fin N, agentSlice x i ∈ localSets i) ∧
        ∀ t : Fin T, (eucLin (stackedOfftakeMatrix A) x) t ≤ b t := by rfl
/-- Convexity of all local sets `localSets i` implies convexity of `coupledFeasibleSet`. -/
theorem convex_coupledFeasibleSet {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
    (hconv : ∀ i : Fin N, Convex ℝ (localSets i))
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b : TariffSpace T) :
    Convex ℝ (coupledFeasibleSet localSets A b) := by
  rintro x ⟨hx_loc, hx_cap⟩ z ⟨hz_loc, hz_cap⟩ a c ha hc hac
  refine ⟨fun i ↦ hconv i (hx_loc i) (hz_loc i) ha hc hac, fun t ↦ ?_⟩
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hx_cap t) ha, mul_le_mul_of_nonneg_left (hz_cap t) hc,
    show a * b t + c * b t = b t by rw [← add_mul, hac, one_mul]]

/-- Agent $i$'s unilateral feasible slice $\{x_i \in \mathcal{X}_i \mid A_i x_i +
\sum_{j \ne i} A_j x_j \le b\}$. -/
@[nolint defsWithUnderscore] def followerSlice (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b : TariffSpace T)
    (x : ProfileSpace N m T) (i : Fin N) : Set (AgentSpace (m i) T) :=
  {xi ∈ localSets i | ∀ t : Fin T,
    (eucLin (A i) xi + ∑ j ∈ Finset.univ.erase i, eucLin (A j) (agentSlice x j)) t ≤ b t}
/-- Definitional unfolding of `followerSlice`. -/
theorem followerSlice_def (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b : TariffSpace T)
    (x : ProfileSpace N m T) (i : Fin N) :
    followerSlice localSets A b x i = {xi ∈ localSets i | ∀ t : Fin T,
      (eucLin (A i) xi + ∑ j ∈ Finset.univ.erase i, eucLin (A j) (agentSlice x j)) t ≤ b t} :=
  by rfl
/-- Membership characterization for `followerSlice`. -/
@[simp, grind =] theorem mem_followerSlice_iff {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
    {A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ} {b : TariffSpace T}
    {x : ProfileSpace N m T} {i : Fin N} {xi : AgentSpace (m i) T} :
    xi ∈ followerSlice localSets A b x i ↔ xi ∈ localSets i ∧ ∀ t : Fin T,
      (eucLin (A i) xi + ∑ j ∈ Finset.univ.erase i, eucLin (A j) (agentSlice x j)) t ≤ b t :=
  Iff.rfl
/-- When rival slices `j ≠ i` lie in `localSets j`, `xi ∈ followerSlice` iff
`updateAgent x i xi ∈ coupledFeasibleSet`. -/
theorem mem_followerSlice_iff_updateAgent_mem_coupledFeasibleSet
    {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
    {A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ} {b : TariffSpace T}
    {x : ProfileSpace N m T} {i : Fin N} (hloc : ∀ j : Fin N, j ≠ i → agentSlice x j ∈ localSets j)
    {xi : AgentSpace (m i) T} :
    xi ∈ followerSlice localSets A b x i ↔ updateAgent x i xi ∈ coupledFeasibleSet localSets A b :=
  by
  rw [mem_followerSlice_iff, mem_coupledFeasibleSet_iff, eucLin_stackedOfftakeMatrix_updateAgent]
  refine and_congr_left' ⟨fun hxi j ↦ ?_, fun hall ↦ by simpa using hall i⟩
  rcases eq_or_ne j i with rfl | hne <;> [simpa using hxi; simpa [hne] using hloc j hne]
/-- Any `x ∈ coupledFeasibleSet` satisfies `agentSlice x i ∈ followerSlice` for every `i`. -/
theorem self_mem_followerSlice_of_mem_coupledFeasibleSet
    {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
    {A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ} {b : TariffSpace T}
    {x : ProfileSpace N m T} (hx : x ∈ coupledFeasibleSet localSets A b) (i : Fin N) :
    agentSlice x i ∈ followerSlice localSets A b x i := by
  rwa [mem_followerSlice_iff_updateAgent_mem_coupledFeasibleSet (fun j _ ↦ hx.1 j),
    updateAgent_eq_self]

/-- Rival-indexed constraint map on `PiLp 2` corresponding to `followerSlice`. -/
@[nolint defsWithUnderscore]
noncomputable def followerConstraintMap (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b : TariffSpace T) (i : Fin N)
    (xMinus : ∀ j : {j : Fin N // j ≠ i}, AgentSpace (m j.1) T) : Set (AgentSpace (m i) T) :=
  {xi ∈ localSets i | ∀ t : Fin T,
    (eucLin (A i) xi + ∑ j : {j : Fin N // j ≠ i}, eucLin (A j.1) (xMinus j)) t ≤ b t}
private lemma followerConstraintMap_playerExcept (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b : TariffSpace T)
    (x : ProfileSpace N m T) (i : Fin N) : followerConstraintMap localSets A b i
      (playerExcept ((stackAgents N m T).symm x) i) = followerSlice localSets A b x i :=
  by
  ext xi; simp only [followerConstraintMap, mem_followerSlice_iff, mem_ofPred_eq,
    playerExcept_apply, stackAgents_symm_apply]
  rw [show (∑ j : {j : Fin N // j ≠ i}, eucLin (A j.1) (agentSlice x j.1)) =
    ∑ j ∈ Finset.univ.erase i, eucLin (A j) (agentSlice x j) from
    Finset.sum_bij (fun (j : {j : Fin N // j ≠ i}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)]

/-- Generalized Nash equilibrium (`IsFollowerGNE`) of the coupled followers' game given `y`. -/
@[nolint defsWithUnderscore] def IsFollowerGNE (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (b y : TariffSpace T) (xStar : ProfileSpace N m T) : Prop :=
  (∀ i : Fin N, agentSlice xStar i ∈ followerSlice localSets A b xStar i) ∧
    ∀ i : Fin N, ∀ xi ∈ followerSlice localSets A b xStar i,
      followerObj (r i) p y (W i) (A i) (agentSlice xStar i) ≤ followerObj (r i) p y (W i) (A i) xi
/-- Definitional unfolding of `IsFollowerGNE`. -/
theorem isFollowerGNE_def (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (b y : TariffSpace T) (xStar : ProfileSpace N m T) :
    IsFollowerGNE localSets r p W A b y xStar =
      ((∀ i : Fin N, agentSlice xStar i ∈ followerSlice localSets A b xStar i) ∧
        ∀ i : Fin N, ∀ xi ∈ followerSlice localSets A b xStar i,
          followerObj (r i) p y (W i) (A i) (agentSlice xStar i) ≤
            followerObj (r i) p y (W i) (A i) xi) := by rfl

/-- Stacked game pseudogradient $F(x; y) = \mathrm{col}((\nabla_{x_i} J_i(x_i; y))_{i=1,\dots,N})$.
-/
@[nolint defsWithUnderscore]
noncomputable def followerPseudogradient (r : ∀ i : Fin N, AgentSpace (m i) T) (p y : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (x : ProfileSpace N m T) : ProfileSpace N m T :=
  stackAgents N m T (WithLp.toLp 2 fun i : Fin N ↦
    followerGrad (r i) p y (W i) (A i) (agentSlice x i))
/-- Definitional unfolding of `followerPseudogradient`. -/
theorem followerPseudogradient_def (r : ∀ i : Fin N, AgentSpace (m i) T) (p y : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (x : ProfileSpace N m T) :
    followerPseudogradient r p y W A x = stackAgents N m T (WithLp.toLp 2 fun i : Fin N ↦
      followerGrad (r i) p y (W i) (A i) (agentSlice x i)) := by rfl
/-- Agent $i$'s slice of `followerPseudogradient` is `followerGrad` at `agentSlice x i`. -/
@[simp, grind =] theorem agentSlice_followerPseudogradient
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p y : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (x : ProfileSpace N m T) (i : Fin N) :
    agentSlice (followerPseudogradient r p y W A x) i =
      followerGrad (r i) p y (W i) (A i) (agentSlice x i) := by rfl
/-- Exact difference identity $F(x; y) - F(z; y) = 2(x - z)$ for `followerPseudogradient`. -/
theorem followerPseudogradient_sub (r : ∀ i : Fin N, AgentSpace (m i) T) (p y : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (x z : ProfileSpace N m T) :
    followerPseudogradient r p y W A x - followerPseudogradient r p y W A z = (2 : ℝ) • (x - z) :=
  by
  refine ext_agentSlice fun i ↦ ?_
  simp only [agentSlice_sub, agentSlice_followerPseudogradient, agentSlice_smul, followerGrad_def]
  module
/-- `followerPseudogradient` is `2`-strongly monotone on every subset `K`. -/
theorem isStronglyMonotoneOperatorOn_followerPseudogradient (K : Set (ProfileSpace N m T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p y : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) :
    GameTheory.IsStronglyMonotoneOperatorOn K 2 (followerPseudogradient r p y W A) := by
  intro x _ z _; rw [followerPseudogradient_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Variational generalized Nash equilibrium (`v`-GNE) solving $\mathrm{VI}(\Omega, F(\cdot; y))$.
-/
@[nolint defsWithUnderscore] def IsFollowerVGNE (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (b y : TariffSpace T) (xStar : ProfileSpace N m T) : Prop :=
  GameTheory.IsVariationalInequalitySol (coupledFeasibleSet localSets A b)
    (followerPseudogradient r p y W A) xStar
/-- Definitional unfolding of `IsFollowerVGNE`. -/
theorem isFollowerVGNE_def (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (b y : TariffSpace T) (xStar : ProfileSpace N m T) :
    IsFollowerVGNE localSets r p W A b y xStar =
      GameTheory.IsVariationalInequalitySol (coupledFeasibleSet localSets A b)
        (followerPseudogradient r p y W A) xStar := by rfl
/-- Solution set $\mathcal{E}(y) = \mathrm{SOL}(F(\cdot; y), \Omega)$ of `v`-GNEs given `y`. -/
@[nolint defsWithUnderscore] def vGNESet (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (b y : TariffSpace T) : Set (ProfileSpace N m T) :=
  {xStar | IsFollowerVGNE localSets r p W A b y xStar}
/-- Definitional unfolding of `vGNESet`. -/
theorem vGNESet_def (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b y : TariffSpace T) :
    vGNESet localSets r p W A b y = {xStar | IsFollowerVGNE localSets r p W A b y xStar} := by rfl

section EquilibriumAPI
variable {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
  {r : ∀ i : Fin N, AgentSpace (m i) T} {p : TariffSpace T}
  {W : Fin N → Matrix (Fin T) (Fin T) ℝ}
  {A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ}
  {b y : TariffSpace T} {xStar : ProfileSpace N m T}
/-- Logical equivalence unfolding `IsFollowerGNE`. -/
@[simp, grind =] theorem isFollowerGNE_iff : IsFollowerGNE localSets r p W A b y xStar ↔
    (∀ i : Fin N, agentSlice xStar i ∈ followerSlice localSets A b xStar i) ∧
      ∀ i : Fin N, ∀ xi ∈ followerSlice localSets A b xStar i,
        followerObj (r i) p y (W i) (A i) (agentSlice xStar i) ≤
          followerObj (r i) p y (W i) (A i) xi := by rfl
/-- Exact bridge between `IsFollowerGNE` and `IsGenNashEquilibriumOn` via `stackAgents`. -/
theorem isFollowerGNE_iff_isGenNashEquilibriumOn : IsFollowerGNE localSets r p W A b y xStar ↔
    IsGenNashEquilibriumOn (followerConstraintMap localSets A b)
      (fun i u ↦ followerObj (r i) p y (W i) (A i) (u i)) ((stackAgents N m T).symm xStar) := by
  rw [isFollowerGNE_iff, isGenNashEquilibriumOn_iff]
  simp only [followerConstraintMap_playerExcept, stackAgents_symm_apply, playerUpdate_self]
/-- For `0 < N`, `IsFollowerGNE` is equivalent to `xStar ∈ coupledFeasibleSet` and unilateral
`IsMinOn` on each `followerSlice`. -/
theorem isFollowerGNE_iff_mem_coupledFeasibleSet_and_isMinOn (hN : 0 < N) :
    IsFollowerGNE localSets r p W A b y xStar ↔ xStar ∈ coupledFeasibleSet localSets A b ∧
      ∀ i : Fin N, IsMinOn (followerObj (r i) p y (W i) (A i))
        (followerSlice localSets A b xStar i) (agentSlice xStar i) := by
  rw [isFollowerGNE_iff]
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ⟨?_, fun i xi hxi ↦ hmin i xi hxi⟩,
    fun ⟨hx, hmin⟩ ↦ ⟨self_mem_followerSlice_of_mem_coupledFeasibleSet hx,
      fun i xi hxi ↦ hmin i hxi⟩⟩
  have hi₀ := (mem_followerSlice_iff_updateAgent_mem_coupledFeasibleSet
    (fun j _ ↦ (hmem j).1)).mp (hmem ⟨0, hN⟩)
  rwa [updateAgent_eq_self] at hi₀
/-- Logical characterization of `IsFollowerVGNE`. -/
@[simp, grind =] theorem isFollowerVGNE_iff : IsFollowerVGNE localSets r p W A b y xStar ↔
    xStar ∈ coupledFeasibleSet localSets A b ∧ ∀ x ∈ coupledFeasibleSet localSets A b,
      0 ≤ ⟪followerPseudogradient r p y W A xStar, x - xStar⟫ :=
  GameTheory.isVariationalInequalitySol_iff
/-- Membership characterization for `vGNESet`. -/
@[simp, grind =] theorem mem_vGNESet_iff :
    xStar ∈ vGNESet localSets r p W A b y ↔ IsFollowerVGNE localSets r p W A b y xStar := by rfl
/-- Quadratic unilateral optimality growth of any `v`-GNE on `followerSlice`. -/
theorem IsFollowerVGNE.followerObj_add_norm_sq_le
    (hvgne : IsFollowerVGNE localSets r p W A b y xStar) {i : Fin N} {xi : AgentSpace (m i) T}
    (hxi : xi ∈ followerSlice localSets A b xStar i) :
    followerObj (r i) p y (W i) (A i) (agentSlice xStar i) + ‖xi - agentSlice xStar i‖ ^ 2 ≤
      followerObj (r i) p y (W i) (A i) xi := by
  have hvi := hvgne.2 (updateAgent xStar i xi)
    ((mem_followerSlice_iff_updateAgent_mem_coupledFeasibleSet (fun j _ ↦ hvgne.1.1 j)).mp hxi)
  rw [inner_updateAgent_sub_self, agentSlice_followerPseudogradient] at hvi
  linarith [followerObj_sub_eq (r i) p y (W i) (A i) (agentSlice xStar i) xi]
/-- Every variational generalized Nash equilibrium (`IsFollowerVGNE`) is an `IsFollowerGNE`. -/
theorem IsFollowerVGNE.isFollowerGNE (hvgne : IsFollowerVGNE localSets r p W A b y xStar) :
    IsFollowerGNE localSets r p W A b y xStar :=
  ⟨self_mem_followerSlice_of_mem_coupledFeasibleSet hvgne.1, fun i xi hxi ↦ by
    linarith [hvgne.followerObj_add_norm_sq_le hxi, sq_nonneg ‖xi - agentSlice xStar i‖]⟩
/-- Strict unilateral minimization at any `v`-GNE for every `xi ≠ agentSlice xStar i`. -/
theorem IsFollowerVGNE.followerObj_lt_of_ne (hvgne : IsFollowerVGNE localSets r p W A b y xStar)
    {i : Fin N} {xi : AgentSpace (m i) T} (hxi : xi ∈ followerSlice localSets A b xStar i)
    (hne : xi ≠ agentSlice xStar i) :
    followerObj (r i) p y (W i) (A i) (agentSlice xStar i) < followerObj (r i) p y (W i) (A i) xi :=
  by linarith [hvgne.followerObj_add_norm_sq_le hxi, sq_pos_of_pos (norm_sub_pos_iff.mpr hne)]
end EquilibriumAPI
end CoupledGame

/-! ### Part 3: Parametric Follower Response, Singleton `v`-GNE Set, and Shift Counterexample -/

section ParametricResponse
variable {N T : ℕ} {m : Fin N → ℕ}
/-- Stacked tariff-sensitivity matrix $\Theta_A = \mathrm{col}((-\frac{1}{2} A_i^\top W_i^\top))$.
-/
@[nolint defsWithUnderscore] noncomputable def thetaAMatrix (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) :
    Matrix (JointIdx N m T) (Fin T) ℝ :=
  fun idx t ↦ (-(1 / 2 : ℝ) • ((A idx.1)ᵀ * (W idx.1)ᵀ)) idx.2 t
/-- Definitional unfolding of `thetaAMatrix`. -/
theorem thetaAMatrix_def (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) :
    thetaAMatrix W A = fun idx t ↦ (-(1 / 2 : ℝ) • ((A idx.1)ᵀ * (W idx.1)ᵀ)) idx.2 t := by rfl
/-- Agent $i$'s slice of `eucLin (thetaAMatrix W A) y` equals $-(1 / 2) A_i^\top W_i^\top y$. -/
@[simp] theorem agentSlice_eucLin_thetaAMatrix (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (y : TariffSpace T) (i : Fin N) :
    agentSlice (eucLin (thetaAMatrix W A) y) i = -(1 / 2 : ℝ) • eucLin ((A i)ᵀ * (W i)ᵀ) y := by
  ext p; simp only [agentSlice_apply, PiLp.smul_apply, smul_eq_mul, eucLin_apply, thetaAMatrix,
    mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.smul_apply]; ring
/-- Stacked baseline shift $\Theta_b = \mathrm{col}((\frac{1}{2} A_i^\top W_i^\top p - r_i))$
satisfying $F(x; y) = 2 (x - (\Theta_A y - \Theta_b))$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaBVec (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) : ProfileSpace N m T :=
  stackAgents N m T (WithLp.toLp 2 fun i : Fin N ↦
    (1 / 2 : ℝ) • eucLin ((A i)ᵀ * (W i)ᵀ) p - r i)
/-- Definitional unfolding of `thetaBVec`. -/
theorem thetaBVec_def (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) : thetaBVec r p W A =
      stackAgents N m T (WithLp.toLp 2 fun i : Fin N ↦
        (1 / 2 : ℝ) • eucLin ((A i)ᵀ * (W i)ᵀ) p - r i) := by rfl
/-- Agent $i$'s slice of `thetaBVec` equals $(1 / 2) A_i^\top W_i^\top p - r_i$. -/
@[simp, grind =] theorem agentSlice_thetaBVec (r : ∀ i : Fin N, AgentSpace (m i) T)
    (p : TariffSpace T) (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (i : Fin N) :
    agentSlice (thetaBVec r p W A) i = (1 / 2 : ℝ) • eucLin ((A i)ᵀ * (W i)ᵀ) p - r i := by rfl
/-- Unscaled shift vector $\mathrm{col}((A_i^\top W_i^\top p - r_i))$ omitting the factor `1 / 2`.
-/
@[nolint defsWithUnderscore]
noncomputable def thetaBVecPaper (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) : ProfileSpace N m T :=
  stackAgents N m T (WithLp.toLp 2 fun i : Fin N ↦ eucLin ((A i)ᵀ * (W i)ᵀ) p - r i)
/-- Definitional unfolding of `thetaBVecPaper`. -/
theorem thetaBVecPaper_def (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) : thetaBVecPaper r p W A =
      stackAgents N m T (WithLp.toLp 2 fun i : Fin N ↦ eucLin ((A i)ᵀ * (W i)ᵀ) p - r i) := by rfl
/-- Agent $i$'s slice of `thetaBVecPaper` equals $A_i^\top W_i^\top p - r_i$. -/
@[simp, grind =] theorem agentSlice_thetaBVecPaper (r : ∀ i : Fin N, AgentSpace (m i) T)
    (p : TariffSpace T) (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (i : Fin N) :
    agentSlice (thetaBVecPaper r p W A) i = eucLin ((A i)ᵀ * (W i)ᵀ) p - r i := by rfl
/-- Exact affine-identity representation $F(x; y) = 2 (x - (\Theta_A y - \Theta_b))$. -/
theorem followerPseudogradient_eq_two_smul (r : ∀ i : Fin N, AgentSpace (m i) T)
    (p y : TariffSpace T) (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (x : ProfileSpace N m T) :
    followerPseudogradient r p y W A x =
      (2 : ℝ) • (x - (eucLin (thetaAMatrix W A) y - thetaBVec r p W A)) := by
  refine ext_agentSlice fun i ↦ ?_
  simp only [agentSlice_followerPseudogradient, followerGrad_def, agentSlice_smul, agentSlice_sub,
    agentSlice_eucLin_thetaAMatrix, agentSlice_thetaBVec, map_add]
  module
end ParametricResponse

section GeneralParamResponse
variable {q T : ℕ} {ι : Type*} [Fintype ι]
/-- Parametric lower-level response $x^*(y; \Theta_A, \Theta_b) =
\mathrm{proj}_C(\Theta_A y - \Theta_b)$ onto $C = \{G x \le h\}$. -/
@[nolint defsWithUnderscore]
noncomputable def paramResponse (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (y : TariffSpace T) : EuclideanSpace ℝ ι := projPolyhedron G h hne (eucLin Θ_A y - Θ_b)
/-- Definitional unfolding of `paramResponse`. -/
theorem paramResponse_def (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (y : TariffSpace T) : paramResponse G h hne Θ_A Θ_b y =
      projPolyhedron G h hne (eucLin Θ_A y - Θ_b) := by rfl
/-- `paramResponse` always lies in `polyhedron G h`. -/
theorem paramResponse_mem (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (y : TariffSpace T) : paramResponse G h hne Θ_A Θ_b y ∈ polyhedron G h :=
  projPolyhedron_mem G h hne (eucLin Θ_A y - Θ_b)
/-- Global Lipschitz continuity of `paramResponse` with constant `‖eucLin Θ_A‖₊`. -/
theorem lipschitzWith_paramResponse (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) :
    LipschitzWith ‖eucLin Θ_A‖₊ (paramResponse G h hne Θ_A Θ_b) := by
  have haff : LipschitzWith ‖eucLin Θ_A‖₊ (fun y : TariffSpace T ↦ eucLin Θ_A y - Θ_b) :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simpa [dist_eq_norm, sub_sub_sub_cancel_right] using
        (eucLin Θ_A).lipschitzWith.dist_le_mul y₁ y₂
  have hcomp := (lipschitzWith_one_projPolyhedron G h hne).comp haff
  rwa [one_mul] at hcomp
/-- Continuity of `paramResponse` in the tariff vector `y`. -/
theorem continuous_paramResponse (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι) :
    Continuous (paramResponse G h hne Θ_A Θ_b) :=
  (lipschitzWith_paramResponse G h hne Θ_A Θ_b).continuous
end GeneralParamResponse

/-- Canonical equivalence indexing combined local and coupling inequality rows. -/
@[nolint defsWithUnderscore]
noncomputable def combinedRowEquiv (N : ℕ) (q_loc : Fin N → ℕ) (T : ℕ) :
    ((Σ i : Fin N, Fin (q_loc i)) ⊕ Fin T) ≃ Fin ((∑ i : Fin N, q_loc i) + T) :=
  Fintype.equivOfCardEq (by simp)
/-- Block-stacked constraint matrix $G$ combining local matrices `G_loc i` and `A`. -/
@[nolint defsWithUnderscore]
noncomputable def combinedConstraintMatrix {N T : ℕ} {m q_loc : Fin N → ℕ}
    (G_loc : ∀ i : Fin N, Matrix (Fin (q_loc i)) (Fin (m i) × Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) :
    Matrix (Fin ((∑ i : Fin N, q_loc i) + T)) (JointIdx N m T) ℝ :=
  fun r idx ↦ match (combinedRowEquiv N q_loc T).symm r with
    | Sum.inl p => if h : idx.1 = p.1 then G_loc p.1 p.2 (h ▸ idx.2) else 0
    | Sum.inr t => stackedOfftakeMatrix A t idx
/-- Block-stacked right-hand side vector $h$ combining `h_loc i` and shared grid capacity `b`. -/
@[nolint defsWithUnderscore] noncomputable def combinedConstraintRHS {N T : ℕ} {q_loc : Fin N → ℕ}
    (h_loc : ∀ i : Fin N, Fin (q_loc i) → ℝ) (b : TariffSpace T) :
    Fin ((∑ i : Fin N, q_loc i) + T) → ℝ :=
  fun r ↦ match (combinedRowEquiv N q_loc T).symm r with
    | Sum.inl p => h_loc p.1 p.2
    | Sum.inr t => b t

/-- When every local constraint set is `polyhedron (G_loc i) (h_loc i)`, `coupledFeasibleSet`
equals `polyhedron (combinedConstraintMatrix G_loc A) (combinedConstraintRHS h_loc b)`. -/
theorem coupledFeasibleSet_eq_polyhedron {N T : ℕ} {m q_loc : Fin N → ℕ}
    (G_loc : ∀ i : Fin N, Matrix (Fin (q_loc i)) (Fin (m i) × Fin T) ℝ)
    (h_loc : ∀ i : Fin N, Fin (q_loc i) → ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ) (b : TariffSpace T) :
    coupledFeasibleSet (fun i ↦ polyhedron (G_loc i) (h_loc i)) A b =
      polyhedron (combinedConstraintMatrix G_loc A) (combinedConstraintRHS h_loc b) := by
  have hloc_row (x : ProfileSpace N m T) (i : Fin N) (rl : Fin (q_loc i)) :
      (combinedConstraintMatrix G_loc A *ᵥ x.ofLp) (combinedRowEquiv N q_loc T (Sum.inl ⟨i, rl⟩)) =
        (G_loc i *ᵥ (agentSlice x i).ofLp) rl := by
    simp only [combinedConstraintMatrix, Equiv.symm_apply_apply, mulVec, dotProduct, agentSlice_def]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcap_row (x : ProfileSpace N m T) (t : Fin T) :
      (combinedConstraintMatrix G_loc A *ᵥ x.ofLp) (combinedRowEquiv N q_loc T (Sum.inr t)) =
        (stackedOfftakeMatrix A *ᵥ x.ofLp) t := by
    simp only [combinedConstraintMatrix, Equiv.symm_apply_apply, mulVec, dotProduct]
  ext x; rw [mem_coupledFeasibleSet_iff, mem_polyhedron_iff]
  refine ⟨fun ⟨hloc, hcap⟩ r ↦ ?_, fun hall ↦ ⟨fun i rl ↦ ?_, fun t ↦ ?_⟩⟩
  · obtain ⟨⟨i, rl⟩ | t, rfl⟩ := (combinedRowEquiv N q_loc T).surjective r
    · rw [hloc_row]; simpa [combinedConstraintRHS, Equiv.symm_apply_apply] using hloc i rl
    · rw [hcap_row]
      simpa [combinedConstraintRHS, Equiv.symm_apply_apply, eucLin_apply] using hcap t
  · have h := hall (combinedRowEquiv N q_loc T (Sum.inl ⟨i, rl⟩))
    rwa [hloc_row, show combinedConstraintRHS h_loc b
      (combinedRowEquiv N q_loc T (Sum.inl ⟨i, rl⟩)) = h_loc i rl by
        simp [combinedConstraintRHS, Equiv.symm_apply_apply]] at h
  · have h := hall (combinedRowEquiv N q_loc T (Sum.inr t))
    rwa [hcap_row, show combinedConstraintRHS h_loc b
      (combinedRowEquiv N q_loc T (Sum.inr t)) = b t by
        simp [combinedConstraintRHS, Equiv.symm_apply_apply]] at h

section Lemma1
variable {N T q : ℕ} {m : Fin N → ℕ} {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
  {r : ∀ i : Fin N, AgentSpace (m i) T} {p : TariffSpace T}
  {W : Fin N → Matrix (Fin T) (Fin T) ℝ}
  {A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ}
  {b : TariffSpace T} {G : Matrix (Fin q) (JointIdx N m T) ℝ} {h : Fin q → ℝ}
/-- Pointwise characterization of `IsFollowerVGNE` on a polyhedral coupled feasible set. -/
theorem isFollowerVGNE_iff_eq_paramResponse (hC : coupledFeasibleSet localSets A b = polyhedron G h)
    (hne : (polyhedron G h).Nonempty) {y : TariffSpace T} {xStar : ProfileSpace N m T} :
    IsFollowerVGNE localSets r p W A b y xStar ↔
      xStar = paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) y := by
  rw [IsFollowerVGNE, hC, GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne
      (isClosed_polyhedron G h).isComplete (convex_polyhedron G h)
      (show (0 : ℝ) < 1 / 2 by norm_num),
    followerPseudogradient_eq_two_smul, smul_smul]
  have hstep : xStar - ((1 / 2 : ℝ) * 2) •
      (xStar - (eucLin (thetaAMatrix W A) y - thetaBVec r p W A)) =
      eucLin (thetaAMatrix W A) y - thetaBVec r p W A := by norm_num
  rw [hstep, eq_comm]; rfl
/-- Singleton projection characterization of `vGNESet` on a nonempty polyhedral feasible set. -/
theorem vGNESet_eq_singleton_projPolyhedron (hC : coupledFeasibleSet localSets A b = polyhedron G h)
    (hne : (polyhedron G h).Nonempty) (y : TariffSpace T) : vGNESet localSets r p W A b y =
      {paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) y} := by
  ext xStar; rw [mem_vGNESet_iff, mem_singleton_iff]
  exact isFollowerVGNE_iff_eq_paramResponse hC hne
/-- Existence and uniqueness of the followers' `v`-GNE on a nonempty polyhedral feasible set. -/
theorem existsUnique_isFollowerVGNE (hC : coupledFeasibleSet localSets A b = polyhedron G h)
    (hne : (polyhedron G h).Nonempty) (y : TariffSpace T) :
    ∃! xStar : ProfileSpace N m T, IsFollowerVGNE localSets r p W A b y xStar :=
  ⟨paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) y,
    (isFollowerVGNE_iff_eq_paramResponse hC hne).mpr rfl,
    fun _ hx ↦ (isFollowerVGNE_iff_eq_paramResponse hC hne).mp hx⟩
end Lemma1

section Erratum1Counterexample
private abbrev erratum1M : Fin 1 → ℕ := fun _ ↦ 1
private abbrev erratum1QLoc : Fin 1 → ℕ := fun _ ↦ 2
private def erratum1GLoc :
    ∀ i : Fin 1, Matrix (Fin (erratum1QLoc i)) (Fin (erratum1M i) × Fin 1) ℝ :=
  fun _ r _ ↦ if r = 0 then 1 else -1
private def erratum1HLoc : ∀ i : Fin 1, Fin (erratum1QLoc i) → ℝ := fun _ _ ↦ 10
private def erratum1LocalSets : ∀ i : Fin 1, Set (AgentSpace (erratum1M i) 1) :=
  fun i ↦ polyhedron (erratum1GLoc i) (erratum1HLoc i)
private def erratum1A : ∀ i : Fin 1, Matrix (Fin 1) (Fin (erratum1M i) × Fin 1) ℝ := fun _ _ _ ↦ 1
private def erratum1W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
private def erratum1R : ∀ i : Fin 1, AgentSpace (erratum1M i) 1 := fun _ ↦ 0
private def erratum1B : TariffSpace 1 := WithLp.toLp 2 (fun _ ↦ 10)
private def erratum1P : TariffSpace 1 := WithLp.toLp 2 (fun _ ↦ 2)
private def erratum1Y : TariffSpace 1 := 0
private def erratum1ConstProfile (v : ℝ) : ProfileSpace 1 erratum1M 1 := WithLp.toLp 2 (fun _ ↦ v)

private lemma erratum1_mem_coupledFeasibleSet_iff (x : ProfileSpace 1 erratum1M 1) :
    x ∈ coupledFeasibleSet erratum1LocalSets erratum1A erratum1B ↔
      -10 ≤ x ⟨0, (0, 0)⟩ ∧ x ⟨0, (0, 0)⟩ ≤ 10 := by
  rw [mem_coupledFeasibleSet_iff]
  refine ⟨fun ⟨hloc, _⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ⟨fun i ↦ ?_, fun t ↦ ?_⟩⟩
  · have h0 := hloc 0; rw [erratum1LocalSets, mem_polyhedron_iff] at h0
    have hr0 : x ⟨0, (0, 0)⟩ ≤ 10 := by
      simpa [erratum1GLoc, erratum1HLoc, mulVec, dotProduct, Fintype.sum_prod_type] using h0 0
    have hr1 : -x ⟨0, (0, 0)⟩ ≤ 10 := by
      simpa [erratum1GLoc, erratum1HLoc, mulVec, dotProduct, Fintype.sum_prod_type] using h0 1
    exact ⟨by linarith, hr0⟩
  · fin_cases i; rw [erratum1LocalSets, mem_polyhedron_iff]; intro r
    fin_cases r <;>
      simp [erratum1GLoc, erratum1HLoc, mulVec, dotProduct, Fintype.sum_prod_type] <;> linarith
  · fin_cases t; rw [eucLin_stackedOfftakeMatrix]
    simpa [erratum1A, erratum1B, eucLin_apply, mulVec, dotProduct, Fintype.sum_prod_type] using hhi

/-- Concrete counterexample on genuine Section II carriers (`N = 1`, `T = 1`, `m = fun _ ↦ 1`,
compact nonempty-interior polyhedron `[-10, 10]`, `b = 10`, `W = 1`, `A = 1`, `r = 0`, `p = 2`,
`y = 0`): `vGNESet` equals `{-1}`, whereas projecting with the unscaled shift `thetaBVecPaper`
evaluates to `-2` and lies outside `vGNESet`. -/
theorem erratum1_lemma1_thetaB_counterexample :
    ∃ (m q_loc : Fin 1 → ℕ)
      (G_loc : ∀ i : Fin 1, Matrix (Fin (q_loc i)) (Fin (m i) × Fin 1) ℝ)
      (h_loc : ∀ i : Fin 1, Fin (q_loc i) → ℝ)
      (r : ∀ i : Fin 1, AgentSpace (m i) 1) (p b y : TariffSpace 1)
      (W : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (A : ∀ i : Fin 1, Matrix (Fin 1) (Fin (m i) × Fin 1) ℝ)
      (hne : (polyhedron (combinedConstraintMatrix G_loc A)
        (combinedConstraintRHS h_loc b)).Nonempty),
      IsCompact (polyhedron (combinedConstraintMatrix G_loc A) (combinedConstraintRHS h_loc b)) ∧
      (interior (polyhedron (combinedConstraintMatrix G_loc A)
        (combinedConstraintRHS h_loc b))).Nonempty ∧
      vGNESet (fun i ↦ polyhedron (G_loc i) (h_loc i)) r p W A b y =
        {WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))} ∧
      projPolyhedron (combinedConstraintMatrix G_loc A) (combinedConstraintRHS h_loc b) hne
          (eucLin (thetaAMatrix W A) y - thetaBVecPaper r p W A) =
        WithLp.toLp 2 (fun _ ↦ (-2 : ℝ)) ∧
      projPolyhedron (combinedConstraintMatrix G_loc A) (combinedConstraintRHS h_loc b) hne
          (eucLin (thetaAMatrix W A) y - thetaBVecPaper r p W A) ∉
        vGNESet (fun i ↦ polyhedron (G_loc i) (h_loc i)) r p W A b y := by
  let G := combinedConstraintMatrix erratum1GLoc erratum1A
  let h := combinedConstraintRHS erratum1HLoc erratum1B
  have hC : coupledFeasibleSet erratum1LocalSets erratum1A erratum1B = polyhedron G h :=
    coupledFeasibleSet_eq_polyhedron erratum1GLoc erratum1HLoc erratum1A erratum1B
  have hmem_iff (x : ProfileSpace 1 erratum1M 1) :
      x ∈ polyhedron G h ↔ -10 ≤ x ⟨0, (0, 0)⟩ ∧ x ⟨0, (0, 0)⟩ ≤ 10 := by
    rw [← hC, erratum1_mem_coupledFeasibleSet_iff]
  have hne : (polyhedron G h).Nonempty := ⟨0, by rw [hmem_iff]; norm_num⟩
  have hbd : Bornology.IsBounded (polyhedron G h) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ProfileSpace 1 erratum1M 1)]
    refine ⟨10, fun x hx ↦ ?_⟩; rw [Metric.mem_closedBall, dist_zero_right]
    have hx' := (hmem_iff x).mp hx
    refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; nlinarith
  have hcomp : IsCompact (polyhedron G h) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron G h, hbd⟩
  have hint : (interior (polyhedron G h)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ProfileSpace 1 erratum1M 1)
      (by norm_num : (0 : ℝ) < 5)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq : |x ⟨0, (0, 0)⟩| ^ 2 ≤ 5 ^ 2 := by
      have hle : |x ⟨0, (0, 0)⟩| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
        simp [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
      nlinarith [norm_nonneg x]
    have hcoord := abs_le.mp (abs_le_of_sq_le_sq' hsq (by norm_num)).2
    rw [hmem_iff]; exact ⟨by linarith, by linarith⟩
  have htrue_eval : eucLin (thetaAMatrix erratum1W erratum1A) erratum1Y -
      thetaBVec erratum1R erratum1P erratum1W erratum1A = erratum1ConstProfile (-1) := by
    ext ⟨i, ⟨a, t⟩⟩; fin_cases i; fin_cases a; fin_cases t
    simp [erratum1Y, erratum1R, erratum1P, erratum1W, erratum1A, erratum1ConstProfile,
      thetaBVec, eucLin_apply, mulVec, dotProduct]
  have hpaper_eval : eucLin (thetaAMatrix erratum1W erratum1A) erratum1Y -
      thetaBVecPaper erratum1R erratum1P erratum1W erratum1A = erratum1ConstProfile (-2) := by
    ext ⟨i, ⟨a, t⟩⟩; fin_cases i; fin_cases a; fin_cases t
    simp [erratum1Y, erratum1R, erratum1P, erratum1W, erratum1A, erratum1ConstProfile,
      thetaBVecPaper, eucLin_apply, mulVec, dotProduct]
  have hm1_mem : erratum1ConstProfile (-1) ∈ polyhedron G h := by
    rw [hmem_iff, erratum1ConstProfile]; norm_num
  have hm2_mem : erratum1ConstProfile (-2) ∈ polyhedron G h := by
    rw [hmem_iff, erratum1ConstProfile]; norm_num
  have hvgne_eq : vGNESet erratum1LocalSets erratum1R erratum1P erratum1W erratum1A erratum1B
      erratum1Y = {erratum1ConstProfile (-1)} := by
    rw [vGNESet_eq_singleton_projPolyhedron hC hne, paramResponse_def, htrue_eval,
      projPolyhedron_eq_self hne hm1_mem]
  have hproj_paper : projPolyhedron G h hne
      (eucLin (thetaAMatrix erratum1W erratum1A) erratum1Y -
        thetaBVecPaper erratum1R erratum1P erratum1W erratum1A) = erratum1ConstProfile (-2) := by
    rw [hpaper_eval, projPolyhedron_eq_self hne hm2_mem]
  have hneq : erratum1ConstProfile (-2) ≠ erratum1ConstProfile (-1) := fun heq ↦ by
    have hval := congrFun (congrArg WithLp.ofLp heq) ⟨0, (0, 0)⟩
    norm_num [erratum1ConstProfile] at hval
  refine ⟨erratum1M, erratum1QLoc, erratum1GLoc, erratum1HLoc, erratum1R, erratum1P, erratum1B,
    erratum1Y, erratum1W, erratum1A, hne, hcomp, hint, hvgne_eq, hproj_paper, ?_⟩
  change projPolyhedron G h hne _ ∉ vGNESet erratum1LocalSets _ _ _ _ _ _
  rw [hproj_paper, hvgne_eq, mem_singleton_iff]; exact hneq
end Erratum1Counterexample

/-! ### Part 4: Stackelberg Bilevel Formulation, Nonsmooth Reduction, and Clarke Stationarity -/

section LeaderObjectives
variable {T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Upper-level DSO objective
$J_0(y, x) = -\langle y, \Lambda A x \rangle + \mu (\langle \mathbf{1}_T, y \rangle - \bar{y})^2
+ \lambda \|y\|^2$. -/
@[nolint defsWithUnderscore]
noncomputable def leaderObj (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (y : TariffSpace T) (x : EuclideanSpace ℝ ι) : ℝ :=
  -⟪y, eucLin (Λ * A) x⟫ + μ * (⟪onesVec T, y⟫ - yBar) ^ 2 + lam * ‖y‖ ^ 2
/-- Definitional unfolding of `leaderObj`. -/
theorem leaderObj_def (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (y : TariffSpace T) (x : EuclideanSpace ℝ ι) : leaderObj A Λ μ lam yBar y x =
      -⟪y, eucLin (Λ * A) x⟫ + μ * (⟪onesVec T, y⟫ - yBar) ^ 2 + lam * ‖y‖ ^ 2 := by rfl
/-- Exact linearity of differences of `leaderObj` in `x` for fixed tariff `y`. -/
theorem leaderObj_sub_right (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (y : TariffSpace T) (x₁ x₂ : EuclideanSpace ℝ ι) :
    leaderObj A Λ μ lam yBar y x₁ - leaderObj A Λ μ lam yBar y x₂ =
      -⟪y, eucLin (Λ * A) (x₁ - x₂)⟫ := by
  rw [leaderObj_def, leaderObj_def, map_sub, inner_sub_right]; ring
/-- Lipschitz continuity of `x ↦ leaderObj A Λ μ lam yBar y x` for any fixed tariff `y`. -/
theorem lipschitzWith_leaderObj_right (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ)
    (μ lam yBar : ℝ) (y : TariffSpace T) :
    LipschitzWith (‖y‖₊ * ‖eucLin (Λ * A)‖₊) (leaderObj A Λ μ lam yBar y) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, leaderObj_sub_right, abs_neg, NNReal.coe_mul, coe_nnNorm,
    coe_nnNorm]
  calc |⟪y, eucLin (Λ * A) (x₁ - x₂)⟫|
      ≤ ‖y‖ * (‖eucLin (Λ * A)‖ * ‖x₁ - x₂‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((eucLin (Λ * A)).le_opNorm _) (norm_nonneg y))
    _ = ‖y‖ * ‖eucLin (Λ * A)‖ * ‖x₁ - x₂‖ := (mul_assoc _ _ _).symm
end LeaderObjectives

/-- Single-level nonsmooth Stackelberg objective $J_0(y) = J_0(y, x^*(y; \Theta_A, \Theta_b))$. -/
@[nolint defsWithUnderscore]
noncomputable def reducedLeaderObj {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (hne : (polyhedron G h).Nonempty)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (y : TariffSpace T) : ℝ := leaderObj A Λ μ lam yBar y (paramResponse G h hne Θ_A Θ_b y)
/-- Definitional unfolding of `reducedLeaderObj`. -/
theorem reducedLeaderObj_def {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (hne : (polyhedron G h).Nonempty)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y : TariffSpace T) :
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y =
      leaderObj A Λ μ lam yBar y (paramResponse G h hne Θ_A Θ_b y) := by rfl

section BilevelEquivalence
variable {N T : ℕ} {m : Fin N → ℕ}
/-- Bilevel Stackelberg equilibrium `(yStar, xStar)` minimizing `leaderObj` over `x ∈ vGNESet`. -/
@[nolint defsWithUnderscore]
def IsBilevelStackelbergEq (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (b : TariffSpace T) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (yStar : TariffSpace T) (xStar : ProfileSpace N m T) : Prop :=
  xStar ∈ vGNESet localSets r p W A b yStar ∧
    ∀ (y : TariffSpace T), ∀ x ∈ vGNESet localSets r p W A b y,
      leaderObj (stackedOfftakeMatrix A) Λ μ lam yBar yStar xStar ≤
        leaderObj (stackedOfftakeMatrix A) Λ μ lam yBar y x
/-- Definitional unfolding of `IsBilevelStackelbergEq`. -/
theorem isBilevelStackelbergEq_def (localSets : ∀ i : Fin N, Set (AgentSpace (m i) T))
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (b : TariffSpace T) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (yStar : TariffSpace T) (xStar : ProfileSpace N m T) :
    IsBilevelStackelbergEq localSets r p W A b Λ μ lam yBar yStar xStar =
      (xStar ∈ vGNESet localSets r p W A b yStar ∧
        ∀ (y : TariffSpace T), ∀ x ∈ vGNESet localSets r p W A b y,
          leaderObj (stackedOfftakeMatrix A) Λ μ lam yBar yStar xStar ≤
            leaderObj (stackedOfftakeMatrix A) Λ μ lam yBar y x) := by rfl
/-- Logical characterization of `IsBilevelStackelbergEq`. -/
@[simp, grind =] theorem isBilevelStackelbergEq_iff
    {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
    {r : ∀ i : Fin N, AgentSpace (m i) T} {p : TariffSpace T}
    {W : Fin N → Matrix (Fin T) (Fin T) ℝ}
    {A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ}
    {b : TariffSpace T} {Λ : Matrix (Fin T) (Fin T) ℝ} {μ lam yBar : ℝ}
    {yStar : TariffSpace T} {xStar : ProfileSpace N m T} :
    IsBilevelStackelbergEq localSets r p W A b Λ μ lam yBar yStar xStar ↔
      xStar ∈ vGNESet localSets r p W A b yStar ∧
        ∀ (y : TariffSpace T), ∀ x ∈ vGNESet localSets r p W A b y,
          leaderObj (stackedOfftakeMatrix A) Λ μ lam yBar yStar xStar ≤
            leaderObj (stackedOfftakeMatrix A) Λ μ lam yBar y x := by rfl
end BilevelEquivalence

/-- Global Stackelberg equilibrium tariff `yStar` minimizing `reducedLeaderObj`. -/
@[nolint defsWithUnderscore] def IsStackelbergEq {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (hne : (polyhedron G h).Nonempty)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (yStar : TariffSpace T) : Prop :=
  ∀ y : TariffSpace T, reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yStar ≤
    reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y
/-- Definitional unfolding of `IsStackelbergEq`. -/
theorem isStackelbergEq_def {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ) (hne : (polyhedron G h).Nonempty)
    (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ)
    (yStar : TariffSpace T) : IsStackelbergEq G h hne Θ_A Θ_b A Λ μ lam yBar yStar =
      (∀ y : TariffSpace T, reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yStar ≤
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y) := by rfl
/-- Logical characterization of `IsStackelbergEq`. -/
@[simp, grind =] theorem isStackelbergEq_iff {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ} {hne : (polyhedron G h).Nonempty}
    {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    {A : Matrix (Fin T) ι ℝ} {Λ : Matrix (Fin T) (Fin T) ℝ} {μ lam yBar : ℝ}
    {yStar : TariffSpace T} : IsStackelbergEq G h hne Θ_A Θ_b A Λ μ lam yBar yStar ↔
      ∀ y : TariffSpace T, reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar yStar ≤
        reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y := by rfl

/-- Exact equivalence between bilevel Stackelberg equilibria `(yStar, xStar)` and reduced
nonsmooth Stackelberg equilibria `yStar` on a nonempty polyhedral coupled feasible set. -/
theorem isBilevelStackelbergEq_iff_isStackelbergEq {N T q : ℕ} {m : Fin N → ℕ}
    {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
    {r : ∀ i : Fin N, AgentSpace (m i) T} {p : TariffSpace T}
    {W : Fin N → Matrix (Fin T) (Fin T) ℝ}
    {A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ}
    {b : TariffSpace T} {Λ : Matrix (Fin T) (Fin T) ℝ} {μ lam yBar : ℝ}
    {G : Matrix (Fin q) (JointIdx N m T) ℝ} {h : Fin q → ℝ}
    (hC : coupledFeasibleSet localSets A b = polyhedron G h) (hne : (polyhedron G h).Nonempty)
    {yStar : TariffSpace T} {xStar : ProfileSpace N m T} :
    IsBilevelStackelbergEq localSets r p W A b Λ μ lam yBar yStar xStar ↔
      xStar = paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) yStar ∧
        IsStackelbergEq G h hne (thetaAMatrix W A) (thetaBVec r p W A)
          (stackedOfftakeMatrix A) Λ μ lam yBar yStar := by
  rw [isBilevelStackelbergEq_iff, isStackelbergEq_iff]
  simp only [vGNESet_eq_singleton_projPolyhedron hC hne, mem_singleton_iff, forall_eq,
    reducedLeaderObj_def]
  exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, fun y ↦ hx ▸ hle y⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, fun y ↦ hx.symm ▸ hle y⟩⟩

/-- Clarke stationarity $0 \in \partial_C f(y)$ of a tariff objective `f : TariffSpace T → ℝ`. -/
@[nolint defsWithUnderscore]
def IsClarkeStationary {T : ℕ} (f : TariffSpace T → ℝ) (y : TariffSpace T) : Prop :=
  (0 : TariffSpace T) ∈ NonsmoothOptimization.clarkeGradSet f y
/-- Definitional unfolding of `IsClarkeStationary`. -/
theorem isClarkeStationary_def {T : ℕ} (f : TariffSpace T → ℝ) (y : TariffSpace T) :
    IsClarkeStationary f y = ((0 : TariffSpace T) ∈ NonsmoothOptimization.clarkeGradSet f y) :=
  by rfl
/-- Logical characterization of `IsClarkeStationary`. -/
@[simp, grind =] theorem isClarkeStationary_iff {T : ℕ} {f : TariffSpace T → ℝ}
    {y : TariffSpace T} :
    IsClarkeStationary f y ↔ (0 : TariffSpace T) ∈ NonsmoothOptimization.clarkeGradSet f y :=
  Iff.rfl
/-- Exact Clarke stationarity is equivalent to `(0, 0)`-approximate Clarke stationarity. -/
theorem isClarkeStationary_iff_isApproxClarkeStationary_zero {T : ℕ} {f : TariffSpace T → ℝ}
    {y : TariffSpace T} :
    IsClarkeStationary f y ↔ NonsmoothOptimization.IsApproxClarkeStationary f 0 0 y := by
  rw [isClarkeStationary_iff, NonsmoothOptimization.isApproxClarkeStationary_iff]; simp
/-- Clarke Fermat rule on `TariffSpace T`: every local minimizer satisfies `IsClarkeStationary`. -/
theorem isClarkeStationary_of_isLocalMin {T : ℕ} {f : TariffSpace T → ℝ} {y : TariffSpace T}
    (hmin : IsLocalMin f y) : IsClarkeStationary f y := by
  rw [isClarkeStationary_iff, NonsmoothOptimization.mem_clarkeGradSet_iff, map_zero]
  exact VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMin hmin

section ReducedAnalysis
variable {q T : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Explicit Lipschitz modulus of `reducedLeaderObj` on `Metric.closedBall 0 R`. -/
@[nolint defsWithUnderscore]
noncomputable def reducedLeaderLipConst (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar R : ℝ) : ℝ≥0 :=
  let Rnn : ℝ≥0 := Real.toNNReal R
  Rnn * ‖eucLin (Λ * A)‖₊ * ‖eucLin Θ_A‖₊ +
    ‖eucLin (Λ * A)‖₊ * (‖paramResponse G h hne Θ_A Θ_b 0‖₊ + ‖eucLin Θ_A‖₊ * Rnn) +
    2 * ‖μ‖₊ * (‖onesVec T‖₊ * Rnn + ‖yBar‖₊) * ‖onesVec T‖₊ + 2 * ‖lam‖₊ * Rnn

/-- Local Lipschitz continuity of `reducedLeaderObj` on every closed ball `Metric.closedBall 0 R`.
-/
theorem lipschitzOnWith_reducedLeaderObj_closedBall (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar R : ℝ) :
    LipschitzOnWith (reducedLeaderLipConst G h hne Θ_A Θ_b A Λ μ lam yBar R)
      (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hy₁ hy₂
  have hR : 0 ≤ R := (norm_nonneg y₁).trans hy₁
  have hRcoe : (Real.toNNReal R : ℝ) = R := Real.coe_toNNReal R hR
  set x₀ := paramResponse G h hne Θ_A Θ_b 0
  set x₁ := paramResponse G h hne Θ_A Θ_b y₁
  set x₂ := paramResponse G h hne Θ_A Θ_b y₂
  have hx12 : ‖x₁ - x₂‖ ≤ ‖eucLin Θ_A‖ * ‖y₁ - y₂‖ := by
    simpa [dist_eq_norm] using (lipschitzWith_paramResponse G h hne Θ_A Θ_b).dist_le_mul y₁ y₂
  have hx20 : ‖x₂ - x₀‖ ≤ ‖eucLin Θ_A‖ * R := by
    have h0 := (lipschitzWith_paramResponse G h hne Θ_A Θ_b).dist_le_mul y₂ 0
    simp only [dist_eq_norm, sub_zero, coe_nnNorm] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left hy₂ (norm_nonneg _))
  have hx2 : ‖x₂‖ ≤ ‖x₀‖ + ‖eucLin Θ_A‖ * R := by
    linarith [show ‖x₂‖ ≤ ‖x₀‖ + ‖x₂ - x₀‖ by simpa [add_sub_cancel] using norm_add_le x₀ (x₂ - x₀)]
  let d₁ := (-⟪y₁, eucLin (Λ * A) x₁⟫) - (-⟪y₂, eucLin (Λ * A) x₂⟫)
  let d₂ := μ * (⟪onesVec T, y₁⟫ - yBar) ^ 2 - μ * (⟪onesVec T, y₂⟫ - yBar) ^ 2
  let d₃ := lam * ‖y₁‖ ^ 2 - lam * ‖y₂‖ ^ 2
  have hterm1 : |d₁| ≤ (R * ‖eucLin (Λ * A)‖ * ‖eucLin Θ_A‖ +
      ‖eucLin (Λ * A)‖ * (‖x₀‖ + ‖eucLin Θ_A‖ * R)) * ‖y₁ - y₂‖ := by
    have hsplit : d₁ = -⟪y₁, eucLin (Λ * A) (x₁ - x₂)⟫ + -⟪y₁ - y₂, eucLin (Λ * A) x₂⟫ := by
      dsimp [d₁]; rw [map_sub, inner_sub_right, inner_sub_left]; ring
    have hb1 : |⟪y₁, eucLin (Λ * A) (x₁ - x₂)⟫| ≤
        R * (‖eucLin (Λ * A)‖ * (‖eucLin Θ_A‖ * ‖y₁ - y₂‖)) :=
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hy₁ ((eucLin (Λ * A)).le_opNorm _) (norm_nonneg _) hR)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx12 (norm_nonneg _)) hR)
    have hb2 : |⟪y₁ - y₂, eucLin (Λ * A) x₂⟫| ≤
        ‖y₁ - y₂‖ * (‖eucLin (Λ * A)‖ * (‖x₀‖ + ‖eucLin Θ_A‖ * R)) :=
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((eucLin (Λ * A)).le_opNorm _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 (norm_nonneg _)) (norm_nonneg _))
    have habs := abs_add_le (-⟪y₁, eucLin (Λ * A) (x₁ - x₂)⟫) (-⟪y₁ - y₂, eucLin (Λ * A) x₂⟫)
    rw [← hsplit, abs_neg, abs_neg] at habs; nlinarith
  have hterm2 : |d₂| ≤ 2 * |μ| * (‖onesVec T‖ * R + |yBar|) * ‖onesVec T‖ * ‖y₁ - y₂‖ := by
    have hfac : d₂ =
        μ * ((⟪onesVec T, y₁⟫ - yBar) + (⟪onesVec T, y₂⟫ - yBar)) * ⟪onesVec T, y₁ - y₂⟫ := by
      dsimp [d₂]; rw [inner_sub_right]; ring
    have hsum_le : |(⟪onesVec T, y₁⟫ - yBar) + (⟪onesVec T, y₂⟫ - yBar)| ≤
        2 * (‖onesVec T‖ * R + |yBar|) := by
      have ha1 := (abs_sub (⟪onesVec T, y₁⟫) yBar).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy₁ (norm_nonneg _))) le_rfl)
      have ha2 := (abs_sub (⟪onesVec T, y₂⟫) yBar).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy₂ (norm_nonneg _))) le_rfl)
      linarith [abs_add_le (⟪onesVec T, y₁⟫ - yBar) (⟪onesVec T, y₂⟫ - yBar)]
    rw [hfac, abs_mul, abs_mul]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg μ))
      (abs_real_inner_le_norm (onesVec T) (y₁ - y₂)) (abs_nonneg _) (by positivity)
    linarith [show |μ| * (2 * (‖onesVec T‖ * R + |yBar|)) * (‖onesVec T‖ * ‖y₁ - y₂‖) =
      2 * |μ| * (‖onesVec T‖ * R + |yBar|) * ‖onesVec T‖ * ‖y₁ - y₂‖ by ring]
  have hterm3 : |d₃| ≤ 2 * |lam| * R * ‖y₁ - y₂‖ := by
    rw [show d₃ = lam * (‖y₁‖ + ‖y₂‖) * (‖y₁‖ - ‖y₂‖) by dsimp [d₃]; ring, abs_mul, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg y₁) (norm_nonneg y₂))]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : ‖y₁‖ + ‖y₂‖ ≤ 2 * R)
      (abs_nonneg lam)) (abs_norm_sub_norm_le y₁ y₂) (abs_nonneg _) (by positivity)
    linarith [show |lam| * (2 * R) * ‖y₁ - y₂‖ = 2 * |lam| * R * ‖y₁ - y₂‖ by ring]
  rw [Real.dist_eq, dist_eq_norm, reducedLeaderObj_def, reducedLeaderObj_def, leaderObj_def,
    leaderObj_def, show (-⟪y₁, eucLin (Λ * A) x₁⟫ + μ * (⟪onesVec T, y₁⟫ - yBar) ^ 2 +
      lam * ‖y₁‖ ^ 2) - (-⟪y₂, eucLin (Λ * A) x₂⟫ + μ * (⟪onesVec T, y₂⟫ - yBar) ^ 2 +
      lam * ‖y₂‖ ^ 2) = d₁ + d₂ + d₃ by dsimp [d₁, d₂, d₃]; ring]
  simp only [reducedLeaderLipConst, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, hRcoe,
    coe_nnNorm, Real.norm_eq_abs]
  linarith [abs_add_le (d₁ + d₂) d₃, abs_add_le d₁ d₂]

/-- Pointwise local Lipschitz continuity of `reducedLeaderObj` at every tariff `y`. -/
theorem isLocallyLipschitzAt_reducedLeaderObj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) (y : TariffSpace T) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) y := by
  let R := ‖y‖ + 1
  refine ⟨(reducedLeaderLipConst G h hne Θ_A Θ_b A Λ μ lam yBar R : ℝ),
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨Metric.closedBall 0 R, ?_,
        lipschitzOnWith_reducedLeaderObj_closedBall G h hne Θ_A Θ_b A Λ μ lam yBar R⟩⟩
  exact Filter.mem_of_superset (Metric.ball_mem_nhds y zero_lt_one) fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz; rw [Metric.mem_closedBall, dist_zero_right]
    linarith [show ‖z‖ ≤ ‖y‖ + ‖z - y‖ by simpa [add_sub_cancel] using norm_add_le y (z - y)]

/-- Continuity of `reducedLeaderObj` on `TariffSpace T`. -/
theorem continuous_reducedLeaderObj (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) (μ lam yBar : ℝ) :
    Continuous (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) :=
  continuous_iff_continuousAt.mpr fun y ↦
    (isLocallyLipschitzAt_reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y).continuousAt

/-- Quadratic lower bound `lam * ‖y‖ ^ 2 - C * ‖y‖ ≤ reducedLeaderObj ... y` when `0 ≤ μ` and
`polyhedron G h` is bounded. -/
theorem exists_quadratic_lower_bound_reducedLeaderObj {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (lam yBar : ℝ) (hbd : Bornology.IsBounded (polyhedron G h)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : TariffSpace T,
      lam * ‖y‖ ^ 2 - C * ‖y‖ ≤ reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar y := by
  obtain ⟨M, hM_sub⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ ι)).mp hbd
  have hM0 : 0 ≤ M := by
    rcases hne with ⟨x₀, hx₀⟩
    exact (norm_nonneg x₀).trans (by simpa [Metric.mem_closedBall] using hM_sub hx₀)
  refine ⟨‖eucLin (Λ * A)‖ * M, mul_nonneg (norm_nonneg _) hM0, fun y ↦ ?_⟩
  rw [reducedLeaderObj_def, leaderObj_def]
  have hx_norm : ‖paramResponse G h hne Θ_A Θ_b y‖ ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hM_sub (paramResponse_mem G h hne Θ_A Θ_b y)
  have hbilin : ⟪y, eucLin (Λ * A) (paramResponse G h hne Θ_A Θ_b y)⟫ ≤
      (‖eucLin (Λ * A)‖ * M) * ‖y‖ := by
    calc ⟪y, eucLin (Λ * A) (paramResponse G h hne Θ_A Θ_b y)⟫
        ≤ ‖y‖ * (‖eucLin (Λ * A)‖ * ‖paramResponse G h hne Θ_A Θ_b y‖) :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((eucLin (Λ * A)).le_opNorm _) (norm_nonneg y))
      _ ≤ ‖y‖ * (‖eucLin (Λ * A)‖ * M) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)) (norm_nonneg y)
      _ = (‖eucLin (Λ * A)‖ * M) * ‖y‖ := mul_comm _ _
  linarith [mul_nonneg hμ (sq_nonneg (⟪onesVec T, y⟫ - yBar))]

private lemma lt_of_norm_gt_threshold {C lam K t : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K)
    (ht : max 1 ((C + K + 1) / lam) < t) : K < lam * t ^ 2 - C * t := by
  have h1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hlamt : C + K + 1 < t * lam := (div_lt_iff₀ hlam).mp (lt_of_le_of_lt (le_max_right _ _) ht)
  have hprod := mul_le_mul_of_nonneg_left h1.le (by linarith [mul_comm t lam] : 0 ≤ lam * t - C)
  linarith [mul_comm t lam, show (lam * t - C) * t = lam * t ^ 2 - C * t by ring]

/-- Coercivity of `reducedLeaderObj` along `Bornology.cobounded` when `0 ≤ μ`, `0 < lam`, and
`polyhedron G h` is bounded. -/
theorem tendsto_reducedLeaderObj_cobounded_atTop {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hlam : 0 < lam) (yBar : ℝ) (hbd : Bornology.IsBounded (polyhedron G h)) :
    Tendsto (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar)
      (Bornology.cobounded (TariffSpace T)) atTop := by
  obtain ⟨C, _, hlow⟩ :=
    exists_quadratic_lower_bound_reducedLeaderObj hne Θ_A Θ_b A Λ hμ lam yBar hbd
  rw [Filter.tendsto_atTop]; intro B
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop
    (max 1 ((C + max B 0 + 1) / lam))] with y hy
  linarith [le_max_left B 0, hlow y, lt_of_norm_gt_threshold hlam (le_max_right B 0) hy]

/-- Global existence of a Stackelberg equilibrium tariff `yStar` minimizing `reducedLeaderObj`
whenever `0 ≤ μ`, `0 < lam`, and `polyhedron G h` is bounded. -/
theorem exists_isStackelbergEq (G : Matrix (Fin q) ι ℝ) (h : Fin q → ℝ)
    (hne : (polyhedron G h).Nonempty) (Θ_A : Matrix ι (Fin T) ℝ) (Θ_b : EuclideanSpace ℝ ι)
    (A : Matrix (Fin T) ι ℝ) (Λ : Matrix (Fin T) (Fin T) ℝ) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hlam : 0 < lam) (yBar : ℝ) (hbd : Bornology.IsBounded (polyhedron G h)) :
    ∃ yStar : TariffSpace T, IsStackelbergEq G h hne Θ_A Θ_b A Λ μ lam yBar yStar := by
  set f := reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar
  obtain ⟨C, _, hlow⟩ :=
    exists_quadratic_lower_bound_reducedLeaderObj hne Θ_A Θ_b A Λ hμ lam yBar hbd
  let R : ℝ := max 1 ((C + |f 0| + 1) / lam)
  have h0_mem : (0 : TariffSpace T) ∈ Metric.closedBall 0 R := by
    simpa [Metric.mem_closedBall] using (zero_le_one.trans (le_max_left _ _) : 0 ≤ R)
  obtain ⟨yStar, _, hmin⟩ := (isCompact_closedBall (0 : TariffSpace T) R).exists_isMinOn
    ⟨0, h0_mem⟩ (continuous_reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar).continuousOn
  refine ⟨yStar, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall 0 R
  · exact hmin hy
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hgt : |f 0| < lam * ‖y‖ ^ 2 - C * ‖y‖ :=
      lt_of_norm_gt_threshold hlam (abs_nonneg (f 0)) hy
    have h0_ge : f yStar ≤ f 0 := hmin h0_mem
    have hlow_y : lam * ‖y‖ ^ 2 - C * ‖y‖ ≤ f y := hlow y
    linarith [le_abs_self (f 0)]

/-- Every local minimizer of `reducedLeaderObj` is a Clarke stationary tariff. -/
theorem isClarkeStationary_of_isLocalMin_reducedLeaderObj {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {hne : (polyhedron G h).Nonempty} {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    {A : Matrix (Fin T) ι ℝ} {Λ : Matrix (Fin T) (Fin T) ℝ} {μ lam yBar : ℝ}
    {yStar : TariffSpace T}
    (hmin : IsLocalMin (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) yStar) :
    IsClarkeStationary (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) yStar :=
  isClarkeStationary_of_isLocalMin hmin
/-- Every global Stackelberg equilibrium `IsStackelbergEq` is Clarke stationary for
`reducedLeaderObj`. -/
theorem isClarkeStationary_of_isStackelbergEq {G : Matrix (Fin q) ι ℝ} {h : Fin q → ℝ}
    {hne : (polyhedron G h).Nonempty} {Θ_A : Matrix ι (Fin T) ℝ} {Θ_b : EuclideanSpace ℝ ι}
    {A : Matrix (Fin T) ι ℝ} {Λ : Matrix (Fin T) (Fin T) ℝ} {μ lam yBar : ℝ}
    {yStar : TariffSpace T} (hse : IsStackelbergEq G h hne Θ_A Θ_b A Λ μ lam yBar yStar) :
    IsClarkeStationary (reducedLeaderObj G h hne Θ_A Θ_b A Λ μ lam yBar) yStar :=
  isClarkeStationary_of_isLocalMin_reducedLeaderObj (Filter.Eventually.of_forall hse)
end ReducedAnalysis

/-- Global existence of a bilevel Stackelberg equilibrium pair `(yStar, xStar)` when the coupled
feasible set equals a nonempty bounded polyhedron, `0 ≤ μ`, and `0 < lam`. -/
theorem exists_isBilevelStackelbergEq {N T q : ℕ} {m : Fin N → ℕ}
    {localSets : ∀ i : Fin N, Set (AgentSpace (m i) T)}
    (r : ∀ i : Fin N, AgentSpace (m i) T) (p : TariffSpace T)
    (W : Fin N → Matrix (Fin T) (Fin T) ℝ)
    (A : ∀ i : Fin N, Matrix (Fin T) (Fin (m i) × Fin T) ℝ)
    (b : TariffSpace T) (Λ : Matrix (Fin T) (Fin T) ℝ) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hlam : 0 < lam) (yBar : ℝ) {G : Matrix (Fin q) (JointIdx N m T) ℝ} {h : Fin q → ℝ}
    (hC : coupledFeasibleSet localSets A b = polyhedron G h) (hne : (polyhedron G h).Nonempty)
    (hbd : Bornology.IsBounded (polyhedron G h)) :
    ∃ (yStar : TariffSpace T) (xStar : ProfileSpace N m T),
      IsBilevelStackelbergEq localSets r p W A b Λ μ lam yBar yStar xStar := by
  obtain ⟨yStar, hyStar⟩ := exists_isStackelbergEq G h hne (thetaAMatrix W A)
    (thetaBVec r p W A) (stackedOfftakeMatrix A) Λ hμ hlam yBar hbd
  exact ⟨yStar, paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) yStar,
    (isBilevelStackelbergEq_iff_isStackelbergEq hC hne).mpr ⟨rfl, hyStar⟩⟩

end Papers.arxiv_2605_00588
