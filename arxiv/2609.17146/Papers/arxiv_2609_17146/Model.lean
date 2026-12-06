module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Stephane Durand, Fabio
   Fagnani, "Intervention problems in the Linear Threshold Model: a general formulation and new
   results", arXiv:2609.17146v1, https://arxiv.org/abs/2609.17146. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Linear Threshold Dynamics and Combinatorial Intervention Reformulation

This module formalizes the discrete-time Linear Threshold Model (LTM) over finite weighted
directed networks, external threshold-lowering interventions, and the equivalence between the
continuous least-cost intervention problem and a combinatorial optimization problem over agent
activation permutations.

Weighted interaction networks on `Fin n` are represented directly by square matrices
`W : Matrix (Fin n) (Fin n) ℝ` satisfying `Matrix.IsNonnegWeightMatrix W`, reusing
`Matrix.supportDigraph`, `Matrix.outWeight`, `Digraph.reverse`, and `SimpleGraph.adjMatrix`.

## Main declarations

- **Graph predicates and binary configurations**:
  - `undirectedCompletion`, `IsUnweightedMatrix`,
    `isUnweightedMatrix_adjMatrix`, `outWeight_adjMatrix`,
    `supportDigraph_adjMatrix`.
  - `IsBinaryConfig`,
    `tendsto_iff_eventually_eq_of_isBinaryConfig`.
- **Threshold maps, LTM dynamics, and successful interventions**:
  - `thresholdMap`, `ltmUnperturbedStep`,
    `IsEquilibrium`, `ltmStep`,
    `successfulInterventions`.
  - `monotone_trajectory_from_zero`,
    `iterate_ltmStep_zero_eq_of_ge`,
    `tendsto_iterate_ltmStep_zero`,
    `exists_limit_and_eq_of_ge_from_zero`,
    `successfulInterventions_eq_setOf_iterate_zero`,
    `isClosed_successfulInterventions`,
    `not_isCompact_successfulInterventions`,
    `exists_completeGraph_two_not_continuous_iterate_ltmStep_zero`,
    `successfulInterventions_nonempty`.
- **Intervention cost, target set specialization, and permutation reformulation**:
  - `interventionCost`, `leastActivationCost`,
    `targetSetCost`,
    `leastActivationCost_targetSetCost_eq`,
    `exists_completeGraph_three_targetSetCost_unit_missing_outWeight`.
  - `activatedWeight`, `minInterventionVec`,
    `posInterventionVec`, `permCost`,
    `optimalPerms`.
  - `posInterventionVec_mem_successfulInterventions`,
    `exists_perm_posInterventionVec_le_of_mem_successfulInterventions`,
    `isLeast_successfulInterventions_cost`,
    `leastActivationCost_eq_inf_permCost`,
    `mem_optimalPerms_iff_permCost_eq_leastActivationCost`.
- **Row-scaled linear cost reduction and unit-linear LCIS specialization**:
  - `rowScaleMatrix`, `permCost_linear_eq_rowScaleMatrix`,
    `leastActivationCost_linear_eq_rowScaleMatrix`,
    `lcisPermCost`, `lcisOptimalCost`,
    `lcisOptimalPerms`, `maxActivatedWeight`.

## Source correspondence

- `Mitter-arxiv.tex`:
  - Section 2 (lines 218–233): `undirectedCompletion`,
    `IsUnweightedMatrix`, `isUnweightedMatrix_adjMatrix`,
    `outWeight_adjMatrix`, `supportDigraph_adjMatrix`,
    `IsBinaryConfig`, `thresholdMap`,
    `ltmUnperturbedStep`,
    `IsEquilibrium`.
  - Section 2 (lines 238–257): `ltmStep`,
    `successfulInterventions`, and Proposition 2.1:
    `monotone_trajectory_from_zero`,
    `iterate_ltmStep_zero_eq_of_ge`,
    `tendsto_iterate_ltmStep_zero`,
    `exists_limit_and_eq_of_ge_from_zero`,
    `successfulInterventions_eq_setOf_iterate_zero`,
    `isClosed_successfulInterventions`,
    `not_isCompact_successfulInterventions`,
    `exists_completeGraph_two_not_continuous_iterate_ltmStep_zero`,
    `successfulInterventions_nonempty`.
  - Section 2 (lines 259–273): `interventionCost`,
    `leastActivationCost`,
    `targetSetCost`, `monotoneOn_targetSetCost`,
    `leastActivationCost_targetSetCost_eq`,
    `exists_completeGraph_three_targetSetCost_unit_missing_outWeight`.
  - Section 3 (lines 311–350): `activatedWeight`,
    `minInterventionVec`,
    `posInterventionVec`, `permCost`,
    `optimalPerms`, and Proposition 3.1 (including Eq. `(3.4)`):
    `posInterventionVec_mem_successfulInterventions`,
    `exists_perm_posInterventionVec_le_of_mem_successfulInterventions`,
    `isLeast_successfulInterventions_cost`,
    `leastActivationCost_eq_inf_permCost`,
    `mem_optimalPerms_iff_permCost_eq_leastActivationCost`.
  - Section 4 opening (lines 369–378):
    `rowScaleMatrix`, `permCost_linear_eq_rowScaleMatrix`,
    `leastActivationCost_linear_eq_rowScaleMatrix`,
    `lcisPermCost`, `lcisOptimalCost`,
    `lcisOptimalPerms`, `maxActivatedWeight`.

## Formalization Notes

- **Closedness vs. compactness of `ℋ` and discontinuity of `h ↦ F_h^n(0)` (line 265)**:
  Line 265 remarks that `h ↦ F_h^n(0)` is continuous and that `ℋ` is compact. Because
  `thresholdMap` is a step function, `h ↦ F_h^n(0)` is discontinuous even on `K_2`
  (`exists_completeGraph_two_not_continuous_iterate_ltmStep_zero`), and because `ℋ` is upward
  closed, `ℋ` is unbounded and hence non-compact whenever `n > 0`
  (`not_isCompact_successfulInterventions`).
  Nonetheless `ℋ` is closed and nonempty (`isClosed_successfulInterventions`,
  `successfulInterventions_nonempty`), and the minimum in `leastActivationCost` is still attained
  for every coordinatewise nondecreasing `C` (`isLeast_successfulInterventions_cost`).
- **Missing node out-weight factor in target set selection (line 269)**:
  Line 269 writes that for `C_i(x) = c_i 1_{x > 0}` one may restrict to `h_i ∈ {0, θ_i}`. On graphs
  with `w_i > 1`, `h_i = θ_i` does not cancel `θ_i w_i`: on `K_3` (`w_i = 2`) with `θ = 1`, no
  vector with `h_i ∈ {0, θ_i}` lies in `ℋ`
  (`exists_completeGraph_three_targetSetCost_unit_missing_outWeight`). The sharp discrete
  restriction is `h_i ∈ {0, θ_i w_i}` (`leastActivationCost_targetSetCost_eq`).
-/

public section

namespace Papers.arxiv_2609_17146

/-! ### Undirected completions, unweighted matrices, and binary configurations -/

section GraphAndBinary

/-- The undirected completion `D ⊔ D.reverse` of a directed graph `D`, placing an arc `(i, j)`
whenever `(i, j)` or `(j, i)` is an arc of `D`. -/
@[expose] def undirectedCompletion {V : Type*} (D : Digraph V) : Digraph V := D ⊔ D.reverse

/-- Definitional unfolding of `undirectedCompletion`. -/
theorem undirectedCompletion_def {V : Type*} (D : Digraph V) :
    undirectedCompletion D = D ⊔ D.reverse := rfl

/-- Adjacency in `undirectedCompletion D` holds iff `D.Adj i j` or `D.Adj j i`. -/
@[simp, grind =]
theorem undirectedCompletion_adj {V : Type*} (D : Digraph V) (i j : V) :
    (undirectedCompletion D).Adj i j ↔ D.Adj i j ∨ D.Adj j i := Iff.rfl

/-- The undirected completion of `D.reverse` coincides with that of `D`. -/
@[simp]
theorem undirectedCompletion_reverse {V : Type*} (D : Digraph V) :
    undirectedCompletion D.reverse = undirectedCompletion D := by
  ext i j
  simp [or_comm]

/-- A real weight matrix `W` is unweighted if every entry belongs to `{0, 1}`. -/
@[expose]
def IsUnweightedMatrix {V : Type*} (W : Matrix V V ℝ) : Prop :=
  ∀ i j, W i j = 0 ∨ W i j = 1

/-- Definitional unfolding of `IsUnweightedMatrix`. -/
theorem isUnweightedMatrix_def {V : Type*} (W : Matrix V V ℝ) :
    IsUnweightedMatrix W ↔ ∀ i j, W i j = 0 ∨ W i j = 1 := Iff.rfl

/-- Entrywise characterization of `IsUnweightedMatrix`. -/
@[grind =]
theorem isUnweightedMatrix_iff {V : Type*} {W : Matrix V V ℝ} :
    IsUnweightedMatrix W ↔ ∀ i j, W i j = 0 ∨ W i j = 1 := Iff.rfl

/-- Every `{0, 1}`-valued weight matrix is a nonnegative weight matrix. -/
theorem IsUnweightedMatrix.isNonnegWeightMatrix {V : Type*} {W : Matrix V V ℝ}
    (hW : IsUnweightedMatrix W) : W.IsNonnegWeightMatrix := by
  rw [Matrix.isNonnegWeightMatrix_iff]
  intro i j
  rcases hW i j with hij | hij <;> simp [hij]

/-- The real adjacency matrix of a simple graph is unweighted. -/
theorem isUnweightedMatrix_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsUnweightedMatrix (G.adjMatrix ℝ) :=
  (G.isAdjMatrix_adjMatrix ℝ).zero_or_one

/-- For a finite simple graph `G`, the weighted out-degree of vertex `i` in `G.adjMatrix ℝ`
equals the combinatorial degree `(G.degree i : ℝ)`. -/
@[simp]
theorem outWeight_adjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : (G.adjMatrix ℝ).outWeight i = (G.degree i : ℝ) := by
  rw [Matrix.outWeight_def]
  simp [SimpleGraph.adjMatrix_apply, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

/-- The support digraph of the real adjacency matrix `G.adjMatrix ℝ` is the bidirected digraph
`G.toDigraph`. -/
@[simp]
theorem supportDigraph_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).supportDigraph = G.toDigraph := by
  ext i j
  by_cases hij : G.Adj i j <;> simp [hij]

/-- A vector `x : Fin n → ℝ` is a binary configuration if every coordinate is `0` or `1`. -/
@[expose]
def IsBinaryConfig {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

/-- Definitional unfolding of `IsBinaryConfig`. -/
theorem isBinaryConfig_def {n : ℕ} (x : Fin n → ℝ) :
    IsBinaryConfig x ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

/-- Coordinatewise characterization of `IsBinaryConfig`. -/
@[grind =]
theorem isBinaryConfig_iff {n : ℕ} {x : Fin n → ℝ} :
    IsBinaryConfig x ↔ ∀ i, x i = 0 ∨ x i = 1 := Iff.rfl

/-- The all-zero vector is a binary configuration. -/
@[simp]
theorem isBinaryConfig_zero {n : ℕ} : IsBinaryConfig (0 : Fin n → ℝ) :=
  fun _ ↦ Or.inl rfl

/-- The all-one vector is a binary configuration. -/
@[simp]
theorem isBinaryConfig_one {n : ℕ} : IsBinaryConfig (1 : Fin n → ℝ) :=
  fun _ ↦ Or.inr rfl

/-- Every binary configuration is coordinatewise nonnegative. -/
theorem IsBinaryConfig.nonneg {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryConfig x) : 0 ≤ x := by
  intro i
  rcases hx i with hi | hi <;> simp [hi]

/-- Every binary configuration is coordinatewise bounded above by `1`. -/
theorem IsBinaryConfig.le_one {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryConfig x) : x ≤ 1 := by
  intro i
  rcases hx i with hi | hi <;> simp [hi]

/-- A family of binary configurations converges along a filter `F` to a binary configuration `l`
if and only if it is eventually equal to `l` along `F`. -/
theorem tendsto_iff_eventually_eq_of_isBinaryConfig {n : ℕ} {α : Type*} {F : Filter α}
    {x : α → Fin n → ℝ} {l : Fin n → ℝ} (hx : ∀ t, IsBinaryConfig (x t))
    (hl : IsBinaryConfig l) :
    Filter.Tendsto x F (nhds l) ↔ ∀ᶠ t in F, x t = l := by
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_const_nhds.congr' (h.mono fun _ ht ↦ ht.symm)⟩
  rw [tendsto_pi_nhds] at h
  have hball : ∀ i : Fin n, ∀ᶠ t in F, dist (x t i) (l i) < 1 / 2 := fun i ↦
    (h i).eventually (Metric.ball_mem_nhds (l i) (by norm_num))
  refine (Filter.eventually_all.mpr hball).mono fun t ht ↦ funext fun i ↦ ?_
  have hdist : |x t i - l i| < 1 / 2 := by simpa [Real.dist_eq] using ht i
  rcases hx t i with hxi | hxi <;> rcases hl i with hli | hli
  · rw [hxi, hli]
  · exfalso; rw [hxi, hli] at hdist; norm_num at hdist
  · exfalso; rw [hxi, hli] at hdist; norm_num at hdist
  · rw [hxi, hli]

end GraphAndBinary

/-! ### Threshold maps, LTM synchronous dynamics, and successful interventions -/

section Dynamics

/-- The scalar threshold step map `f_α(x)`, equal to `1` if `α ≤ x` and `0` if `x < α`. -/
@[expose] noncomputable def thresholdMap (α x : ℝ) : ℝ :=
  if α ≤ x then 1 else 0

/-- Definitional unfolding of `thresholdMap`. -/
theorem thresholdMap_def (α x : ℝ) : thresholdMap α x = if α ≤ x then 1 else 0 := rfl

/-- Below the threshold `α`, `thresholdMap α x` evaluates to `0`. -/
theorem thresholdMap_of_lt {α x : ℝ} (h : x < α) : thresholdMap α x = 0 := by
  simp [thresholdMap, not_le.mpr h]

/-- At or above the threshold `α`, `thresholdMap α x` evaluates to `1`. -/
theorem thresholdMap_of_le {α x : ℝ} (h : α ≤ x) : thresholdMap α x = 1 := by
  simp [thresholdMap, h]

/-- `thresholdMap α x` equals `1` if and only if `α ≤ x`. -/
@[simp, grind =]
theorem thresholdMap_eq_one_iff {α x : ℝ} : thresholdMap α x = 1 ↔ α ≤ x := by
  by_cases h : α ≤ x <;> simp [thresholdMap, h]

/-- `thresholdMap α x` equals `0` if and only if `x < α`. -/
@[simp, grind =]
theorem thresholdMap_eq_zero_iff {α x : ℝ} : thresholdMap α x = 0 ↔ x < α := by
  by_cases h : α ≤ x <;> simp [thresholdMap, h, not_le.mp]

/-- `1 ≤ thresholdMap α x` holds if and only if `α ≤ x`. -/
theorem one_le_thresholdMap_iff {α x : ℝ} : 1 ≤ thresholdMap α x ↔ α ≤ x := by
  by_cases h : α ≤ x <;> simp [thresholdMap, h]

/-- Every output of `thresholdMap` is `0` or `1`. -/
theorem thresholdMap_eq_zero_or_one (α x : ℝ) :
    thresholdMap α x = 0 ∨ thresholdMap α x = 1 := by
  by_cases h : α ≤ x
  · exact Or.inr (thresholdMap_of_le h)
  · exact Or.inl (thresholdMap_of_lt (lt_of_not_ge h))

/-- `thresholdMap α` is monotone nondecreasing in its state argument. -/
theorem monotone_thresholdMap (α : ℝ) : Monotone (thresholdMap α) := by
  intro x₁ x₂ hx
  by_cases h₁ : α ≤ x₁
  · rw [thresholdMap_of_le h₁, thresholdMap_of_le (h₁.trans hx)]
  · rw [thresholdMap_of_lt (lt_of_not_ge h₁)]
    rcases thresholdMap_eq_zero_or_one α x₂ with h₂ | h₂ <;> simp [h₂]

/-- `thresholdMap α x` is antitone in the threshold parameter `α`. -/
theorem antitone_thresholdMap_left {α₁ α₂ : ℝ} (h : α₁ ≤ α₂) (x : ℝ) :
    thresholdMap α₂ x ≤ thresholdMap α₁ x := by
  by_cases h₂ : α₂ ≤ x
  · rw [thresholdMap_of_le h₂, thresholdMap_of_le (h.trans h₂)]
  · rw [thresholdMap_of_lt (lt_of_not_ge h₂)]
    rcases thresholdMap_eq_zero_or_one α₁ x with h₁ | h₁ <;> simp [h₁]

/-- One synchronous update step `F(x)` of the unperturbed Linear Threshold Model with weight
matrix `W` and threshold vector `θ`. -/
@[expose]
noncomputable def ltmUnperturbedStep {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ thresholdMap (θ i * W.outWeight i) (∑ j, W i j * x j)

/-- Definitional unfolding of `ltmUnperturbedStep`. -/
theorem ltmUnperturbedStep_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ x : Fin n → ℝ) :
    ltmUnperturbedStep W θ x =
      fun i ↦ thresholdMap (θ i * W.outWeight i) (∑ j, W i j * x j) := rfl

/-- Coordinatewise evaluation of `ltmUnperturbedStep`. -/
@[simp, grind =]
theorem ltmUnperturbedStep_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ x : Fin n → ℝ)
    (i : Fin n) :
    ltmUnperturbedStep W θ x i = thresholdMap (θ i * W.outWeight i) (∑ j, W i j * x j) := rfl

/-- A vector `z` is an equilibrium point of the unperturbed LTM if `z` is a binary configuration
and a fixed point of `ltmUnperturbedStep W θ`. -/
@[expose]
def IsEquilibrium {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (z : Fin n → ℝ) : Prop :=
  IsBinaryConfig z ∧ Function.IsFixedPt (ltmUnperturbedStep W θ) z

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ z : Fin n → ℝ) :
    IsEquilibrium W θ z ↔ IsBinaryConfig z ∧ Function.IsFixedPt (ltmUnperturbedStep W θ) z :=
  Iff.rfl

/-- Characterization of `IsEquilibrium` as a binary fixed point of `ltmUnperturbedStep`. -/
@[grind =]
theorem isEquilibrium_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {θ z : Fin n → ℝ} :
    IsEquilibrium W θ z ↔ IsBinaryConfig z ∧ Function.IsFixedPt (ltmUnperturbedStep W θ) z :=
  Iff.rfl

/-- One synchronous update step `F_h(x)` of the Linear Threshold Model under external
threshold-lowering intervention `h`. -/
@[expose]
noncomputable def ltmStep {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ h : Fin n → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ thresholdMap (θ i * W.outWeight i - h i) (∑ j, W i j * x j)

/-- Definitional unfolding of `ltmStep`. -/
theorem ltmStep_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ h x : Fin n → ℝ) :
    ltmStep W θ h x =
      fun i ↦ thresholdMap (θ i * W.outWeight i - h i) (∑ j, W i j * x j) := rfl

/-- Coordinatewise evaluation of `ltmStep`. -/
@[simp, grind =]
theorem ltmStep_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ h x : Fin n → ℝ)
    (i : Fin n) :
    ltmStep W θ h x i = thresholdMap (θ i * W.outWeight i - h i) (∑ j, W i j * x j) := rfl

/-- Under zero external intervention, `ltmStep` reduces to `ltmUnperturbedStep`. -/
@[simp]
theorem ltmStep_zero_intervention {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    ltmStep W θ 0 = ltmUnperturbedStep W θ := by
  ext x i
  simp

/-- Every output of `ltmStep` is a binary configuration. -/
theorem isBinaryConfig_ltmStep {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ h x : Fin n → ℝ) :
    IsBinaryConfig (ltmStep W θ h x) :=
  fun _ ↦ thresholdMap_eq_zero_or_one _ _

/-- Iterating `ltmStep` from any binary configuration produces binary configurations at all
times. -/
theorem isBinaryConfig_iterate_ltmStep {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (θ h : Fin n → ℝ) {x₀ : Fin n → ℝ} (hx₀ : IsBinaryConfig x₀) (t : ℕ) :
    IsBinaryConfig ((ltmStep W θ h)^[t] x₀) := by
  induction t with
  | zero => exact hx₀
  | succ t _ =>
    rw [Function.iterate_succ_apply']
    exact isBinaryConfig_ltmStep W θ h _

/-- Every iterate `(ltmStep W θ h)^[t] 0` starting from the all-zero state is a binary
configuration. -/
theorem isBinaryConfig_iterate_ltmStep_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (θ h : Fin n → ℝ) (t : ℕ) :
    IsBinaryConfig ((ltmStep W θ h)^[t] 0) :=
  isBinaryConfig_iterate_ltmStep W θ h isBinaryConfig_zero t

/-- When `W` has nonnegative weights, `ltmStep W θ h` is monotone with respect to the pointwise
order on `Fin n → ℝ`. -/
theorem monotone_ltmStep {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix)
    (θ h : Fin n → ℝ) : Monotone (ltmStep W θ h) := by
  intro x y hxy i
  apply monotone_thresholdMap
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hW.apply_nonneg i j)

/-- When `W` has nonnegative weights, every iterate `(ltmStep W θ h)^[t]` is monotone in the
initial state. -/
theorem monotone_iterate_ltmStep {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ h : Fin n → ℝ) (t : ℕ) :
    Monotone ((ltmStep W θ h)^[t]) :=
  (monotone_ltmStep hW θ h).iterate t

/-- Increasing the intervention vector `h` pointwise increases `ltmStep W θ h x` pointwise. -/
theorem ltmStep_mono_intervention {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    {h₁ h₂ : Fin n → ℝ} (hh : h₁ ≤ h₂) (x : Fin n → ℝ) :
    ltmStep W θ h₁ x ≤ ltmStep W θ h₂ x :=
  fun i ↦ antitone_thresholdMap_left (sub_le_sub_left (hh i) _) _

/-- When `W` has nonnegative weights, increasing the intervention vector `h` pointwise increases
every iterate `(ltmStep W θ h)^[t] x` pointwise. -/
theorem iterate_ltmStep_mono_intervention {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) {h₁ h₂ : Fin n → ℝ} (hh : h₁ ≤ h₂)
    (t : ℕ) (x : Fin n → ℝ) :
    (ltmStep W θ h₁)^[t] x ≤ (ltmStep W θ h₂)^[t] x := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    exact (ltmStep_mono_intervention W θ hh _).trans (monotone_ltmStep hW θ h₂ ih)

/-- The set `ℋ` of successful nonnegative interventions `h` under which every binary initial
configuration converges asymptotically to the all-one state `1`. -/
@[expose]
def successfulInterventions {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {h | 0 ≤ h ∧ ∀ x₀ : Fin n → ℝ, IsBinaryConfig x₀ →
    Filter.Tendsto (fun t ↦ (ltmStep W θ h)^[t] x₀) Filter.atTop (nhds 1)}

/-- Definitional unfolding of `successfulInterventions`. -/
theorem successfulInterventions_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    successfulInterventions W θ =
      {h | 0 ≤ h ∧ ∀ x₀ : Fin n → ℝ, IsBinaryConfig x₀ →
        Filter.Tendsto (fun t ↦ (ltmStep W θ h)^[t] x₀) Filter.atTop (nhds 1)} := rfl

/-- Membership characterization for `successfulInterventions`. -/
@[simp, grind =]
theorem mem_successfulInterventions_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {θ h : Fin n → ℝ} :
    h ∈ successfulInterventions W θ ↔
      0 ≤ h ∧ ∀ x₀ : Fin n → ℝ, IsBinaryConfig x₀ →
        Filter.Tendsto (fun t ↦ (ltmStep W θ h)^[t] x₀) Filter.atTop (nhds 1) := Iff.rfl

/-- Starting from the all-zero state `0`, the trajectory `t ↦ (ltmStep W θ h)^[t] 0` is
pointwise monotone nondecreasing when `W` has nonnegative weights. -/
theorem monotone_trajectory_from_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ h : Fin n → ℝ) :
    Monotone (fun t ↦ (ltmStep W θ h)^[t] 0) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [Function.iterate_succ_apply]
  exact monotone_iterate_ltmStep hW θ h t (isBinaryConfig_ltmStep W θ h 0).nonneg

private lemma iterate_ltmStep_zero_succ_eq_self {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ h : Fin n → ℝ) :
    (ltmStep W θ h)^[n + 1] 0 = (ltmStep W θ h)^[n] 0 := by
  classical
  let x : ℕ → Fin n → ℝ := fun t ↦ (ltmStep W θ h)^[t] 0
  let S : ℕ → Finset (Fin n) := fun t ↦ Finset.univ.filter (fun i ↦ x t i = 1)
  by_contra hne
  have hstep_ne : ∀ k ≤ n, x (k + 1) ≠ x k := by
    intro k hk hxk
    apply hne
    have hiter : ∀ m, x (k + m + 1) = x (k + m) := by
      intro m
      induction m with
      | zero => simpa using hxk
      | succ m ih =>
        dsimp only [x] at ih ⊢
        calc (ltmStep W θ h)^[k + (m + 1) + 1] 0
            = ltmStep W θ h ((ltmStep W θ h)^[k + m + 1] 0) := by
              rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega, Function.iterate_succ_apply']
          _ = ltmStep W θ h ((ltmStep W θ h)^[k + m] 0) := by rw [ih]
          _ = (ltmStep W θ h)^[k + (m + 1)] 0 := by
              rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply']
    have hnk : k + (n - k) = n := Nat.add_sub_of_le hk
    simpa [x, hnk] using hiter (n - k)
  have hcard_step : ∀ k ≤ n, (S k).card + 1 ≤ (S (k + 1)).card := by
    intro k hk
    have hsub : S k ⊆ S (k + 1) := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hle : x k i ≤ x (k + 1) i :=
        monotone_trajectory_from_zero hW θ h (Nat.le_succ k) i
      have hub : x (k + 1) i ≤ 1 :=
        (isBinaryConfig_iterate_ltmStep_zero W θ h (k + 1)).le_one i
      linarith
    have hssub : S k ⊂ S (k + 1) := by
      refine ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hstep_ne k hk ?_⟩
      ext i
      have hmem : i ∈ S (k + 1) ↔ i ∈ S k := by rw [heq]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      dsimp only [x] at hmem ⊢
      rcases isBinaryConfig_iterate_ltmStep_zero W θ h (k + 1) i with h1 | h1 <;>
        rcases isBinaryConfig_iterate_ltmStep_zero W θ h k i with h0 | h0
      · rw [h1, h0]
      · exfalso; exact zero_ne_one (h1.symm.trans (hmem.mpr h0))
      · exfalso; exact zero_ne_one (h0.symm.trans (hmem.mp h1))
      · rw [h1, h0]
    exact Finset.card_lt_card hssub
  have hcard_ge : ∀ k ≤ n + 1, k ≤ (S k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le_succ hk
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.le_succ_of_le hk_le))
        (hcard_step k hk_le))
  have hle_n : (S (n + 1)).card ≤ n := by
    simpa using Finset.card_le_univ (S (n + 1))
  exact absurd (hcard_ge (n + 1) le_rfl) (by omega)

/-- Starting from `0`, the LTM trajectory stabilizes by step `n`: for every `t ≥ n`,
`(ltmStep W θ h)^[t] 0 = (ltmStep W θ h)^[n] 0`. -/
theorem iterate_ltmStep_zero_eq_of_ge {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ h : Fin n → ℝ) {t : ℕ} (ht : n ≤ t) :
    (ltmStep W θ h)^[t] 0 = (ltmStep W θ h)^[n] 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    calc (ltmStep W θ h)^[n + (d + 1)] 0
        = ltmStep W θ h ((ltmStep W θ h)^[n + d] 0) := by
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
      _ = ltmStep W θ h ((ltmStep W θ h)^[n] 0) := by rw [ih (Nat.le_add_right n d)]
      _ = (ltmStep W θ h)^[n + 1] 0 := (Function.iterate_succ_apply' _ n 0).symm
      _ = (ltmStep W θ h)^[n] 0 := iterate_ltmStep_zero_succ_eq_self hW θ h

/-- Starting from `0`, the LTM trajectory converges as `t → ∞` to its step-`n` state
`(ltmStep W θ h)^[n] 0`. -/
theorem tendsto_iterate_ltmStep_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ h : Fin n → ℝ) :
    Filter.Tendsto (fun t ↦ (ltmStep W θ h)^[t] 0) Filter.atTop
      (nhds ((ltmStep W θ h)^[n] 0)) :=
  tendsto_atTop_of_eventually_const fun _ ht ↦ iterate_ltmStep_zero_eq_of_ge hW θ h ht

/-- Starting from `0`, the limit `l` of `(ltmStep W θ h)^[t] 0` exists and the trajectory
equals `l` for every `t ≥ n`. -/
theorem exists_limit_and_eq_of_ge_from_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ h : Fin n → ℝ) :
    ∃ l : Fin n → ℝ,
      Filter.Tendsto (fun t ↦ (ltmStep W θ h)^[t] 0) Filter.atTop (nhds l) ∧
        ∀ t ≥ n, (ltmStep W θ h)^[t] 0 = l :=
  ⟨(ltmStep W θ h)^[n] 0, tendsto_iterate_ltmStep_zero hW θ h,
    fun _ ht ↦ iterate_ltmStep_zero_eq_of_ge hW θ h ht⟩

/-- When `W` has nonnegative weights, an intervention `h ≥ 0` is successful from every binary
initial state if and only if the trajectory starting from `0` reaches `1` at step `n`. -/
theorem successfulInterventions_eq_setOf_iterate_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) :
    successfulInterventions W θ = {h | 0 ≤ h ∧ (ltmStep W θ h)^[n] 0 = 1} := by
  ext h
  refine ⟨fun ⟨hh, hconv⟩ ↦ ⟨hh, ?_⟩, fun ⟨hh, hn⟩ ↦ ⟨hh, fun x₀ hx₀ ↦ ?_⟩⟩
  · exact tendsto_nhds_unique (tendsto_iterate_ltmStep_zero hW θ h)
      (hconv 0 isBinaryConfig_zero)
  · refine tendsto_atTop_of_eventually_const (i₀ := n) fun t ht ↦ le_antisymm
      (isBinaryConfig_iterate_ltmStep W θ h hx₀ t).le_one ?_
    calc (1 : Fin n → ℝ)
        = (ltmStep W θ h)^[n] 0 := hn.symm
      _ = (ltmStep W θ h)^[t] 0 := (iterate_ltmStep_zero_eq_of_ge hW θ h ht).symm
      _ ≤ (ltmStep W θ h)^[t] x₀ := monotone_iterate_ltmStep hW θ h t hx₀.nonneg

/-- Finite-horizon characterization of membership in `successfulInterventions`. -/
@[grind =]
theorem mem_successfulInterventions_iff_iterate_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ h : Fin n → ℝ} :
    h ∈ successfulInterventions W θ ↔ 0 ≤ h ∧ (ltmStep W θ h)^[n] 0 = 1 := by
  rw [successfulInterventions_eq_setOf_iterate_zero hW]
  rfl

/-- When `W` has nonnegative weights, `successfulInterventions W θ` is upward closed under
pointwise dominance. -/
theorem mem_successfulInterventions_of_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ h₁ h₂ : Fin n → ℝ}
    (hh₁ : h₁ ∈ successfulInterventions W θ) (hle : h₁ ≤ h₂) :
    h₂ ∈ successfulInterventions W θ := by
  rw [mem_successfulInterventions_iff_iterate_zero hW] at hh₁ ⊢
  refine ⟨hh₁.1.trans hle, le_antisymm (isBinaryConfig_iterate_ltmStep_zero W θ h₂ n).le_one ?_⟩
  calc (1 : Fin n → ℝ)
      = (ltmStep W θ h₁)^[n] 0 := hh₁.2.symm
    _ ≤ (ltmStep W θ h₂)^[n] 0 := iterate_ltmStep_mono_intervention hW θ hle n 0

/-- The decoupled full-threshold intervention `i ↦ max 0 (θ i * W.outWeight i)` is always
successful when `W` has nonnegative weights. -/
theorem max_zero_mul_outWeight_mem_successfulInterventions {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) :
    (fun i ↦ max 0 (θ i * W.outWeight i)) ∈ successfulInterventions W θ := by
  let h₀ : Fin n → ℝ := fun i ↦ max 0 (θ i * W.outWeight i)
  rw [mem_successfulInterventions_iff_iterate_zero hW]
  refine ⟨fun i ↦ le_max_left 0 _, ?_⟩
  have hstep : ∀ x : Fin n → ℝ, 0 ≤ x → ltmStep W θ h₀ x = 1 := by
    intro x hx
    ext i
    simp only [ltmStep_apply, Pi.one_apply, thresholdMap_eq_one_iff]
    have hle0 : θ i * W.outWeight i - h₀ i ≤ 0 :=
      sub_nonpos.mpr (le_max_right 0 (θ i * W.outWeight i))
    have hsum : 0 ≤ ∑ j, W i j * x j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.apply_nonneg i j) (hx j)
    exact hle0.trans hsum
  cases n with
  | zero => ext i; exact i.elim0
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact hstep _ (isBinaryConfig_iterate_ltmStep_zero W θ h₀ m).nonneg

/-- When `W` has nonnegative weights, `successfulInterventions W θ` is nonempty. -/
theorem successfulInterventions_nonempty {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) :
    (successfulInterventions W θ).Nonempty :=
  ⟨_, max_zero_mul_outWeight_mem_successfulInterventions hW θ⟩

private def boolConfig {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℝ :=
  if b i then 1 else 0

private lemma isBinaryConfig_boolConfig {n : ℕ} (b : Fin n → Bool) :
    IsBinaryConfig (boolConfig b) := by
  intro i
  by_cases hbi : b i <;> simp [boolConfig, hbi]

private lemma exists_boolConfig_eq {n : ℕ} {x : Fin n → ℝ} (hx : IsBinaryConfig x) :
    ∃ b : Fin n → Bool, boolConfig b = x := by
  classical
  refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
  rcases hx i with hi | hi <;> simp [boolConfig, hi]

private lemma isClosed_setOf_le_ltmStep {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (θ y : Fin n → ℝ) {z : Fin n → ℝ} (hz : IsBinaryConfig z) :
    IsClosed {h : Fin n → ℝ | z ≤ ltmStep W θ h y} := by
  have heq : {h : Fin n → ℝ | z ≤ ltmStep W θ h y} =
      ⋂ i : Fin n, if z i = 1 then
        {h : Fin n → ℝ | θ i * W.outWeight i - ∑ j, W i j * y j ≤ h i} else Set.univ := by
    ext h
    simp only [Set.mem_ofPred, Set.mem_iInter]
    refine forall_congr' fun i ↦ ?_
    rcases hz i with hzi | hzi
    · have hite : (if z i = 1 then
          {h : Fin n → ℝ | θ i * W.outWeight i - ∑ j, W i j * y j ≤ h i} else Set.univ) =
            Set.univ := by
        rw [hzi]
        split_ifs with h01
        · exfalso; norm_num at h01
        · rfl
      rw [hite, hzi]
      simp only [Set.mem_univ, iff_true]
      simpa using (isBinaryConfig_ltmStep W θ h y).nonneg i
    · have hite : (if z i = 1 then
          {h : Fin n → ℝ | θ i * W.outWeight i - ∑ j, W i j * y j ≤ h i} else Set.univ) =
            {h : Fin n → ℝ | θ i * W.outWeight i - ∑ j, W i j * y j ≤ h i} := by
        split_ifs
        rfl
      rw [hite, hzi]
      simp only [Set.mem_ofPred, ltmStep_apply, one_le_thresholdMap_iff]
      constructor <;> intro hle <;> linarith
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  split_ifs
  · exact isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_univ

private lemma isClosed_setOf_le_iterate_ltmStep_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) :
    ∀ (t : ℕ) {z : Fin n → ℝ}, IsBinaryConfig z →
      IsClosed {h : Fin n → ℝ | z ≤ (ltmStep W θ h)^[t] 0}
  | 0, _, _ => by
    simp only [Function.iterate_zero_apply]
    exact isClosed_const
  | t + 1, z, hz => by
    have heq : {h : Fin n → ℝ | z ≤ (ltmStep W θ h)^[t + 1] 0} =
        ⋃ b : Fin n → Bool,
          ({h : Fin n → ℝ | boolConfig b ≤ (ltmStep W θ h)^[t] 0} ∩
            {h : Fin n → ℝ | z ≤ ltmStep W θ h (boolConfig b)}) := by
      ext h
      simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff,
        Function.iterate_succ_apply']
      refine ⟨fun hle ↦ ?_, fun ⟨b, hb₁, hb₂⟩ ↦ hb₂.trans (monotone_ltmStep hW θ h hb₁)⟩
      obtain ⟨b, hb⟩ := exists_boolConfig_eq (isBinaryConfig_iterate_ltmStep_zero W θ h t)
      exact ⟨b, hb.le, hb.symm ▸ hle⟩
    rw [heq]
    exact isClosed_iUnion_of_finite fun b ↦
      (isClosed_setOf_le_iterate_ltmStep_zero hW θ t (isBinaryConfig_boolConfig b)).inter
        (isClosed_setOf_le_ltmStep W θ (boolConfig b) hz)

/-- When `W` has nonnegative weights, the set `successfulInterventions W θ` is closed in
`Fin n → ℝ`. -/
theorem isClosed_successfulInterventions {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) :
    IsClosed (successfulInterventions W θ) := by
  have heq : successfulInterventions W θ =
      Set.Ici 0 ∩ {h : Fin n → ℝ | 1 ≤ (ltmStep W θ h)^[n] 0} := by
    ext h
    rw [mem_successfulInterventions_iff_iterate_zero hW]
    refine ⟨fun ⟨hh, hn⟩ ↦ ⟨hh, hn.symm.le⟩, fun ⟨hh, hle⟩ ↦ ⟨hh, ?_⟩⟩
    exact le_antisymm (isBinaryConfig_iterate_ltmStep_zero W θ h n).le_one hle
  rw [heq]
  exact isClosed_Ici.inter (isClosed_setOf_le_iterate_ltmStep_zero hW θ n isBinaryConfig_one)

/-- Whenever `n > 0` and `W` has nonnegative weights, `successfulInterventions W θ` is
unbounded and hence not compact in `Fin n → ℝ`. -/
theorem not_isCompact_successfulInterventions {n : ℕ} (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) :
    ¬ IsCompact (successfulInterventions W θ) := by
  intro hcomp
  obtain ⟨C, hC⟩ := hcomp.isBounded.exists_norm_le
  obtain ⟨h₀, hh₀⟩ := successfulInterventions_nonempty hW θ
  let i₀ : Fin n := ⟨0, hn⟩
  let r : ℝ := max 0 (C + 1 - h₀ i₀)
  let h₁ : Fin n → ℝ := fun i ↦ h₀ i + r
  have hh₁ : h₁ ∈ successfulInterventions W θ :=
    mem_successfulInterventions_of_le hW hh₀ (fun i ↦ le_add_of_nonneg_right (le_max_left 0 _))
  have hnorm : ‖h₁ i₀‖ ≤ C := (norm_le_pi_norm h₁ i₀).trans (hC h₁ hh₁)
  have hge : C + 1 ≤ h₁ i₀ := by
    dsimp only [h₁, r]
    linarith [le_max_right 0 (C + 1 - h₀ i₀)]
  have habs : C + 1 ≤ ‖h₁ i₀‖ := by
    rw [Real.norm_eq_abs]
    exact hge.trans (le_abs_self _)
  linarith

/-- On `K_2` with unit thresholds `θ = 1`, the horizon map `h ↦ (ltmStep W 1 h)^[2] 0` is not
continuous on `Set.Ici 0`. -/
theorem exists_completeGraph_two_not_continuous_iterate_ltmStep_zero :
    let W : Matrix (Fin 2) (Fin 2) ℝ := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ
    ¬ ContinuousOn (fun h : Fin 2 → ℝ ↦ (ltmStep W 1 h)^[2] 0) (Set.Ici 0) := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ
  have hout : ∀ i : Fin 2, W.outWeight i = 1 := fun i ↦ by
    rw [Matrix.outWeight_def, Fin.sum_univ_two]
    fin_cases i <;> simp [W]
  intro hcont
  have hmem1 : (1 : Fin 2 → ℝ) ∈ Set.Ici 0 := fun _ ↦ zero_le_one
  have hcontAt : ContinuousWithinAt (fun h : Fin 2 → ℝ ↦ (ltmStep W 1 h)^[2] 0) (Set.Ici 0) 1 :=
    hcont 1 hmem1
  rw [Metric.continuousWithinAt_iff] at hcontAt
  obtain ⟨δ, hδpos, hδ⟩ := hcontAt (1 / 2) (by norm_num)
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδpos)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_δ : ε ≤ δ / 2 := min_le_right _ _
  let h : Fin 2 → ℝ := fun _ ↦ 1 - ε
  have hh_mem : h ∈ Set.Ici (0 : Fin 2 → ℝ) := fun _ ↦ by
    simp only [h, Pi.zero_apply]
    linarith
  have hdist_h : dist h (1 : Fin 2 → ℝ) < δ := by
    rw [dist_pi_lt_iff hδpos]
    intro i
    rw [Real.dist_eq]
    have hsub : h i - (1 : Fin 2 → ℝ) i = -ε := by simp [h]
    rw [hsub, abs_neg, abs_of_pos hε_pos]
    linarith
  have hval1 : (ltmStep W 1 (1 : Fin 2 → ℝ))^[2] 0 = 1 := by
    have hstep : ∀ x : Fin 2 → ℝ, 0 ≤ x → ltmStep W 1 1 x = 1 := fun x hx ↦ by
      ext i
      simp only [ltmStep_apply, Pi.one_apply, one_mul, hout i, sub_self, thresholdMap_eq_one_iff]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg ((isUnweightedMatrix_adjMatrix ⊤).isNonnegWeightMatrix.apply_nonneg i j) (hx j)
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep 0 le_rfl,
      hstep 1 (fun _ ↦ zero_le_one)]
  have hval_h : (ltmStep W 1 h)^[2] 0 = 0 := by
    have hstep0 : ltmStep W 1 h 0 = 0 := by
      ext i
      simp only [ltmStep_apply, Pi.one_apply, one_mul, hout i, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, thresholdMap_eq_zero_iff]
      dsimp only [h]
      linarith
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep0, hstep0]
  have hdist_out := hδ hh_mem hdist_h
  rw [hval1, hval_h, dist_comm, dist_zero_right] at hdist_out
  have hnorm1 : (1 : ℝ) ≤ ‖(1 : Fin 2 → ℝ)‖ := by
    simp
  linarith

end Dynamics

/-! ### Intervention costs, target set selection, and permutation reformulation -/

section OptimizationAndPermutations

/-- Aggregate intervention cost `∑ i, C i (h i)` incurred by an intervention vector `h` under
agent cost functions `C`. -/
@[expose]
def interventionCost {n : ℕ} (C : Fin n → ℝ → ℝ) (h : Fin n → ℝ) : ℝ :=
  ∑ i, C i (h i)

/-- Definitional unfolding of `interventionCost`. -/
theorem interventionCost_def {n : ℕ} (C : Fin n → ℝ → ℝ) (h : Fin n → ℝ) :
    interventionCost C h = ∑ i, C i (h i) := rfl

/-- Monotonicity of `interventionCost C` on `Set.Ici 0` when every `C i` is monotone on
`Set.Ici 0`. -/
theorem interventionCost_mono_of_monotoneOn {n : ℕ} {C : Fin n → ℝ → ℝ}
    (hC : ∀ i, MonotoneOn (C i) (Set.Ici 0)) {h₁ h₂ : Fin n → ℝ}
    (hh₁ : 0 ≤ h₁) (hle : h₁ ≤ h₂) :
    interventionCost C h₁ ≤ interventionCost C h₂ :=
  Finset.sum_le_sum fun i _ ↦ hC i (hh₁ i) ((hh₁ i).trans (hle i)) (hle i)

/-- The least activation cost `C*(G, θ, C) = inf {∑ i, C i (h i) | h ∈ ℋ}` required to drive
every binary initial configuration to `1`. -/
@[expose]
noncomputable def leastActivationCost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (C : Fin n → ℝ → ℝ) : ℝ :=
  sInf (interventionCost C '' successfulInterventions W θ)

/-- Definitional unfolding of `leastActivationCost`. -/
theorem leastActivationCost_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (C : Fin n → ℝ → ℝ) :
    leastActivationCost W θ C = sInf (interventionCost C '' successfulInterventions W θ) := rfl

/-- When every `C i` is monotone on `[0, ∞)`, the set of achievable successful-intervention
costs is bounded below (by `∑ i, C i 0`). -/
theorem bddBelow_image_interventionCost_successfulInterventions {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) {C : Fin n → ℝ → ℝ}
    (hC : ∀ i, MonotoneOn (C i) (Set.Ici 0)) :
    BddBelow (interventionCost C '' successfulInterventions W θ) := by
  refine ⟨interventionCost C 0, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact interventionCost_mono_of_monotoneOn hC le_rfl hh.1

/-- Weighted target-set-selection cost `c i · 1_{x > 0}` assigning fixed cost `c i` to any
strictly positive threshold reduction on agent `i` and `0` otherwise. -/
@[expose]
noncomputable def targetSetCost {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  if 0 < x then c i else 0

/-- Definitional unfolding of `targetSetCost`. -/
theorem targetSetCost_def {n : ℕ} (c : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    targetSetCost c i x = if 0 < x then c i else 0 := rfl

/-- Evaluation of `targetSetCost` on strictly positive inputs. -/
@[simp]
theorem targetSetCost_of_pos {n : ℕ} (c : Fin n → ℝ) (i : Fin n) {x : ℝ} (hx : 0 < x) :
    targetSetCost c i x = c i := by
  simp [targetSetCost, hx]

/-- Evaluation of `targetSetCost` on nonpositive inputs. -/
@[simp]
theorem targetSetCost_of_nonpos {n : ℕ} (c : Fin n → ℝ) (i : Fin n) {x : ℝ} (hx : x ≤ 0) :
    targetSetCost c i x = 0 := by
  simp [targetSetCost, not_lt.mpr hx]

/-- When `0 ≤ c i`, `targetSetCost c i` is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn_targetSetCost {n : ℕ} {c : Fin n → ℝ} {i : Fin n} (hci : 0 ≤ c i) :
    MonotoneOn (targetSetCost c i) (Set.Ici 0) := by
  intro x _ y _ hxy
  by_cases hx : 0 < x
  · rw [targetSetCost_of_pos c i hx, targetSetCost_of_pos c i (hx.trans_le hxy)]
  · rw [targetSetCost_of_nonpos c i (le_of_not_gt hx)]
    by_cases hy : 0 < y
    · rw [targetSetCost_of_pos c i hy]; exact hci
    · rw [targetSetCost_of_nonpos c i (le_of_not_gt hy)]

/-- Under target-set-selection costs `targetSetCost c` with `0 ≤ c`, nonnegative weights `W`,
and nonnegative thresholds `0 ≤ θ`, restricting interventions `h ∈ ℋ` to the discrete values
`h i ∈ {0, θ i * W.outWeight i}` achieves the same minimum activation cost. -/
theorem leastActivationCost_targetSetCost_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) {θ c : Fin n → ℝ} (hθ : 0 ≤ θ) (hc : 0 ≤ c) :
    leastActivationCost W θ (targetSetCost c) =
      sInf (interventionCost (targetSetCost c) ''
        {h ∈ successfulInterventions W θ | ∀ i, h i = 0 ∨ h i = θ i * W.outWeight i}) := by
  classical
  let S₀ : Set (Fin n → ℝ) :=
    {h ∈ successfulInterventions W θ | ∀ i, h i = 0 ∨ h i = θ i * W.outWeight i}
  have hw_nonneg : ∀ i, 0 ≤ θ i * W.outWeight i := fun i ↦ by
    rw [Matrix.outWeight_def]
    exact mul_nonneg (hθ i) (Finset.sum_nonneg fun j _ ↦ hW.apply_nonneg i j)
  have hS₀_nonempty : S₀.Nonempty := by
    refine ⟨fun i ↦ θ i * W.outWeight i, ⟨?_, fun i ↦ Or.inr rfl⟩⟩
    have hmax : (fun i ↦ max 0 (θ i * W.outWeight i)) = fun i ↦ θ i * W.outWeight i :=
      funext fun i ↦ max_eq_right (hw_nonneg i)
    rw [← hmax]
    exact max_zero_mul_outWeight_mem_successfulInterventions hW θ
  have hC : ∀ i, MonotoneOn (targetSetCost c i) (Set.Ici 0) :=
    fun i ↦ monotoneOn_targetSetCost (hc i)
  have hbdd_all := bddBelow_image_interventionCost_successfulInterventions W θ hC
  have hbdd_S₀ : BddBelow (interventionCost (targetSetCost c) '' S₀) :=
    hbdd_all.mono (Set.image_mono fun _ hh ↦ hh.1)
  refine le_antisymm (csInf_le_csInf hbdd_all (hS₀_nonempty.image _)
    (Set.image_mono fun _ hh ↦ hh.1)) ?_
  refine le_csInf ((successfulInterventions_nonempty hW θ).image _) ?_
  rintro _ ⟨h, hh, rfl⟩
  let h' : Fin n → ℝ := fun i ↦ if 0 < h i then θ i * W.outWeight i else 0
  have hh'_mem : h' ∈ S₀ := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [mem_successfulInterventions_iff_iterate_zero hW] at hh ⊢
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [h']
        split_ifs
        · exact hw_nonneg i
        · exact le_rfl
      · have hdom : ∀ t : ℕ, (ltmStep W θ h)^[t] 0 ≤ (ltmStep W θ h')^[t] 0 := by
          intro t
          induction t with
          | zero => exact le_rfl
          | succ t ih =>
            simp only [Function.iterate_succ_apply']
            refine ( ?_ : ltmStep W θ h ((ltmStep W θ h)^[t] 0) ≤
              ltmStep W θ h' ((ltmStep W θ h)^[t] 0)).trans (monotone_ltmStep hW θ h' ih)
            intro i
            by_cases hhi : 0 < h i
            · have hh'i : h' i = θ i * W.outWeight i := by simp [h', hhi]
              have hsum : 0 ≤ ∑ j, W i j * (ltmStep W θ h)^[t] 0 j :=
                Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW.apply_nonneg i j)
                  ((isBinaryConfig_iterate_ltmStep_zero W θ h t).nonneg j)
              have hone : ltmStep W θ h' ((ltmStep W θ h)^[t] 0) i = 1 := by
                simp only [ltmStep_apply, hh'i, sub_self, thresholdMap_eq_one_iff]
                exact hsum
              rw [hone]
              exact (isBinaryConfig_ltmStep W θ h _).le_one i
            · have hh0 : h i = 0 := le_antisymm (le_of_not_gt hhi) (hh.1 i)
              have hh'0 : h' i = 0 := by simp [h', hhi]
              simp [ltmStep_apply, hh0, hh'0]
        exact le_antisymm (isBinaryConfig_iterate_ltmStep_zero W θ h' n).le_one
          (hh.2.symm.le.trans (hdom n))
    · dsimp only [h']
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hcost_le : interventionCost (targetSetCost c) h' ≤
      interventionCost (targetSetCost c) h := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hhi : 0 < h i
    · rw [targetSetCost_of_pos c i hhi]
      by_cases hw : 0 < h' i
      · rw [targetSetCost_of_pos c i hw]
      · rw [targetSetCost_of_nonpos c i (le_of_not_gt hw)]
        exact hc i
    · have hh0 : h i ≤ 0 := le_of_not_gt hhi
      have hh'0 : h' i ≤ 0 := by simp [h', hhi]
      rw [targetSetCost_of_nonpos c i hh'0, targetSetCost_of_nonpos c i hh0]
  exact (csInf_le hbdd_S₀ ⟨h', hh'_mem, rfl⟩).trans hcost_le

/-- Counterexample on `K_3` with `θ = 1`: omitting the out-weight factor `W.outWeight i` yields no
successful interventions in `{h | ∀ i, h i = 0 ∨ h i = θ i}`. -/
theorem exists_completeGraph_three_targetSetCost_unit_missing_outWeight :
    let W : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
    let θ : Fin 3 → ℝ := 1
    {h ∈ successfulInterventions W θ | ∀ i, h i = 0 ∨ h i = θ i} = ∅ := by
  dsimp only
  set W : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
  have hW : W.IsNonnegWeightMatrix := (isUnweightedMatrix_adjMatrix ⊤).isNonnegWeightMatrix
  have hout : ∀ i : Fin 3, W.outWeight i = 2 := fun i ↦ by
    rw [Matrix.outWeight_def, Fin.sum_univ_three]
    fin_cases i <;> simp [W] <;> norm_num
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hh h01
  rw [mem_successfulInterventions_iff_iterate_zero hW] at hh
  have hstep0 : ltmStep W 1 h 0 = 0 := by
    ext i
    simp only [ltmStep_apply, Pi.one_apply, one_mul, hout i, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, thresholdMap_eq_zero_iff]
    rcases h01 i with hi | hi <;> simp [hi]
  have hiter0 : ∀ t : ℕ, (ltmStep W 1 h)^[t] 0 = 0 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hstep0]
  have h10 := congrFun (hiter0 3 ▸ hh.2) 0
  norm_num at h10

/-- Total weight `w_i(σ) = ∑_{s < σ⁻¹(i)} W_{i, σ(s)}` connecting agent `i` to agents activated
strictly before `i` in the activation permutation `σ`. -/
@[expose]
def activatedWeight {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) : ℝ :=
  ∑ s ∈ Finset.univ.filter (· < σ.symm i), W i (σ s)

/-- Definitional unfolding of `activatedWeight`. -/
theorem activatedWeight_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    activatedWeight W σ i = ∑ s ∈ Finset.univ.filter (· < σ.symm i), W i (σ s) := rfl

/-- Evaluating `activatedWeight W σ` at the `t`-th activated agent `σ t` gives
`∑_{s < t} W_{σ(t), σ(s)}`. -/
@[simp, grind =]
theorem activatedWeight_apply_perm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (t : Fin n) :
    activatedWeight W σ (σ t) = ∑ s ∈ Finset.univ.filter (· < t), W (σ t) (σ s) := by
  simp [activatedWeight]

/-- Reindexing `activatedWeight W σ i` directly over neighbors `j` preceding `i` under `σ⁻¹`. -/
theorem activatedWeight_eq_sum_filter_lt {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    activatedWeight W σ i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ σ.symm j < σ.symm i), W i j := by
  rw [activatedWeight_def, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp σ (fun j ↦ if σ.symm j < σ.symm i then W i j else 0)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Equiv.symm_apply_apply]

/-- When `W` has nonnegative weights, `activatedWeight W σ i` is nonnegative. -/
theorem activatedWeight_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    0 ≤ activatedWeight W σ i :=
  Finset.sum_nonneg fun s _ ↦ hW.apply_nonneg i (σ s)

/-- When `W` has nonnegative weights, `activatedWeight W σ i` never exceeds the total
out-weight `W.outWeight i`. -/
theorem activatedWeight_le_outWeight {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    activatedWeight W σ i ≤ W.outWeight i := by
  rw [activatedWeight_eq_sum_filter_lt, Matrix.outWeight_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ hW.apply_nonneg i j

/-- Signed minimum threshold shift `h_i(σ) = θ_i w_i - w_i(σ)` needed for agent `i` to activate
at its turn under permutation `σ`. -/
@[expose]
def minInterventionVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  θ i * W.outWeight i - activatedWeight W σ i

/-- Definitional unfolding of `minInterventionVec`. -/
theorem minInterventionVec_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    minInterventionVec W θ σ = fun i ↦ θ i * W.outWeight i - activatedWeight W σ i := rfl

/-- Coordinatewise evaluation of `minInterventionVec`. -/
@[simp, grind =]
theorem minInterventionVec_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    minInterventionVec W θ σ i = θ i * W.outWeight i - activatedWeight W σ i := rfl

/-- Nonnegative intervention vector `[h(σ)]⁺` associated with activation permutation `σ`,
defined coordinatewise as `max 0 (minInterventionVec W θ σ i)`. -/
@[expose]
def posInterventionVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  max 0 (minInterventionVec W θ σ i)

/-- Definitional unfolding of `posInterventionVec`. -/
theorem posInterventionVec_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    posInterventionVec W θ σ = fun i ↦ max 0 (minInterventionVec W θ σ i) := rfl

/-- Coordinatewise evaluation of `posInterventionVec`. -/
@[simp, grind =]
theorem posInterventionVec_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    posInterventionVec W θ σ i = max 0 (minInterventionVec W θ σ i) := rfl

/-- `posInterventionVec W θ σ` is coordinatewise nonnegative. -/
theorem posInterventionVec_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    0 ≤ posInterventionVec W θ σ :=
  fun _ ↦ le_max_left 0 _

/-- For every permutation `σ` on `Fin n` and nonnegative weight matrix `W`, the associated
nonnegative intervention vector `posInterventionVec W θ σ` belongs to
`successfulInterventions W θ`. -/
theorem posInterventionVec_mem_successfulInterventions {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    posInterventionVec W θ σ ∈ successfulInterventions W θ := by
  let h := posInterventionVec W θ σ
  rw [mem_successfulInterventions_iff_iterate_zero hW]
  refine ⟨posInterventionVec_nonneg W θ σ, ?_⟩
  have hact : ∀ (k : ℕ), k ≤ n → ∀ s : Fin n, (s : ℕ) < k →
      (ltmStep W θ h)^[k] 0 (σ s) = 1 := by
    intro k hk
    induction k with
    | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
    | succ k ih =>
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · have hprev : (ltmStep W θ h)^[k] 0 (σ s) = 1 := ih (Nat.le_of_succ_le hk) s hlt
        have hmono : (ltmStep W θ h)^[k] 0 (σ s) ≤ (ltmStep W θ h)^[k + 1] 0 (σ s) :=
          monotone_trajectory_from_zero hW θ h (Nat.le_succ k) (σ s)
        have hub : (ltmStep W θ h)^[k + 1] 0 (σ s) ≤ 1 :=
          (isBinaryConfig_iterate_ltmStep_zero W θ h (k + 1)).le_one (σ s)
        linarith
      · rw [Function.iterate_succ_apply', ltmStep_apply, thresholdMap_eq_one_iff]
        have hthresh : θ (σ s) * W.outWeight (σ s) - h (σ s) ≤ activatedWeight W σ (σ s) := by
          have hge : θ (σ s) * W.outWeight (σ s) - activatedWeight W σ (σ s) ≤ h (σ s) :=
            le_max_right 0 _
          linarith
        refine hthresh.trans ?_
        rw [activatedWeight_apply_perm, ← Equiv.sum_comp σ (fun j ↦ W (σ s) j *
          (ltmStep W θ h)^[k] 0 j)]
        have hsub : ∑ r ∈ Finset.univ.filter (· < s), W (σ s) (σ r) =
            ∑ r ∈ Finset.univ.filter (· < s), W (σ s) (σ r) *
              (ltmStep W θ h)^[k] 0 (σ r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hrk : (r : ℕ) < k := heq ▸ (Fin.lt_def.mp hr)
          rw [ih (Nat.le_of_succ_le hk) r hrk, mul_one]
        rw [hsub]
        exact Finset.sum_le_univ_sum_of_nonneg fun r ↦ mul_nonneg
          (hW.apply_nonneg (σ s) (σ r))
          ((isBinaryConfig_iterate_ltmStep_zero W θ h k).nonneg (σ r))
  ext i
  simpa using hact n le_rfl (σ.symm i) (σ.symm i).isLt

/-- For every successful intervention `h ∈ successfulInterventions W θ` over a nonnegative
weight matrix `W`, there exists an activation permutation `σ` whose nonnegative intervention
vector satisfies `posInterventionVec W θ σ ≤ h`. -/
theorem exists_perm_posInterventionVec_le_of_mem_successfulInterventions {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix) {θ h : Fin n → ℝ}
    (hh : h ∈ successfulInterventions W θ) :
    ∃ σ : Equiv.Perm (Fin n), posInterventionVec W θ σ ≤ h := by
  classical
  rw [mem_successfulInterventions_iff_iterate_zero hW] at hh
  rcases hh with ⟨hh_nonneg, hy_n⟩
  let y : ℕ → Fin n → ℝ := fun t ↦ (ltmStep W θ h)^[t] 0
  have hp : ∀ i : Fin n, ∃ t : ℕ, y (t + 1) i = 1 := fun i ↦
    ⟨n - 1, by
      have hn : n - 1 + 1 = n := Nat.sub_add_cancel i.pos
      simpa [y, hn] using congr_fun hy_n i⟩
  let τ : Fin n → ℕ := fun i ↦ Nat.find (hp i)
  let σ : Equiv.Perm (Fin n) := Tuple.sort τ
  refine ⟨σ, fun i ↦ ?_⟩
  rw [posInterventionVec_apply, minInterventionVec_apply]
  refine max_le (hh_nonneg i) ?_
  have hspec : y (τ i + 1) i = 1 := Nat.find_spec (hp i)
  have hstep : θ i * W.outWeight i - h i ≤ ∑ k, W i k * y (τ i) k := by
    have h1 : ltmStep W θ h (y (τ i)) i = 1 := by
      simpa [y, Function.iterate_succ_apply'] using hspec
    simpa [ltmStep_apply] using h1
  have hsum_le : ∑ k, W i k * y (τ i) k ≤ activatedWeight W σ i := by
    rw [activatedWeight_eq_sum_filter_lt, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hy_bin : y (τ i) k = 0 ∨ y (τ i) k = 1 :=
      isBinaryConfig_iterate_ltmStep_zero W θ h (τ i) k
    rcases hy_bin with hy0 | hy1
    · rw [hy0, mul_zero]
      split_ifs
      · exact hW.apply_nonneg i k
      · exact le_rfl
    · rw [hy1, mul_one]
      have hτi_ne : τ i ≠ 0 := by
        intro h0
        have hy00 : y (τ i) k = 0 := by simp [y, h0]
        exact zero_ne_one (hy00.symm.trans hy1)
      have hτ_lt : τ k < τ i := by
        have hk_act : y ((τ i - 1) + 1) k = 1 := by
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hτi_ne)]
        have hk_le : τ k ≤ τ i - 1 := Nat.find_min' (hp k) hk_act
        omega
      have hsymm_lt : σ.symm k < σ.symm i := by
        refine lt_of_not_ge fun hge ↦ ?_
        have hmono : τ (σ (σ.symm i)) ≤ τ (σ (σ.symm k)) := Tuple.monotone_sort τ hge
        simp only [Equiv.apply_symm_apply] at hmono
        omega
      have hite : (if σ.symm k < σ.symm i then W i k else 0) = W i k := by
        split_ifs
        rfl
      rw [hite]
  linarith

/-- Total activation cost `C(σ) = ∑ i, C i (max 0 (h_i(σ)))` associated with permutation `σ`. -/
@[expose]
def permCost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (C : Fin n → ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, C i (max 0 (minInterventionVec W θ σ i))

/-- Definitional unfolding of `permCost`. -/
theorem permCost_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (C : Fin n → ℝ → ℝ) (σ : Equiv.Perm (Fin n)) :
    permCost W θ C σ = ∑ i, C i (max 0 (minInterventionVec W θ σ i)) := rfl

/-- `permCost W θ C σ` equals the intervention cost of `posInterventionVec W θ σ`. -/
theorem permCost_eq_interventionCost_posInterventionVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) (C : Fin n → ℝ → ℝ) (σ : Equiv.Perm (Fin n)) :
    permCost W θ C σ = interventionCost C (posInterventionVec W θ σ) := rfl

/-- The set `𝒮*` of optimal activation permutations achieving the minimum of `permCost W θ C`
over `Equiv.Perm (Fin n)`. -/
@[expose]
def optimalPerms {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (C : Fin n → ℝ → ℝ) : Set (Equiv.Perm (Fin n)) :=
  {σ | ∀ τ : Equiv.Perm (Fin n), permCost W θ C σ ≤ permCost W θ C τ}

/-- Definitional unfolding of `optimalPerms`. -/
theorem optimalPerms_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (C : Fin n → ℝ → ℝ) :
    optimalPerms W θ C = {σ | ∀ τ : Equiv.Perm (Fin n), permCost W θ C σ ≤ permCost W θ C τ} :=
  rfl

/-- Membership characterization for `optimalPerms`. -/
@[simp, grind =]
theorem mem_optimalPerms_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {C : Fin n → ℝ → ℝ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ optimalPerms W θ C ↔ ∀ τ : Equiv.Perm (Fin n), permCost W θ C σ ≤ permCost W θ C τ :=
  Iff.rfl

/-- Because `Equiv.Perm (Fin n)` is finite and nonempty, an optimal activation permutation
always exists. -/
theorem optimalPerms_nonempty {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (C : Fin n → ℝ → ℝ) :
    (optimalPerms W θ C).Nonempty := by
  obtain ⟨σ, _, hσ⟩ := Finset.univ.exists_min_image (permCost W θ C) Finset.univ_nonempty
  exact ⟨σ, fun τ ↦ hσ τ (Finset.mem_univ τ)⟩

/-- When `W` has nonnegative weights and each `C i` is monotone on `[0, ∞)`, the finite minimum
of `permCost W θ C` over all permutations is the least element of
`interventionCost C '' successfulInterventions W θ`. -/
theorem isLeast_successfulInterventions_cost {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) {C : Fin n → ℝ → ℝ}
    (hC : ∀ i, MonotoneOn (C i) (Set.Ici 0)) :
    IsLeast (interventionCost C '' successfulInterventions W θ)
      (Finset.univ.inf' Finset.univ_nonempty (permCost W θ C)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (permCost W θ C)
    exact ⟨posInterventionVec W θ σ, posInterventionVec_mem_successfulInterventions hW θ σ,
      hσ.symm⟩
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_perm_posInterventionVec_le_of_mem_successfulInterventions hW hh
    calc Finset.univ.inf' Finset.univ_nonempty (permCost W θ C)
        ≤ permCost W θ C σ := Finset.inf'_le _ (Finset.mem_univ σ)
      _ = interventionCost C (posInterventionVec W θ σ) := rfl
      _ ≤ interventionCost C h :=
        interventionCost_mono_of_monotoneOn hC (posInterventionVec_nonneg W θ σ) hσ

/-- Combinatorial reformulation of the least activation cost: for every nonnegative weight
matrix `W` and agent cost functions `C i` monotone on `[0, ∞)`, `leastActivationCost W θ C`
coincides with the minimum of `permCost W θ C` over `Equiv.Perm (Fin n)`. -/
theorem leastActivationCost_eq_inf_permCost {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) {C : Fin n → ℝ → ℝ}
    (hC : ∀ i, MonotoneOn (C i) (Set.Ici 0)) :
    leastActivationCost W θ C = Finset.univ.inf' Finset.univ_nonempty (permCost W θ C) :=
  (isLeast_successfulInterventions_cost hW θ hC).csInf_eq

/-- For every permutation `σ`, `leastActivationCost W θ C ≤ permCost W θ C σ` whenever `W` has
nonnegative weights and every `C i` is monotone on `[0, ∞)`. -/
theorem leastActivationCost_le_permCost {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) {C : Fin n → ℝ → ℝ}
    (hC : ∀ i, MonotoneOn (C i) (Set.Ici 0)) (σ : Equiv.Perm (Fin n)) :
    leastActivationCost W θ C ≤ permCost W θ C σ := by
  rw [leastActivationCost_eq_inf_permCost hW θ hC]
  exact Finset.inf'_le _ (Finset.mem_univ σ)

/-- Lower-bound criterion for `leastActivationCost`: `b ≤ leastActivationCost W θ C` holds if
and only if `b ≤ permCost W θ C σ` for every permutation `σ`. -/
theorem le_leastActivationCost_iff_forall_permCost {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) {C : Fin n → ℝ → ℝ}
    (hC : ∀ i, MonotoneOn (C i) (Set.Ici 0)) {b : ℝ} :
    b ≤ leastActivationCost W θ C ↔ ∀ σ : Equiv.Perm (Fin n), b ≤ permCost W θ C σ := by
  rw [leastActivationCost_eq_inf_permCost hW θ hC, Finset.le_inf'_iff]
  simp

/-- When `W` has nonnegative weights and each `C i` is monotone on `[0, ∞)`, a permutation `σ`
belongs to `optimalPerms W θ C` if and only if `permCost W θ C σ = leastActivationCost W θ C`. -/
theorem mem_optimalPerms_iff_permCost_eq_leastActivationCost {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ)
    {C : Fin n → ℝ → ℝ} (hC : ∀ i, MonotoneOn (C i) (Set.Ici 0))
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ optimalPerms W θ C ↔ permCost W θ C σ = leastActivationCost W θ C := by
  rw [mem_optimalPerms_iff, leastActivationCost_eq_inf_permCost hW θ hC]
  refine ⟨fun h ↦ le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ σ)), fun h τ ↦ ?_⟩
  · exact Finset.le_inf' Finset.univ_nonempty _ fun τ _ ↦ h τ
  · rw [h]
    exact Finset.inf'_le _ (Finset.mem_univ τ)

end OptimizationAndPermutations

/-! ### Row-scaled reduction of weighted linear intervention costs -/

section LinearCostScaling

/-- Row-scaled weight matrix `([c] W)_{ij} = c_i W_{ij}` reducing weighted linear agent costs
`C_i(x) = c_i x` to unit linear costs `C_i(x) = x`. -/
@[expose]
def rowScaleMatrix {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ c i * W i j

/-- Definitional unfolding of `rowScaleMatrix`. -/
theorem rowScaleMatrix_def {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    rowScaleMatrix c W = Matrix.of fun i j ↦ c i * W i j := rfl

/-- Entrywise evaluation of `rowScaleMatrix`. -/
@[simp, grind =]
theorem rowScaleMatrix_apply {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    rowScaleMatrix c W i j = c i * W i j := rfl

/-- Row-scaling a nonnegative weight matrix by `c ≥ 0` yields a nonnegative weight matrix. -/
theorem isNonnegWeightMatrix_rowScaleMatrix {n : ℕ} {c : Fin n → ℝ} (hc : 0 ≤ c)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsNonnegWeightMatrix) :
    (rowScaleMatrix c W).IsNonnegWeightMatrix := by
  rw [Matrix.isNonnegWeightMatrix_iff]
  exact fun i j ↦ mul_nonneg (hc i) (hW.apply_nonneg i j)

/-- Row-scaling multiplies the weighted out-degree of vertex `i` by `c i`. -/
@[simp, grind =]
theorem outWeight_rowScaleMatrix {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    (rowScaleMatrix c W).outWeight i = c i * W.outWeight i := by
  rw [Matrix.outWeight_def, Matrix.outWeight_def, Finset.mul_sum]
  rfl

/-- Row-scaling multiplies `activatedWeight` at agent `i` by `c i`. -/
@[simp, grind =]
theorem activatedWeight_rowScaleMatrix {n : ℕ} (c : Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    activatedWeight (rowScaleMatrix c W) σ i = c i * activatedWeight W σ i := by
  simp [activatedWeight_def, Finset.mul_sum]

/-- Row-scaling multiplies `minInterventionVec` at agent `i` by `c i`. -/
@[grind =]
theorem minInterventionVec_rowScaleMatrix {n : ℕ} (c : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    minInterventionVec (rowScaleMatrix c W) θ σ i = c i * minInterventionVec W θ σ i := by
  simp only [minInterventionVec_apply, outWeight_rowScaleMatrix,
    activatedWeight_rowScaleMatrix]
  ring

/-- For `0 ≤ c`, row-scaling multiplies `posInterventionVec` at agent `i` by `c i`. -/
theorem posInterventionVec_rowScaleMatrix {n : ℕ} {c : Fin n → ℝ} (hc : 0 ≤ c)
    (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    posInterventionVec (rowScaleMatrix c W) θ σ i = c i * posInterventionVec W θ σ i := by
  rw [posInterventionVec_apply, posInterventionVec_apply, minInterventionVec_rowScaleMatrix,
    mul_max_of_nonneg _ _ (hc i), mul_zero]

/-- For `0 ≤ c`, the permutation cost on `W` under weighted linear costs `x ↦ c i * x` equals
the unit-linear permutation cost on `rowScaleMatrix c W`. -/
theorem permCost_linear_eq_rowScaleMatrix {n : ℕ} {c : Fin n → ℝ} (hc : 0 ≤ c)
    (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    permCost W θ (fun i x ↦ c i * x) σ =
      permCost (rowScaleMatrix c W) θ (fun _ x ↦ x) σ := by
  simp only [permCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [minInterventionVec_rowScaleMatrix, mul_max_of_nonneg _ _ (hc i), mul_zero]

/-- For `0 ≤ c` and a nonnegative weight matrix `W`, the least activation cost under weighted
linear costs `x ↦ c i * x` coincides with the unit-linear least activation cost on
`rowScaleMatrix c W`. -/
theorem leastActivationCost_linear_eq_rowScaleMatrix {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) {c : Fin n → ℝ} (hc : 0 ≤ c) :
    leastActivationCost W θ (fun i x ↦ c i * x) =
      leastActivationCost (rowScaleMatrix c W) θ (fun _ x ↦ x) := by
  have hCc : ∀ i, MonotoneOn (fun x : ℝ ↦ c i * x) (Set.Ici 0) :=
    fun i _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (hc i)
  have hC1 : ∀ _ : Fin n, MonotoneOn (fun x : ℝ ↦ x) (Set.Ici 0) :=
    fun _ ↦ monotone_id.monotoneOn _
  rw [leastActivationCost_eq_inf_permCost hW θ hCc,
    leastActivationCost_eq_inf_permCost (isNonnegWeightMatrix_rowScaleMatrix hc hW) θ hC1]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun σ _ ↦ ?_
  exact permCost_linear_eq_rowScaleMatrix hc W θ σ

end LinearCostScaling

/-! ### Unit-linear LCIS specialization and maximum activated weight -/

section UnitLinearLCIS

/-- The unit-linear LCIS cost `∑ i, max 0 (θ i * W.outWeight i - activatedWeight W σ i)` of an
activation permutation `σ`. -/
@[expose]
def lcisPermCost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  permCost W θ (fun _ x ↦ x) σ

/-- Definitional unfolding of `lcisPermCost` as `permCost` under unit linear costs. -/
theorem lcisPermCost_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W θ σ = permCost W θ (fun _ x ↦ x) σ := rfl

/-- Explicit sum formula for `lcisPermCost`. -/
@[grind =]
theorem lcisPermCost_eq_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    lcisPermCost W θ σ = ∑ i, max 0 (θ i * W.outWeight i - activatedWeight W σ i) := by
  simp [lcisPermCost_def, permCost_def]

/-- The least activation cost `C*(𝒢, θ)` of the unit-linear LCIS problem. -/
@[expose]
noncomputable def lcisOptimalCost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) : ℝ :=
  leastActivationCost W θ (fun _ x ↦ x)

/-- Definitional unfolding of `lcisOptimalCost` as `leastActivationCost` under unit linear costs. -/
theorem lcisOptimalCost_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    lcisOptimalCost W θ = leastActivationCost W θ (fun _ x ↦ x) := rfl

/-- Combinatorial characterization of `lcisOptimalCost` as the minimum of `lcisPermCost` over all
permutations `σ : Equiv.Perm (Fin n)`. -/
theorem lcisOptimalCost_eq_inf_lcisPermCost {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) :
    lcisOptimalCost W θ = Finset.univ.inf' Finset.univ_nonempty (lcisPermCost W θ) :=
  leastActivationCost_eq_inf_permCost hW θ (fun _ ↦ monotone_id.monotoneOn _)

/-- For a nonnegative weight matrix, `lcisOptimalCost` bounds every `lcisPermCost` from below. -/
theorem lcisOptimalCost_le_lcisPermCost {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    lcisOptimalCost W θ ≤ lcisPermCost W θ σ :=
  leastActivationCost_le_permCost hW θ (fun _ ↦ monotone_id.monotoneOn _) σ

/-- Universal lower-bound characterization of `lcisOptimalCost`. -/
theorem le_lcisOptimalCost_iff_forall_lcisPermCost {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) {b : ℝ} :
    b ≤ lcisOptimalCost W θ ↔ ∀ σ : Equiv.Perm (Fin n), b ≤ lcisPermCost W θ σ :=
  le_leastActivationCost_iff_forall_permCost hW θ (fun _ ↦ monotone_id.monotoneOn _)

/-- The set `𝒮*_{(𝒢, θ)}` of optimal activation permutations for the unit-linear LCIS problem. -/
@[expose]
def lcisOptimalPerms {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    Set (Equiv.Perm (Fin n)) :=
  optimalPerms W θ (fun _ x ↦ x)

/-- Definitional unfolding of `lcisOptimalPerms`. -/
theorem lcisOptimalPerms_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    lcisOptimalPerms W θ = optimalPerms W θ (fun _ x ↦ x) := rfl

/-- Membership characterization for `lcisOptimalPerms`. -/
@[simp, grind =]
theorem mem_lcisOptimalPerms_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ lcisOptimalPerms W θ ↔ ∀ τ : Equiv.Perm (Fin n), lcisPermCost W θ σ ≤ lcisPermCost W θ τ :=
  Iff.rfl

/-- An activation permutation lies in `lcisOptimalPerms` iff its cost equals `lcisOptimalCost`. -/
theorem mem_lcisOptimalPerms_iff_lcisPermCost_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsNonnegWeightMatrix) (θ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ lcisOptimalPerms W θ ↔ lcisPermCost W θ σ = lcisOptimalCost W θ :=
  mem_optimalPerms_iff_permCost_eq_leastActivationCost (σ := σ) hW θ
    (fun _ ↦ monotone_id.monotoneOn _)

/-- The set `lcisOptimalPerms W θ` of optimal activation permutations is always nonempty. -/
theorem lcisOptimalPerms_nonempty {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    (lcisOptimalPerms W θ).Nonempty :=
  optimalPerms_nonempty W θ (fun _ x ↦ x)

/-- The maximum aggregate endogenous activation weight
`W* = max_{σ ∈ 𝒮_n} ∑ i, activatedWeight W σ i` across all permutations. -/
@[expose]
noncomputable def maxActivatedWeight {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin n) ↦ ∑ i, activatedWeight W σ i)

/-- Definitional unfolding of `maxActivatedWeight`. -/
theorem maxActivatedWeight_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    maxActivatedWeight W =
      Finset.univ.sup' Finset.univ_nonempty (fun σ ↦ ∑ i, activatedWeight W σ i) := rfl

/-- For every permutation `σ`, the total activated weight `∑ i, activatedWeight W σ i` is at most
`maxActivatedWeight W`. -/
theorem sum_activatedWeight_le_maxActivatedWeight {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, activatedWeight W σ i ≤ maxActivatedWeight W :=
  Finset.le_sup' (f := fun τ : Equiv.Perm (Fin n) ↦ ∑ i, activatedWeight W τ i) (Finset.mem_univ σ)

/-- Universal upper-bound characterization of `maxActivatedWeight W`. -/
theorem maxActivatedWeight_le_iff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {b : ℝ} :
    maxActivatedWeight W ≤ b ↔ ∀ σ : Equiv.Perm (Fin n), ∑ i, activatedWeight W σ i ≤ b := by
  simp [maxActivatedWeight_def]

/-- There exists a permutation attaining `maxActivatedWeight W`. -/
theorem exists_sum_activatedWeight_eq_maxActivatedWeight {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∑ i, activatedWeight W σ i = maxActivatedWeight W := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin n) ↦ ∑ i, activatedWeight W τ i)
  exact ⟨σ, hσ.symm⟩

end UnitLinearLCIS

end Papers.arxiv_2609_17146
